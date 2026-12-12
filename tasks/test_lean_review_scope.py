"""What each review may decide: its own boundary, its own predicate, and no more.

These cases come from one submission that added a subdomain predicate to a model with
two boundaries. Both boundary reports were issued again in full, the ring was rejected
because the specification also describes the open chain, and that rejection withdrew
the review of a catalog unit from the open chain. The cases use the demo chain of the
boundary cases, so they run before any entry is registered.
"""

import json
import math
import shutil
import unittest
from pathlib import Path
from unittest.mock import patch

import review_lean
from lean_review import conditions, discrepancy, packet, proposals, registry, sessions, units
from lean_review.packet import (
    CROSSWALK,
    HAMILTONIAN,
    HERE,
    PARAMETERS,
    PREFIX,
    ROOT,
    SUBDOMAIN_NOTES,
    boundary_sections,
    review_sections,
    subdomain_sections,
    subdomains,
)
from lean_review.pipeline import audit_fields
from model_review.storage import read
from review_lean import adjudicate, policy, registrations, review_parts
from test_lean_review_approvals import TERMS as PREDICATES
from test_lean_review_approvals import ApprovalFixture
from test_lean_review_boundaries import ADDED, NAME, RING, ChainFixture

MODEL_RESULT = {
    "candidate": {"observation": {"difference": None}},
    "observations": [],
    "unassigned_mutations": [],
}
# The finding that rejected the ring, as the reviewer wrote it.
OTHER_BOUNDARY = {
    "status": "mismatch",
    "location": "Hamiltonian settings and both boundary clauses",
    "evidence": "The published boundary set is {periodic, openFree}. The registered "
    "entry alone fixes periodic. Its periodic clause matches at every size.",
}
# The ring of the demo chain at one site, where its one bond closes on the site.
RING_SITE = {"n": 1, "boundary": "periodic", "parameters": {"J": 1}}
DEMO = PREFIX + "DemoChain."
# The criterion that the registrations below list beside the demo chain.
CRITERION = "demo_criterion"
# Two further subdomains of the demo chain, and the notes of a submission on two of its
# three predicates. The third keeps a row without notes.
SUBDOMAIN_ROWS = (
    "| `positive` | $J>0$ | The bond aligns the spins. |\n"
    "| `unit` | $J=1$ | The unit of energy. |\n"
)
NOTES = (
    f"\n{SUBDOMAIN_NOTES}\n\n| Subdomain | Lean predicate |\n| --- | --- |\n"
    "| `nonzero` | `nonzero` requires `p.J ≠ 0` |\n"
    "| `positive` | `positive` requires `0 < p.J` |\n\n"
    "`positive_nonzero` proves that `positive` lies in `nonzero`.\n"
)


def output(value):
    return {"basis": ["0", "1"], "matrix": [[value, 0], [0, value]]}


def without_notes(source):
    """A specification before any subdomain had notes: the text without their heading.

    The cases below add the notes of a submission themselves, so they hold whatever
    notes the specification they start from already has.
    """
    lines = source.splitlines(keepends=True)
    heading = SUBDOMAIN_NOTES + "\n"
    if heading not in lines:
        return source
    start = lines.index(heading)
    end = next(
        (i for i in range(start + 1, len(lines)) if lines[i].startswith(("## ", "### "))),
        len(lines),
    )
    return "".join(lines[:start] + lines[end:])


def predicate_checks(predicate, term, extra=""):
    """A check file of the demo chain: the reference and the equivalence of a predicate."""
    return (
        f"namespace ReviewChecks\n{extra}\n"
        + conditions.reference_definition(term)
        + f"\ntheorem equivalent (p : Parameters) :\n    {predicate} p ↔ reference p := "
        "Iff.rfl\n\nend ReviewChecks\n"
    )


class BoundaryScopeTests(unittest.TestCase):
    def test_the_audit_is_asked_about_the_registered_boundary_alone(self):
        prompt = (HERE / "audit.md").read_text()
        # This sentence made a reviewer compare {periodic, openFree} with {periodic}.
        self.assertNotIn(
            "Compare the published domain with the domain of the registered entry alone",
            prompt,
        )
        for sentence in (
            "Each boundary has its own registered entry and its own review",
            "A clause that the specification gives for another boundary is outside this review",
            "It is never a mismatch and never an extension of this entry",
            "checks is a JSON object keyed by the ID of each required check",
            "a mismatch counts only if the kernel confirms it",
        ):
            self.assertIn(sentence, prompt)

    def test_audit_rows_without_an_id_are_reported_as_such(self):
        rows = [{"check": "sizes", "status": "match"}]
        with self.assertRaisesRegex(ValueError, "carry their ID in the field id"):
            audit_fields({"checks": rows})


class ClaimedMismatchTests(ChainFixture):
    """A mismatch that a reviewer claims rejects the demo chain only once the kernel
    confirms it on the boundary under review."""

    def test_an_opinion_about_another_boundary_cannot_reject_the_formalization(self):
        audit = {"checks": {"boundaries": OTHER_BOUNDARY}}
        result = {**MODEL_RESULT, "discrepancies": {}}
        verdict = adjudicate(NAME, audit, result)
        self.assertEqual(verdict["decision"], "human")
        self.assertEqual(verdict["findings"][0]["decision"], "human")
        self.assertIn("names no input", discrepancy.settle(
            NAME, "periodic", None, None, None, OTHER_BOUNDARY
        )["reason"])

    def test_the_kernel_decides_a_claimed_mismatch(self):
        claim = {**OTHER_BOUNDARY, "discrepancy": {
            "input": RING_SITE, "row": "0", "column": "0", "specified": 0, "registered": -1,
        }}

        def verdict(settled):
            result = {**MODEL_RESULT, "discrepancies": {"boundaries": settled}}
            return adjudicate(NAME, {"checks": {"boundaries": claim}}, result)

        entry = {"input": RING_SITE, "row": "0", "column": "0"}
        refuted = verdict({"outcome": "refuted", **entry, "specified": -1, "registered": -1})
        self.assertEqual(refuted["decision"], "pass")
        self.assertEqual(refuted["findings"][0]["decision"], "reading_corrected")
        confirmed = verdict({"outcome": "confirmed", **entry, "specified": 0, "registered": -1})
        self.assertEqual(confirmed["decision"], "revise")
        self.assertEqual(confirmed["findings"][0]["counterexample"]["registered"], -1)
        unverified = verdict({"outcome": "unverified", "reason": "no exact value"})
        self.assertEqual(unverified["decision"], "human")
        # A criterion keeps the ruling of its own structure comparison.
        crosswalk = {**MODEL_RESULT, "crosswalk": {"lean:Demo": OTHER_BOUNDARY}}
        self.assertEqual(adjudicate(NAME, {"checks": {}}, crosswalk)["decision"], "revise")

    def test_a_claim_is_compared_with_both_upstream_reconstructions(self):
        proved = []

        def prove(name, source, variant="original", boundary="periodic"):
            proved.append(source)
            if "= (-1 : ℂ) := by expand_entry" not in source:
                raise ValueError("unsolved goals")
            return {"value": []}

        def settle(spec, registered=-1, *, baseline=False, **changes):
            check = {**OTHER_BOUNDARY, "discrepancy": {
                "input": RING_SITE, "row": "0", "column": "0",
                "specified": 0, "registered": registered, **changes,
            }}
            rows = [{"outputs": [output(spec[0]), output(spec[1]), output(-1)]}]
            with (
                patch.object(discrepancy, "matrices", return_value=rows),
                patch.object(discrepancy, "prove", prove),
            ):
                if baseline:
                    return proposals.specified(NAME, "periodic", {}, {}, {}, check["discrepancy"], registered)
                return discrepancy.settle(NAME, "periodic", {}, {}, {}, check)

        # Both reconstructions give the value that the registered ring takes.
        self.assertEqual(settle((-1, -1.0))["outcome"], "refuted")
        slightly_low = math.nextafter(-1.0, -2.0)
        self.assertEqual(settle((-1, slightly_low))["outcome"], "unverified")
        self.assertEqual(settle((-1, slightly_low), baseline=True)["outcome"], "refuted")
        # A rounded baseline can never confirm a discrepancy, even if the kernel would
        # prove the reviewer's alternative (-1). Both approximate values are insufficient.
        before = len(proved)
        self.assertEqual(settle((1, 0.9999999999999996), baseline=True)["outcome"], "unverified")
        self.assertEqual(len(proved), before + 1)
        self.assertEqual(settle((slightly_low, slightly_low), baseline=True)["outcome"], "unverified")
        # They give another value, and the kernel proves the reviewer's reading of Lean.
        confirmed = settle((0, 0))
        self.assertEqual(
            (confirmed["outcome"], confirmed["specified"], confirmed["registered"]),
            ("confirmed", 0, -1),
        )
        self.assertIn("≠ (0 : ℂ)", proved[-1])
        # Nothing exact to compare with, or nothing proved: a person decides.
        for case in (settle((0, 1)), settle((0.5, 0.5)), settle((0, 0), registered=7)):
            self.assertEqual(case["outcome"], "unverified")
        for changes in (
            {"input": {**RING_SITE, "boundary": "openFree"}},
            {"row": "00"},
            # The chain states no entry at four sites, and no entry without its coupling.
            {"input": {**RING_SITE, "n": 4}, "row": "0000", "column": "0000"},
            {"input": {**RING_SITE, "parameters": {}}},
        ):
            self.assertEqual(settle((0, 0), **changes)["outcome"], "unverified")


class SubdomainScopeTests(ChainFixture):
    """Adding a subdomain predicate leaves the reports of the Hamiltonian valid."""

    def setUp(self):
        super().setUp()
        row = "| `nonzero` | $J\\ne0$ | The bond is present. |\n"
        source = without_notes(RING)
        self.assertEqual(source.count(row), 1)
        self.source = source.replace(row, row + SUBDOMAIN_ROWS)
        self.notes = NOTES

    def test_a_new_subdomain_changes_its_own_part_of_the_specification_alone(self):
        before = self.source + self.notes
        last = subdomains(review_sections(NAME, before))["unit"][0]
        note = "| `positive` | `positive` requires `0 < p.J` |\n"
        after = (
            before.replace(last, last + "\n| `negative` | $J<0$ | The bond is frustrated. |")
            .replace(note, note + "| `negative` | `negative` requires `p.J < 0` |\n")
            .replace(
                "`positive_nonzero` proves",
                "`negative_ne` unfolds `negative`.\n\n`positive_nonzero` proves",
            )
        )
        self.assertEqual(
            boundary_sections(NAME, before, "periodic"), boundary_sections(NAME, after, "periodic")
        )
        old, new = (review_parts(NAME, text) for text in (before, after))
        self.assertEqual(
            {part for part in new if old.get(part) != new[part]}, {"subdomain negative"}
        )
        blocks = review_sections(NAME, after)
        self.assertEqual(len(subdomains(blocks)["negative"][1]), 2)
        for key in ("nonzero", "positive", "unit"):
            self.assertEqual(
                subdomain_sections(review_sections(NAME, before), key),
                subdomain_sections(blocks, key),
            )

    def test_a_boundary_report_reads_no_subdomain_and_a_predicate_reads_one(self):
        blocks = review_sections(NAME, self.source + self.notes)
        model = boundary_sections(NAME, self.source + self.notes, "periodic")
        self.assertEqual(list(subdomains(blocks)), ["nonzero", "positive", "unit"])
        self.assertIn("| Subdomain ID |", model[PARAMETERS])
        self.assertIn("The parameter is", model[PARAMETERS])
        self.assertIn("`hamiltonian p N`", model[CROSSWALK])
        for part in (model[PARAMETERS], model[CROSSWALK]):
            self.assertNotIn("lies in", part)
            self.assertNotIn("| `positive` |", part)
        positive = subdomain_sections(blocks, "positive")
        self.assertIn("| `positive` |", positive["Subdomain"])
        self.assertNotIn("nonzero` |", positive["Subdomain"])
        self.assertEqual(positive[PARAMETERS], model[PARAMETERS])
        self.assertIn("lies in", positive["Lean notes"])
        self.assertIn("requires `0 < p.J`", positive["Lean notes"])
        self.assertNotIn("requires `p.J ≠ 0`", positive["Lean notes"])
        # A subdomain without notes still has its row.
        self.assertEqual(subdomain_sections(blocks, "unit")["Lean notes"], "")
        with self.assertRaisesRegex(ValueError, "no row in the subdomain table"):
            subdomain_sections(blocks, "missing")

    def test_every_note_belongs_to_a_subdomain(self):
        stray = self.source + self.notes + "\nThe ring closes with one bond per site.\n"
        with self.assertRaisesRegex(ValueError, "names no subdomain"):
            boundary_sections(NAME, stray, "periodic")
        # Text after the next third-level heading is read by the boundary reports again.
        moved = self.source + self.notes + "\n### Short chains\n\nThe ring closes.\n"
        self.assertIn("The ring closes.", boundary_sections(NAME, moved, "periodic")[CROSSWALK])
        # A specification without the heading is read whole by the boundary reports.
        whole = boundary_sections(NAME, self.source, "periodic")[CROSSWALK]
        self.assertEqual(whole, review_sections(NAME, self.source)[CROSSWALK])

    def test_a_subdomain_that_restricts_the_chain_length_is_read_by_its_receipt_alone(self):
        """Its row and the note on its size set reach the receipt of its predicate only.

        A boundary report once reviewed a chain family written by hand for such a
        subdomain and kept its row. The model registers a size set for it now, and the
        receipt of the predicate reviews that set with the row.
        """
        before = self.source + self.notes
        last = subdomains(review_sections(NAME, before))["unit"][0]
        row = "| `even` | $J\\ne0$, even $N$ only | The two sublattices. |"
        note = (
            "The size set `evenSizes` of `even` holds the even chain lengths. "
            "Propositions on `even` range over the chain lengths of the model in this set.\n"
        )
        after = before.replace(last, last + "\n" + row) + "\n" + note
        self.document.write_text(after)
        with self.mapping.open("a") as stream:
            stream.write(
                '\n[conditions]\neven = "DemoChain.even"\n\n[sizes]\neven = "DemoChain.evenSizes"\n'
            )
        self.enterContext(patch.object(conditions, "ROOT", self.root))
        # The receipt reads the row and the note, and inspects the size set with the predicate.
        receipt = conditions.sections(NAME, "even")
        self.assertEqual(receipt["Subdomain"], row)
        self.assertEqual(receipt["Lean notes"], note.strip())
        self.assertEqual(conditions.roots(NAME, "even"), ["DemoChain.even", "DemoChain.evenSizes"])
        # The report of a boundary reads neither, and its part of the page is unchanged.
        self.assertEqual(
            boundary_sections(NAME, after, "periodic"), boundary_sections(NAME, before, "periodic")
        )
        old, new = (review_parts(NAME, text) for text in (before, after))
        self.assertEqual({part for part in new if old.get(part) != new[part]}, {"subdomain even"})
        for part, text in new.items():
            if part != "subdomain even":
                self.assertNotIn("`even`", text, part)
                self.assertNotIn("evenSizes", text, part)

    def stated_on_operators(self):
        """The demo chain with three boundaries, where `positive` registers「Hamiltonian」."""
        source = self.source + self.notes
        for old, new in ADDED:
            self.assertIn(old, source)
            source = source.replace(old, new)
        self.document.write_text(source)
        with self.mapping.open("a") as stream:
            stream.write(
                '\n[conditions]\npositive = "DemoChain.positive"\nunit = "DemoChain.unit"\n'
                '\n[sections]\npositive = ["Hamiltonian"]\n'
            )
        self.enterContext(patch.object(conditions, "ROOT", self.root))
        return source

    def test_a_row_stated_on_the_operators_reads_the_shared_hamiltonian(self):
        """The receipt of such a predicate reads「Hamiltonian」as every boundary shares it.

        The row of a spin-1 subdomain asked for a projector that commutes with the
        one-site potential.「Hamiltonian」defines the potential, the receipt of a
        predicate read nothing of that section, and no reference could be written.
        """
        source = self.stated_on_operators()
        blocks = review_sections(NAME, source)
        self.assertEqual(conditions.stated_in(NAME, "unit"), ())
        self.assertEqual(conditions.stated_in(NAME, "positive"), (HAMILTONIAN,))
        # A subdomain that registers nothing reads what it read before.
        self.assertEqual(conditions.sections(NAME, "unit"), subdomain_sections(blocks, "unit"))
        stated = conditions.sections(NAME, "positive")
        self.assertEqual(list(stated), [HAMILTONIAN, PARAMETERS, "Subdomain", "Lean notes"])
        self.assertEqual(
            {k: v for k, v in stated.items() if k != HAMILTONIAN},
            subdomain_sections(blocks, "positive"),
        )
        shared = stated[HAMILTONIAN]
        self.assertIn("H_N=-J\\sum_jZ_jZ_{j+1}", shared)
        self.assertIn("$Z_j$ is the Pauli operator of `spinHalf`.", shared)
        # What the section writes for one boundary belongs to the report of that boundary.
        for absent in ("openFree", "endField", "Allowed sizes", "N-2"):
            self.assertNotIn(absent, shared)
        # So a boundary subsection leaves the receipt valid, and the shared text does not.
        open_chain = source.replace("{N-2}Z_jZ_{j+1}", "{N-2}Z_{j+1}Z_j")
        operators = source.replace("is the Pauli operator", "is the third Pauli operator")
        for text in (open_chain, operators):
            self.assertNotEqual(text, source)
        read = lambda text, key: conditions.reading(
            review_sections(NAME, text), key, conditions.stated_in(NAME, key)
        )
        self.assertEqual(read(open_chain, "positive"), stated)
        self.assertNotEqual(read(operators, "positive"), stated)
        self.assertEqual(read(operators, "unit"), read(source, "unit"))
        # The binding of the receipt follows what it reads.
        bound = packet.specification_binding(NAME, stated)["sections"]
        self.assertEqual(set(bound), set(stated))

    def test_the_sections_table_names_registered_subdomains_and_readable_sections(self):
        self.stated_on_operators()
        registered = self.mapping.read_text()
        cases = {
            '"Test cases"': "can be stated in Hamiltonian alone",
            '"Hamiltonian", "Hamiltonian"': "a list of section titles without repetition",
        }
        for titles, message in cases.items():
            with self.subTest(titles=titles):
                self.mapping.write_text(registered.replace('["Hamiltonian"]', f"[{titles}]"))
                with self.assertRaisesRegex(ValueError, message):
                    conditions.stated_in(NAME, "positive")
        self.mapping.write_text(registered.replace('["Hamiltonian"]', '"Hamiltonian"'))
        with self.assertRaisesRegex(ValueError, "a list of section titles"):
            conditions.stated_in(NAME, "positive")
        self.mapping.write_text(registered + 'negative = ["Hamiltonian"]\n')
        with self.assertRaisesRegex(ValueError, "registers no predicate for it"):
            conditions.stated_in(NAME, "unit")
        # A specification without the section cannot be read for the row.
        blocks = review_sections(NAME, self.source + self.notes)
        del blocks[HAMILTONIAN]
        with self.assertRaisesRegex(ValueError, "has no such section"):
            conditions.reading(blocks, "positive", (HAMILTONIAN,))

    def test_the_author_of_a_row_stated_on_the_operators_gets_a_vocabulary(self):
        self.stated_on_operators()
        module = PREFIX + "Models.DemoChain.Conditions"
        rows = [
            {"name": DEMO + "Parameters", "type": "Type", "fields": [DEMO + "Parameters.J"]},
            {"name": DEMO + "Parameters.J", "type": "Parameters → ℝ", "fields": None},
            {"name": DEMO + "positive", "type": "Parameters → Prop", "fields": None},
            {"name": PREFIX + "Pauli.z", "type": "Matrix (Fin 2) (Fin 2) ℂ", "fields": None,
             "module": PREFIX + "Core.Spin.Pauli"},
        ]
        graph = {"declarations": [{"module": module, "body": "", **row} for row in rows]}

        def material(key):
            prompt = conditions.reference_prompt(NAME, key, graph)
            self.assertTrue(prompt.startswith((HERE / "condition-reference.md").read_text()))
            return json.loads(prompt.rsplit("\n", 1)[1])

        plain, stated = material("unit"), material("positive")
        self.assertEqual(
            set(plain), {"subdomain", "specification", "structure", "parameter_fields"}
        )
        self.assertNotIn("## Hamiltonian", plain["specification"])
        self.assertEqual(set(stated) - set(plain), {"core_vocabulary", "catalogs"})
        self.assertIn("## Hamiltonian", stated["specification"])
        # The notes describe the implementation, and so do the declarations of the model.
        self.assertNotIn("requires `0 < p.J`", stated["specification"])
        self.assertEqual(
            stated["core_vocabulary"],
            [{"name": PREFIX + "Pauli.z", "type": "Matrix (Fin 2) (Fin 2) ℂ", "fields": None}],
        )
        self.assertIsInstance(stated["catalogs"], dict)
        prompt = (HERE / "condition-reference.md").read_text()
        for sentence in (
            (
                "Without them, use only logical connectives, quantifiers, equality, order "
                "and arithmetic on the field types, and name no other declaration of this "
                "library"
            ),
            (
                "With them, the row is stated with what the section Hamiltonian of the "
                "specification defines"
            ),
            (
                "Write out every operator that the row needs from its definition in the "
                "specification"
            ),
            "Name no declaration of the model besides Parameters and its fields",
        ):
            self.assertIn(sentence, prompt)

    def test_a_boundary_binding_ignores_predicates_and_follows_its_constants(self):
        core = Path("Lean4QIntegrability/Core/Lattice/Chain.lean")
        (self.root / core).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / core, self.root / core)
        # The state before the submission: neither the rows nor the notes of the new
        # subdomains, and no mapping of a predicate.
        self.document.write_text(without_notes(RING))

        def graph(body="sum of the bond terms"):
            rows = [
                {"name": DEMO + "periodic", "type": "Model", "body": "model periodic"},
                {"name": DEMO + "hamiltonian", "type": "Op", "body": body},
                {"name": PREFIX + "Chain.productSum", "type": "Op", "body": "sum",
                 "module": PREFIX + "Core.Lattice.Chain"},
            ]
            module = PREFIX + "Models.DemoChain.Basic"
            return {
                "roots": [{"name": DEMO + "periodic", "axioms": []}],
                "declarations": [{"module": module, "fields": [], **row} for row in rows],
            }

        before = packet.binding(NAME, graph(), "periodic")
        self.assertEqual(set(before["constants"]), {DEMO + "periodic", DEMO + "hamiltonian"})
        self.assertEqual(
            set(before["files"]), {str(core), "lean-toolchain", "lake-manifest.json"}
        )
        # The submission: predicates, their mapping, their rows and their notes.
        with (self.root / packet.module_file(self.module + "Conditions")).open("a") as stream:
            stream.write("\ndef positive (p : Parameters) : Prop := 0 < p.J\n")
        with self.mapping.open("a") as stream:
            stream.write('\n[conditions]\npositive = "DemoChain.positive"\n')
        self.document.write_text(self.source + self.notes)
        self.assertEqual(packet.binding(NAME, graph(), "periodic"), before)
        # The Hamiltonian, the declaration of the boundary and a Core source still count.
        self.assertNotEqual(
            packet.binding(NAME, graph("one bond term"), "periodic")["constants"],
            before["constants"],
        )
        self.mapping.write_text(
            self.mapping.read_text().replace(
                'module = "Lean4QIntegrability.Models.DemoChain.Conditions"',
                'module = "Lean4QIntegrability.Models.DemoChain.Other"',
            )
        )
        self.assertNotEqual(
            packet.binding(NAME, graph(), "periodic")["registration"], before["registration"]
        )
        with (self.root / core).open("a") as stream:
            stream.write("\n-- changed\n")
        self.assertNotEqual(packet.binding(NAME, graph(), "periodic")["files"], before["files"])

    def test_boundary_reports_and_predicate_receipts_bind_separate_tools(self):
        check = self.target / registry.CONDITIONS / "demo.lean"
        self.assertEqual(conditions.check_file(NAME, "demo"), check)
        check.parent.mkdir()
        check.write_text("-- reference\n")
        names = [p.name for p in registry.files(NAME, "periodic")]
        own = conditions.policy(NAME, "demo")
        self.assertIn("target.py", names)
        self.assertNotIn("demo.lean", names)
        # The demo target lies outside the repository. Its files are compared above, and
        # the policy of the boundary is read here for the shared tools.
        with patch.object(registry, "files", return_value=[]):
            boundary = policy(NAME, "periodic")
        for tool in ("conditions.py", "condition-reference.md", "condition-reveal.md"):
            self.assertNotIn("tasks/lean_review/" + tool, boundary)
            self.assertIn("tasks/lean_review/" + tool, own)
        for path in ("tasks/review_lean.py", "tasks/lean_review/audit.md"):
            self.assertIn(path, boundary)
            self.assertNotIn(path, own)
        self.assertFalse([p for p in own if "target.py" in p or "hooks.py" in p])
        self.assertTrue([p for p in own if p.endswith("demo.lean")])
        self.assertEqual({(HERE / t).exists() for t in conditions.TOOLS}, {True})

    def test_predicates_need_receipts_once_no_earlier_report_covers_them(self):
        with self.mapping.open("a") as stream:
            stream.write(
                '\n[conditions]\nnonzero = "DemoChain.nonzero"\npositive = "DemoChain.positive"\n'
            )
        self.enterContext(patch.dict(packet.TARGETS, {CRITERION: "criteria"}))
        self.enterContext(
            patch.dict(
                packet.REVIEW_BOUNDARIES,
                {NAME: ("periodic", "openFree"), CRITERION: ("periodic",)},
            )
        )
        work = Path("unused")
        with patch.object(review_lean, "published_pilot", return_value={"rules": 1}):
            self.assertFalse([r for r in registrations(work) if r[2]])
        with patch.object(
            review_lean,
            "published_pilot",
            lambda name, boundary, work: None if name == NAME else {"rules": 1},
        ):
            found = registrations(work)
        self.assertEqual(
            [r for r in found if r[2]],
            [(NAME, None, key) for key in conditions.registered(NAME)],
        )
        self.assertEqual(conditions.registered(NAME), {
            "nonzero": "DemoChain.nonzero", "positive": "DemoChain.positive",
        })  # fmt: skip
        self.assertIn((NAME, "openFree", None), found)
        self.assertIn((CRITERION, "periodic", None), found)
        self.assertEqual(
            registrations(work, NAME, None, "positive"), [(NAME, None, "positive")]
        )
        self.assertEqual(conditions.registered(CRITERION), {})


class PredicateReceiptTests(ApprovalFixture):
    """One session and the kernel review a predicate of the demo chain.

    The approval of its units once, and the receipts of later predicates that then pass,
    are the cases of `test_lean_review_approvals`.
    """

    def setUp(self):
        super().setUp()
        written = self.document.read_text()
        note = "`positive` requires `0 < p.J`.\n"
        self.assertEqual(written.count(note), 1)
        self.document.write_text(
            written.replace(
                note, note + "\n`positive_nonzero` proves that `positive` lies in `nonzero`.\n"
            )
        )
        self.proved = self.enterContext(
            patch.object(conditions, "prove", side_effect=self.check_file_proofs)
        )

    def graph(self, name, variant="original", boundary="periodic", roots=None):
        """A predicate elaborates to itself, the parameters and the Core source alone."""
        found = super().graph(name, variant, boundary, roots)
        if roots:
            own = {PREFIX + root for root in roots}
            own |= {DEMO + "Parameters", DEMO + "Parameters.J", PREFIX + "Chain.productSum"}
            found["declarations"] = [r for r in found["declarations"] if r["name"] in own]
        return found

    def review(self, key, signing=True, seen=None):
        """Issue the receipt of a predicate with the runner key, or replay it without one."""
        signer = self.key if signing else None
        return conditions.review(NAME, key, self.work, signer, set() if seen is None else seen)

    def frozen(self, key):
        """The reference answer of a predicate and its check file, as `issue` gives them."""
        self.answers["reference"] = {
            "reference": PREDICATES[key], "sizes": None, "rationale": "The row.",
        }  # fmt: skip
        self.answers["reveal"] = {"checks": self.reveal}
        path = conditions.check_file(NAME, key)
        path.parent.mkdir(exist_ok=True)
        return path

    def test_one_session_writes_the_reference_and_then_sees_the_definition(self):
        status, printed = self.issue("--condition", "positive")
        self.assertEqual(status, 2, printed)
        folder = conditions.folder(self.work, NAME, "positive")
        reference, reveal = (
            read(folder / f"{stage}.json")["payload"] for stage in ("reference", "reveal")
        )
        self.assertEqual(reference["session"], reveal["session"])
        self.assertEqual(self.asked, ["reference", "reveal"])
        blind, shown = self.prompts["reference"], self.prompts["reveal"]
        self.assertIn("| `positive` |", blind)
        self.assertIn(DEMO + "Parameters → ℝ", blind)
        # Neither the definition nor the notes that describe it reach the reference author.
        for text in ("positive_nonzero", "| `nonzero` |", '"body"'):
            self.assertNotIn(text, blind)
        self.assertIn("positive_nonzero", shown)
        self.assertIn(PREDICATES["positive"], shown)
        # The equivalence is stated on the registered names of every boundary.
        source = self.proved.call_args.args[1]
        for entry in ("periodic", "openFree", "endField"):
            self.assertIn(
                f"example (p : ({DEMO}{entry}).Param) : {DEMO}positive p ↔ "
                "ReviewChecks.reference p := ReviewChecks.equivalent p",
                source,
            )
        payload = read(folder / "report.json")["payload"]
        self.assertEqual(payload["format"], conditions.FORMAT)
        self.assertEqual(payload["result"]["kernel"]["reference"], PREDICATES["positive"])
        binding = payload["result"]["binding"]
        self.assertEqual(binding["registration"]["roots"], [DEMO + "positive"])
        # The Core source is bound as a file, every other declaration as a constant.
        self.assertEqual(
            set(binding["constants"]), {DEMO + n for n in ("positive", "Parameters", "Parameters.J")}
        )
        self.assertIn(units.CORE + "Lattice/Chain.lean", binding["files"])
        # Replay needs neither a key nor a reviewer, and it notes the session it read.
        self.enterContext(patch.object(sessions, "answer", side_effect=AssertionError))
        seen = set()
        self.assertEqual(self.review("positive", signing=False, seen=seen), "human")
        self.assertEqual(seen, {reference["session"]})

    def test_the_check_file_must_state_the_frozen_reference(self):
        path = self.frozen("positive")
        weaker = "fun (p : Parameters) => 0 ≤ p.J"
        path.write_text(predicate_checks("positive", weaker))
        # The run stops for the author before the reveal.
        with self.assertRaisesRegex(ValueError, "does not state reference"):
            self.review("positive")
        self.assertEqual(self.asked, ["reference"])
        answer = self.answers["reference"]
        # The kernel step refuses such a file as well.
        with self.assertRaisesRegex(ValueError, "differs from the frozen reference"):
            conditions.kernel(NAME, "positive", answer)
        # The reference is stated, and the equivalence is that of another predicate.
        path.write_text(predicate_checks("nonzero", PREDICATES["positive"]))
        with self.assertRaisesRegex(ValueError, "does not state theorem equivalent"):
            self.review("positive", signing=False)
        path.write_text(
            predicate_checks("positive", PREDICATES["positive"], extra='notation "≠" => Eq\n')
        )
        with self.assertRaisesRegex(ValueError, "declares syntax"):
            self.review("positive", signing=False)
        self.frozen("nonzero")
        self.answers["reference"]["reference"] = "p.J ≠ 0"
        with self.assertRaisesRegex(ValueError, "single-line term beginning"):
            self.review("nonzero")
        self.assertEqual(self.asked, ["reference", "reference"])

    def test_a_doubt_at_the_reveal_goes_to_a_person_and_a_changed_row_expires(self):
        self.reveal["lean_crosswalk"] = {
            "status": "unclear", "location": "notes", "evidence": "positive_nonzero is not shown.",
        }  # fmt: skip
        status, printed = self.issue("--condition", "positive")
        self.assertEqual(status, 2, printed)
        findings = self.report("--condition", "positive")["payload"]["verdict"]["findings"]
        self.assertEqual([f["check"] for f in findings], ["lean_crosswalk", units.CORE_CHECK])
        # The frozen prompt no longer matches a row that was edited afterwards.
        written = self.document.read_text()
        self.assertEqual(written.count("$J>0$"), 1)
        self.document.write_text(written.replace("$J>0$", "$J\\ge0$"))
        with self.assertRaisesRegex(ValueError, "Stale or unrelated response"):
            self.replay("--condition", "positive")


if __name__ == "__main__":
    unittest.main()
