"""Which Lean reviews a change reaches, and that an unmeasured change reaches them all.

A pull request once replayed every review, whatever it changed: a page of the
documentation or the specification of a model without a formalization waited for the
mutations of every registered chain. These cases describe a repository in tables, so
they hold whichever entries are registered.
"""

import contextlib
import io
import json
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import lean_review_versions
import replay_changed_reviews
from replay_changed_reviews import EVERY, Scope, reviewed_sections
from review_sections import section_digests
from test_lean_review_sections import CRITERION_DOC, MODEL_DOC

PERIODIC = ("demo_chain", "periodic", None)
OPEN = ("demo_chain", "openFree", None)
NONZERO = ("demo_chain", None, "nonzero")
CRITERION = ("demo_criterion", "periodic", None)
CHAIN = [PERIODIC, OPEN, NONZERO]
TARGET = "tasks/lean_review/targets/spin_half/demo_chain"
REPORTS = "catalog/lean_reviews"
LEDGER = REPORTS + "/approved_units"


def scope(changed, tools=(), library=()):
    """A scope over two entries, without a repository behind it."""
    made = object.__new__(Scope)
    made.base = "base"
    made.work = Path("catalog/lean_reviews")
    made.registrations = [*CHAIN, CRITERION]
    made.stated = {}
    made.changed = dict(changed)
    made.tools = list(tools)
    made.tests = [p for p in made.changed if p.startswith(replay_changed_reviews.TESTS)]
    made.folders = {
        "demo_chain": TARGET,
        "demo_criterion": "tasks/lean_review/targets/demo_criterion",
    }
    made.category = {"demo_chain": "models", "demo_criterion": "criteria"}
    made.documents = {
        "demo_chain": "The chain of `Bethe1931`.",
        "demo_criterion": "The condition of `Reshetikhin1983`, not of Bethe1931.",
    }
    made.modules = {
        "demo_chain": {
            "Lean4QIntegrability.Models.DemoChain",
            "Lean4QIntegrability.Core.Spin.Pauli",
        },
        "demo_criterion": {
            "Lean4QIntegrability.Criteria.DemoCriterion",
            "Lean4QIntegrability.Core.Spin.Pauli",
            "Lean4QIntegrability.Core.Lattice.Chain",
        },
    }
    made.library = set(library)
    made.reasons = {}
    for path in sorted(made.changed):
        for reached in made.reach(path):
            made.reasons.setdefault(reached, []).append(path)
    return made


class ReachTests(unittest.TestCase):
    def reached(self, path, status="M", **given):
        found = scope({path: status}, **given)
        return EVERY if found.everything else found.selected

    def test_what_no_replay_reads_reaches_no_review(self):
        for path in (
            "README.md",
            "CONTRIBUTING.zh.md",
            "README.i18n.toml",
            "LICENSE",
            "docs/local_setup.md",
            ".github/ISSUE_TEMPLATE/model.yml",
            ".github/pull_request_template.md",
            "verifier/targets.toml",
            "catalog/models/README.md",
            "catalog/models/INDEX.zh.md",
            "catalog/templates/model.md",
            "catalog/knowledge/README.md",
            "catalog/references/INDEX.md",
            # The receipt of a proof. A submission of one once replayed every review.
            "catalog/results/DemoChain_DemoCriterion_periodic.json",
            "Lean4QIntegrability/Results/DemoChain/DemoCriterion.lean",
            # A model that has no formalization yet, with its upstream receipt.
            "catalog/models/other_chain.md",
            "catalog/models/other_chain.i18n.toml",
            # Reviews read the English specification of an entry.
            "catalog/models/demo_chain.zh.md",
            "catalog/models/demo_chain.i18n.toml",
            "catalog/criteria/demo_criterion.zh.md",
            "catalog/reviews/other_chain.json",
            # The propositions of the tasks import the models, and no model imports them.
            "Lean4QIntegrability.lean",
            "Lean4QIntegrability/Tasks/DemoChain_DemoCriterion_periodic.lean",
            "Lean4QIntegrability/Models/README.md",
            "tasks/registry/demo_chain.toml",
            "tasks/lean_review/README.md",
        ):
            with self.subTest(path=path):
                found = scope({path: "M"})
                self.assertEqual(found.selected, [])
                self.assertFalse(found.needed)

    def test_the_build_a_tool_and_an_unknown_path_reach_every_review(self):
        for path in (
            "lean-toolchain",
            "lake-manifest.json",
            "lakefile.toml",
            ".github/workflows/status.yml",
            "catalog/sites.md",
            "catalog/boundaries.zh.md",
            "catalog/reviews/_catalogs.human.json",
            # Neither of these is known here.
            "lakefile.lean",
            "scripts/build.sh",
            REPORTS + "/README.md",
        ):
            with self.subTest(path=path):
                self.assertEqual(self.reached(path), EVERY)
        tool = "tasks/lean_review/packet.py"
        self.assertEqual(self.reached(tool, tools=[tool]), EVERY)
        # The hooks of a family are a tool, as the rehearsal counts them.
        hooks = "tasks/lean_review/targets/spin_half/hooks.py"
        self.assertEqual(self.reached(hooks, tools=[hooks]), EVERY)

    def test_the_files_of_an_entry_reach_its_reviews(self):
        for path in (
            # A specification that cannot be compared with the base, as here.
            "catalog/models/demo_chain.md",
            "catalog/models/demo_chain.toml",
            "catalog/reviews/demo_chain.json",
            TARGET + "/target.py",
            TARGET + "/hooks.py",
        ):
            with self.subTest(path=path):
                self.assertEqual(self.reached(path), CHAIN)
        for path in (
            "catalog/criteria/demo_criterion.md",
            "catalog/criterion_reviews/demo_criterion.json",
            "tasks/lean_review/targets/demo_criterion/Checks.lean",
        ):
            with self.subTest(path=path):
                self.assertEqual(self.reached(path), [CRITERION])
        # A receipt in the directory of the other kind belongs to no entry.
        self.assertEqual(self.reached("catalog/criterion_reviews/demo_chain.json"), [])

    def test_the_files_of_one_boundary_or_subdomain_reach_that_review(self):
        cases = {
            TARGET + "/boundaries/openFree/Checks.lean": [OPEN],
            TARGET + "/boundaries/periodic/proof_plan.json": [PERIODIC],
            TARGET + "/conditions/nonzero.lean": [NONZERO],
            REPORTS + "/demo_chain/openFree/report.json": [OPEN],
            REPORTS + "/demo_chain/periodic/human.json": [PERIODIC],
            REPORTS + "/demo_chain/conditions/nonzero/reveal.json": [NONZERO],
            # A part without a review of its own reaches every review of its entry.
            REPORTS + "/demo_chain/twisted/report.json": CHAIN,
            TARGET + "/conditions/positive.lean": CHAIN,
            REPORTS + "/other_chain/periodic/report.json": [],
        }
        for path, expected in cases.items():
            with self.subTest(path=path):
                self.assertEqual(self.reached(path), expected)

    def test_a_lean_module_reaches_the_entries_that_import_it(self):
        cases = {
            "Lean4QIntegrability/Models/DemoChain.lean": CHAIN,
            "Lean4QIntegrability/Criteria/DemoCriterion.lean": [CRITERION],
            "Lean4QIntegrability/Core/Lattice/Chain.lean": [CRITERION],
            "Lean4QIntegrability/Core/Spin/Pauli.lean": [*CHAIN, CRITERION],
            "Lean4QIntegrability/Models/OtherChain.lean": [],
            "Lean4QIntegrability/Results/DemoChain/Proof.lean": [],
        }
        for path, expected in cases.items():
            with self.subTest(path=path):
                self.assertEqual(self.reached(path), expected)

    def test_a_library_entry_reaches_the_specifications_that_cite_it(self):
        library = replay_changed_reviews.LIBRARY
        self.assertEqual(self.reached(library, library={"Chiba2024"}), [])
        self.assertEqual(self.reached(library, library={"Bethe1931"}), CHAIN)
        self.assertEqual(
            self.reached(library, library={"Bethe1931", "Reshetikhin1983"}),
            [*CHAIN, CRITERION],
        )

    def test_an_approval_added_to_the_ledger_reaches_its_report(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / LEDGER).mkdir(parents=True)
            added = LEDGER + "/aa.json"
            (root / added).write_text(
                json.dumps({"payload": {"target": "demo_chain", "boundary": "openFree"}})
            )
            unknown = LEDGER + "/bb.json"
            (root / unknown).write_text(
                json.dumps({"payload": {"target": "other_chain", "boundary": "periodic"}})
            )
            (root / LEDGER / "cc.json").write_text("not a signed approval")
            with patch.object(replay_changed_reviews, "ROOT", root):
                self.assertEqual(self.reached(added, "A"), [OPEN])
                # Changed or removed, an approval can leave any report waiting.
                self.assertEqual(self.reached(added, "M"), EVERY)
                self.assertEqual(self.reached(added, "D"), EVERY)
                self.assertEqual(self.reached(unknown, "A"), EVERY)
                self.assertEqual(self.reached(LEDGER + "/cc.json", "A"), EVERY)

    def test_a_test_needs_the_job_and_no_replay(self):
        found = scope({"tasks/test_lean_review.py": "M"})
        self.assertEqual(found.selected, [])
        self.assertTrue(found.needed)

    def test_the_description_names_each_review_and_what_reached_it(self):
        path = TARGET + "/boundaries/openFree/Checks.lean"
        lines = scope({path: "M", "README.md": "M"}).describe()
        self.assertIn(f"demo_chain/openFree: replayed, changed {path}", lines)
        self.assertIn("demo_chain/periodic: unchanged since base, not replayed", lines)
        self.assertIn("demo_chain/conditions/nonzero: unchanged since base, not replayed", lines)
        lines = scope({"lean-toolchain": "M", path: "M"}).describe()
        self.assertEqual(lines, ["Every review is replayed: lean-toolchain changed since base"])


PAGES = {
    "models": ("catalog/models/demo_chain.md", MODEL_DOC, CHAIN),
    "criteria": ("catalog/criteria/demo_criterion.md", CRITERION_DOC, [CRITERION]),
}
NOTES = "\n### Parameter subdomains\n"


class PageTests(unittest.TestCase):
    """A changed specification reaches the reviews that read the changed part."""

    def reached(self, kind, edit, status="M", receipt=True, archived=()):
        path, before, _ = PAGES[kind]
        now = edit(before)
        self.assertNotEqual(now, before)
        upstream = Path(replay_changed_reviews.UPSTREAM[kind]) / (Path(path).stem + ".json")
        bound = section_digests(before, reviewed_sections(kind)) if receipt is True else receipt
        binding = {"policy": "current", **({} if bound is None else {"sections": bound})}

        def git(*args):
            self.assertEqual(args, ("show", f"base:{path}"))
            return before

        def published(name, boundary, work):
            return {"policy": "earlier"} if (name, boundary, None) in archived else None

        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            for file, text in ((path, now), (upstream, json.dumps({"payload": {"binding": binding}}))):
                (root / file).parent.mkdir(parents=True, exist_ok=True)
                (root / file).write_text(text)
            with (
                patch.object(replay_changed_reviews, "ROOT", root),
                patch.object(replay_changed_reviews, "git", git),
                patch.object(lean_review_versions, "published_pilot", published),
            ):
                return scope({path: status}).selected

    def test_text_that_no_review_reads_reaches_none(self):
        cases = {
            "a section outside both reviews": lambda s: s.replace("Each $Z_j$ commutes", "Every $Z_j$ commutes"),
            "a new section below the test table": lambda s: s.replace(
                "## Known symmetries", "## Standard forms\n\nA reading aid.\n\n## Known symmetries"
            ),
            "the language switch": lambda s: s.replace("demo_chain.zh.md", "demo.zh.md"),
        }
        for label, edit in cases.items():
            with self.subTest(label):
                self.assertEqual(self.reached("models", edit), [])
        self.assertEqual(
            self.reached("criteria", lambda s: s.replace("demo_criterion.zh.md", "demo.zh.md")), []
        )

    def test_the_lean_correspondence_reaches_the_reviews_that_read_the_changed_part(self):
        cases = {
            # The text that the report of every boundary reads, and no subdomain.
            "shared": (lambda s: s.replace("sums the bond term", "adds the bond term"), [PERIODIC, OPEN]),
            "one boundary": (
                lambda s: s.replace(NOTES, "\n### Boundary `openFree`\n\nNo closing bond.\n" + NOTES),
                [OPEN],
            ),
            "one subdomain": (lambda s: s.replace("requires `p.J ≠ 0`", "is `p.J ≠ 0`"), [NONZERO]),
        }
        for label, (edit, expected) in cases.items():
            with self.subTest(label):
                self.assertEqual(self.reached("models", edit), expected)
        edit = lambda s: s.replace("states the condition", "is the condition")
        self.assertEqual(self.reached("criteria", edit), [CRITERION])

    def test_a_row_stated_on_the_operators_is_read_with_the_shared_hamiltonian(self):
        """The reading of such a subdomain follows the text of「Hamiltonian」that every
        boundary shares. The reading of another subdomain holds nothing of that section."""
        shared = lambda s: s.replace("is the Pauli operator", "is the third Pauli operator")
        one = lambda s: s.replace("N-2$.", "N-2$ alone.")

        def read(source, stated):
            with patch.object(lean_review_versions, "published_pilot", return_value=None):
                found = replay_changed_reviews.readings(
                    "demo_chain", "models", CHAIN, Path(REPORTS), source, stated
                )[1]
            return found[NONZERO]

        registered = {NONZERO: ("Hamiltonian",)}
        for edit in (shared, one):
            self.assertNotEqual(edit(MODEL_DOC), MODEL_DOC)
            self.assertEqual(read(edit(MODEL_DOC), {}), read(MODEL_DOC, {}))
        self.assertNotIn("Hamiltonian", read(MODEL_DOC, {}))
        self.assertIn("Pauli operator", read(MODEL_DOC, registered)["Hamiltonian"])
        self.assertNotEqual(read(shared(MODEL_DOC), registered), read(MODEL_DOC, registered))
        self.assertEqual(read(one(MODEL_DOC), registered), read(MODEL_DOC, registered))

    def test_a_section_of_the_upstream_review_reaches_every_review_of_the_entry(self):
        cases = {
            "the summary": lambda s: s.replace("one nearest-neighbor coupling", "one coupling"),
            "the text of one boundary": lambda s: s.replace("N-2$.", "N-2$ alone."),
            "the row of one subdomain": lambda s: s.replace("The bond is present.", "A bond."),
            "the sources": lambda s: s.replace("classical Ising chain", "Ising chain"),
            # The receipt binds the line at which the test table begins.
            "a line above the test table": lambda s: s.replace("## Test cases", "\n## Test cases"),
        }
        for label, edit in cases.items():
            with self.subTest(label):
                self.assertEqual(self.reached("models", edit), CHAIN)
        edit = lambda s: s.replace("restates `Doe2020`", "is `Doe2020`")
        self.assertEqual(self.reached("criteria", edit), [CRITERION])

    def test_what_cannot_be_compared_reaches_every_review_of_the_entry(self):
        unread = lambda s: s.replace("Each $Z_j$ commutes", "Every $Z_j$ commutes")
        self.assertEqual(self.reached("models", unread), [])
        for status in "AD":
            with self.subTest(status=status):
                self.assertEqual(self.reached("models", unread, status=status), CHAIN)
        # An upstream receipt that binds the whole page, or other digests than these.
        self.assertEqual(self.reached("models", unread, receipt=None), CHAIN)
        self.assertEqual(self.reached("models", unread, receipt={"Hamiltonian": "0"}), CHAIN)
        # A report replayed with the tools of an earlier commit may read anything.
        self.assertEqual(self.reached("models", unread, archived=[OPEN]), [OPEN])
        self.assertEqual(self.reached("criteria", lambda s: s + "\n", archived=[CRITERION]), [CRITERION])
        # Text that the tools cannot split: a note that names no subdomain.
        broken = lambda s: s + "\nA note on no subdomain.\n"
        self.assertEqual(self.reached("models", broken), CHAIN)


class ReplayTests(unittest.TestCase):
    def setUp(self):
        self.work = Path(self.enterContext(TemporaryDirectory()))
        for registration, session in (
            (PERIODIC, "s-periodic"),
            (OPEN, "s-open"),
            (NONZERO, "s-nonzero"),
            (CRITERION, "s-criterion"),
        ):
            folder = replay_changed_reviews.report_folder(self.work, registration)
            folder.mkdir(parents=True)
            (folder / "reference.json").write_text(
                json.dumps({"payload": {"session": session}})
            )
            (folder / "report.json").write_text(json.dumps({"payload": {"verdict": {}}}))

    def replay(self, changed, decisions):
        import review_lean
        from lean_review import conditions

        found = scope(changed)
        found.work = self.work
        calls = []

        def boundary(name, boundary, work, key, base, seen):
            calls.append(((name, boundary, None), key, base, set(seen)))
            return decisions[(name, boundary, None)]

        def subdomain(name, subdomain, work, key, seen):
            calls.append(((name, None, subdomain), key, None, set(seen)))
            return decisions[(name, None, subdomain)]

        with (
            patch.object(review_lean, "command") as command,
            patch.object(review_lean, "review_target", boundary),
            patch.object(conditions, "review", subdomain),
        ):
            status = replay_changed_reviews.replay(found)
        command.assert_called_once_with(["lake", "build", "--wfail"])
        return status, calls

    def test_the_selected_reviews_are_replayed_without_a_key(self):
        changed = {
            REPORTS + "/demo_chain/openFree/report.json": "M",
            TARGET + "/conditions/nonzero.lean": "M",
        }
        status, calls = self.replay(changed, {OPEN: "pass", NONZERO: "human_approved"})
        self.assertEqual(status, 0)
        self.assertEqual([c[0] for c in calls], [OPEN, NONZERO])
        self.assertEqual([c[1] for c in calls], [None, None])
        self.assertEqual(calls[0][2], "base")
        # The sessions of the reviews that are not replayed are already seen.
        self.assertEqual(calls[0][3], {"s-periodic", "s-criterion"})

    def test_a_criterion_is_compared_with_the_commit_before_the_change(self):
        # The change is measured from an earlier commit. The crosswalk of a criterion
        # was issued against the declaration just before the change.
        import review_lean
        from lean_review import conditions

        found = scope({REPORTS + "/demo_chain/openFree/report.json": "M"})
        found.work = self.work
        bases = []
        with (
            patch.object(review_lean, "command"),
            patch.object(
                review_lean,
                "review_target",
                lambda name, boundary, work, key, base, seen: bases.append(base) or "pass",
            ),
            patch.object(conditions, "review", lambda *args: "pass"),
        ):
            self.assertEqual(replay_changed_reviews.replay(found, "before"), 0)
        self.assertEqual(bases, ["before"])

    def test_the_status_is_that_of_a_check(self):
        changed = {"catalog/models/demo_chain.md": "M"}
        done = {PERIODIC: "pass", OPEN: "units_approved", NONZERO: "pass"}
        self.assertEqual(self.replay(changed, done)[0], 0)
        self.assertEqual(self.replay(changed, {**done, OPEN: "human"})[0], 2)
        self.assertEqual(self.replay(changed, {**done, OPEN: "human", NONZERO: "revise"})[0], 1)


class CommandTests(unittest.TestCase):
    def main(self, *argv):
        out = io.StringIO()
        with (
            patch.object(sys, "argv", ["replay_changed_reviews.py", *argv]),
            patch.object(replay_changed_reviews, "git", lambda *args: "base\n"),
            contextlib.redirect_stdout(out),
        ):
            return replay_changed_reviews.main(), out.getvalue()

    def plan(self, planned):
        with TemporaryDirectory() as tmp:
            output = Path(tmp) / "output"
            output.write_text("lean=true\n")
            with patch.object(replay_changed_reviews, "plan", lambda base: planned):
                status, printed = self.main("--base", "base", "--plan", "--output", str(output))
            self.assertEqual(status, 0)
            return output.read_text(), printed

    def test_a_plan_says_whether_the_job_is_needed(self):
        written, printed = self.plan((scope({"README.md": "M"}), None))
        self.assertEqual(written, "lean=true\nlean_review=false\n")
        self.assertIn("Nothing that the lean-review job reads changed", printed)
        written, printed = self.plan((scope({"catalog/models/demo_chain.md": "M"}), None))
        self.assertEqual(written, "lean=true\nlean_review=true\n")
        self.assertIn("demo_chain/periodic: replayed", printed)

    def test_a_change_that_cannot_be_measured_replays_every_review(self):
        written, printed = self.plan((None, "ValueError: no review target"))
        self.assertEqual(written, "lean=true\nlean_review=true\n")
        self.assertIn("could not be measured", printed)
        with (
            patch.object(replay_changed_reviews, "plan", lambda base: (None, "KeyError: x")),
            patch.object(replay_changed_reviews.subprocess, "call", return_value=7) as call,
        ):
            status, _ = self.main("--base", "base")
        self.assertEqual(status, 7)
        self.assertEqual(call.call_args.args[0][1:], ["tasks/review_lean.py", "check", "--base", "base"])

    def test_a_failed_coverage_check_is_no_measure(self):
        import review_lean

        with patch.object(review_lean, "check_coverage", side_effect=ValueError("missing review")):
            found, failure = replay_changed_reviews.plan("base")
        self.assertIsNone(found)
        self.assertEqual(failure, "ValueError: missing review")

    def test_since_moves_the_measure_and_not_the_base(self):
        measured = []

        def plan(base):
            measured.append(base)
            return scope({"catalog/models/demo_chain.md": "M"}), None

        named = lambda *args: args[-1].removesuffix("^{commit}") + "\n"
        out = io.StringIO()
        with (
            patch.object(
                sys,
                "argv",
                ["replay_changed_reviews.py", "--base", "before", "--since", "verified"],
            ),
            patch.object(replay_changed_reviews, "git", named),
            patch.object(replay_changed_reviews, "plan", plan),
            patch.object(replay_changed_reviews, "replay", return_value=0) as replay,
            contextlib.redirect_stdout(out),
        ):
            self.assertEqual(replay_changed_reviews.main(), 0)
        self.assertEqual(measured, ["verified"])
        self.assertEqual(replay.call_args.args[1], "before")

    def test_every_review_or_none_needs_no_selection(self):
        with patch.object(replay_changed_reviews.subprocess, "call", return_value=0) as call:
            self.assertEqual(self.main("--base", "base", "--all")[0], 0)
            self.assertEqual(call.call_count, 1)
            everything = (scope({"lean-toolchain": "M"}), None)
            with patch.object(replay_changed_reviews, "plan", lambda base: everything):
                self.assertEqual(self.main("--base", "base")[0], 0)
            self.assertEqual(call.call_count, 2)
            nothing = (scope({"README.md": "M"}), None)
            with (
                patch.object(replay_changed_reviews, "plan", lambda base: nothing),
                patch.object(replay_changed_reviews, "replay") as replay,
            ):
                self.assertEqual(self.main("--base", "base")[0], 0)
            replay.assert_not_called()
            self.assertEqual(call.call_count, 2)


if __name__ == "__main__":
    unittest.main()
