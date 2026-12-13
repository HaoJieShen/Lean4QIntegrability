"""Review one registered subdomain predicate against its row of the model specification.

A predicate has a receipt of its own. It binds the row of its subdomain, the notes that
name it and the constants the predicate elaborates to, and nothing of the other
predicates. Adding a subdomain therefore leaves every other report valid.

A row is a condition on the parameters, and by default it is written with them alone.
The receipt then binds nothing of the Hamiltonian. A row can instead be written with
what the section「Hamiltonian」defines, such as the single-site operators. The model then
registers that section for the subdomain, see `stated_in`, and the receipt reads and
binds the text of it that every boundary shares.

One session writes the predicate from the row before it sees the definition. The kernel
proves the registered predicate equivalent to that reference, and the same session then
compares the definition and the notes.

A row can also admit some chain lengths only. A predicate constrains the parameters
and cannot say so, and the model then registers a size set for the subdomain, see
`catalog_paths.size_sets`. The same session writes the admitted lengths as a second
term, and the kernel proves the registered set equivalent to it at every positive
length. A row that restricts the chain length without a registered set, or a set
without such a row, goes to a person.
"""

import json
import os
import re

from catalog_paths import size_sets
from model_review.evaluate import require
from model_review.packet import digest
from model_review.signatures import authenticated
from model_review.storage import read
from review_catalogs import catalog_text

from . import registry, units
from .checks import (
    definition,
    ignores_binder,
    prove,
    reference_command,
    unlinted,
    waiting,
)
from .evidence import upstream
from .packet import (
    HAMILTONIAN,
    HERE,
    PREFIX,
    ROOT,
    TARGETS,
    WORK,
    constants,
    document_path,
    environment,
    inspect,
    mapping,
    review_sections,
    section_text,
    shared_text,
    specification_binding,
    subdomain_sections,
)
from .pipeline import Pilot, core_vocabulary, fingerprint

FORMAT = "lean-condition-v2"
FOLDER = "conditions"
CHECKS = ("condition", "sizes", "lean_crosswalk")
STATUSES = ("match", "mismatch", "extension", "unclear")
# The table of a model mapping that names, for a subdomain, the sections its row is
# stated in besides the parameters, and the sections that it may name.
STATED = "sections"
READABLE = (HAMILTONIAN,)
OPENING = "fun (p : Parameters) =>"
SIZES_OPENING = "fun (N : ℕ) =>"
# The tools that issue and replay a predicate receipt. A boundary report binds the others.
TOOLS = (
    "conditions.py",
    "condition-reference.md",
    "condition-reveal.md",
    "Inspect.lean",
    "checks.py",
    "evidence.py",
    "packet.py",
    "pipeline.py",
    "registry.py",
    "sessions.py",
    "units.py",
)
SHARED = (
    "tasks/review_catalogs.py",
    "tasks/model_review/evaluate.py",
    "tasks/model_review/signatures.py",
)
# A check file states the reference and proves the equivalence. It changes no syntax.
FORBIDDEN = re.compile(
    r"^\s*(?:(?:local|scoped|private|protected)\s+)*"
    r"(?:notation|macro|macro_rules|syntax|infixl|infixr|infix|prefix|postfix|"
    r"instance|attribute|elab|elab_rules|set_option|alias|export)\b",
    re.MULTILINE,
)


def registered(name):
    """The subdomain predicates that a model registers, by subdomain ID."""
    if TARGETS[name] != "models":
        return {}
    return mapping(name).get("conditions", {})


def folder(work, name, key):
    return work / name / FOLDER / key


def check_file(name, key):
    return registry.folder(name) / registry.CONDITIONS / (key + ".lean")


def issue_command(name, key, work):
    """The command that issues the receipt of one subdomain predicate."""
    line = f"python3 tasks/review_lean.py run --target {name} --condition {key}"
    if work.resolve() != (ROOT / WORK).resolve():
        line += f" --work {work}"
    return line + " --key <signing key>"


def tools():
    """The tools that issue and replay a predicate receipt, each with its digest."""
    files = [*(HERE / tool for tool in TOOLS), *(ROOT / path for path in SHARED)]
    return {os.path.relpath(p, ROOT): digest(p.read_bytes()) for p in sorted(files)}


def policy(name, key):
    """The files a predicate receipt depends on: its tools and its own check file."""
    path = check_file(name, key)
    require(
        path.exists(),
        f"Missing {os.path.relpath(path, ROOT)}: it states the frozen reference of "
        f"{key} and proves the registered predicate equivalent to it",
    )
    found = tools() | {os.path.relpath(path, ROOT): digest(path.read_bytes())}
    return dict(sorted(found.items()))


def stated_in(name, key):
    """The sections that the row of a subdomain is stated in besides the parameters.

    The mapping of a model holds a `[sections]` table from subdomain ID to a list of
    section titles. A subdomain without a row there is stated with the parameters
    alone, and its receipt reads nothing else. The only section a row can be stated
    in is「Hamiltonian」, which defines the single-site operators.
    """
    spec = mapping(name)
    table = spec.get(STATED, {})
    where = f"catalog/models/{name}.toml"
    require(
        isinstance(table, dict)
        and all(
            isinstance(titles, list)
            and titles
            and all(isinstance(title, str) for title in titles)
            and len(set(titles)) == len(titles)
            for titles in table.values()
        ),
        f"`[{STATED}]` of {where} gives each subdomain a list of section titles "
        f'without repetition, as in `subdomain = ["{HAMILTONIAN}"]`',
    )
    extra = sorted(set(table) - set(spec.get("conditions", {})))
    require(
        not extra,
        f"`[{STATED}]` of {where} names {', '.join(extra)}, and `[conditions]` "
        "registers no predicate for it. The table belongs to registered subdomains",
    )
    unknown = sorted({title for titles in table.values() for title in titles} - set(READABLE))
    require(
        not unknown,
        f"`[{STATED}]` of {where} names {', '.join(unknown)}. The row of a subdomain "
        f"can be stated in {', '.join(READABLE)} alone",
    )
    return tuple(title for title in READABLE if title in table.get(key, ()))


def reading(blocks, key, stated=()):
    """What the review of one predicate reads of the review sections of its model.

    Its row, the parameters and its notes. Of each section the row is stated in, the
    text that every boundary shares: a subdomain holds on each boundary, and what the
    specification writes for one boundary is read by the report of that boundary.
    """
    found = subdomain_sections(blocks, key)
    if not stated:
        return found
    shared = shared_text(blocks)
    missing = [title for title in stated if title not in shared]
    require(
        not missing,
        f"The row of {key} is stated in {', '.join(missing)}, and the specification "
        "has no such section",
    )
    return {**{title: shared[title] for title in stated}, **found}


def sections(name, key):
    source = (ROOT / document_path(name)).read_text()
    return reading(review_sections(name, source), key, stated_in(name, key))


def size_set(name, key):
    """The size set that the model registers for a subdomain, or None."""
    return size_sets(mapping(name), f"catalog/models/{name}.toml").get(key)


def roots(name, key):
    """The declarations a receipt reads: the predicate and the size set, if registered."""
    found = size_set(name, key)
    return [registered(name)[key], *([found] if found else [])]


def binding(name, key, graph):
    spec = mapping(name)
    return {
        **specification_binding(name, sections(name, key)),
        "registration": {
            "id": spec["id"],
            "module": spec["module"],
            "condition": key,
            "sizes": size_set(name, key),
            "roots": [r["name"] for r in graph["roots"]],
        },
        # The upstream protocol names of the parameters and their Lean projections.
        "fields": dict(registry.settings(name).FIELDS),
        "constants": constants(graph),
        "files": environment(graph),
    }


def structure(name, graph):
    """The fields of the parameter structure with their elaborated types."""
    record = PREFIX + mapping(name)["id"] + ".Parameters"
    rows = {r["name"]: r for r in graph["declarations"]}
    require(record in rows, f"{name}: the predicate does not range over {record}")
    return {
        "name": "Parameters",
        "fields": {f.rsplit(".", 1)[1]: rows[f]["type"] for f in rows[record]["fields"]},
    }


def vocabulary(name, text, graph):
    """What the author of a row that is stated beyond the parameters may write with.

    The Core declarations behind the predicate, each with its type, and the catalog
    entries that the text cites. The declarations of the model stay unseen: the author
    writes each operator out from the specification.
    """
    return {
        "core_vocabulary": core_vocabulary(graph),
        "catalogs": {
            path: catalog_text(ROOT, section_text(text), path)
            for path in specification_binding(name, text)["catalogs"]
        },
    }


def reference_prompt(name, key, graph):
    # The notes describe the implementation and are withheld until the reveal.
    text = {k: v for k, v in sections(name, key).items() if k != "Lean notes"}
    material = {
        "subdomain": key,
        "specification": section_text(text),
        "structure": structure(name, graph),
        "parameter_fields": dict(registry.settings(name).FIELDS),
    }
    if stated_in(name, key):
        material |= vocabulary(name, text, graph)
    return (
        (HERE / "condition-reference.md").read_text()
        + "\n"
        + json.dumps(material, ensure_ascii=False)
    )


def frozen_term(answer, key):
    """The term of a frozen reference answer, a single line that opens as the prompt asks."""
    term = answer.get("reference") if isinstance(answer, dict) else None
    require(
        isinstance(term, str) and "\n" not in term and term.startswith(OPENING),
        f"The reference of {key} is not a single-line term beginning '{OPENING}'",
    )
    return term


def frozen_sizes(answer, key):
    """The chain lengths a frozen reference answer admits, as a term, or None.

    None says that the row places no condition on the chain length.
    """
    require(
        isinstance(answer, dict) and "sizes" in answer,
        f"The reference of {key} does not say whether the row restricts the chain length",
    )
    term = answer["sizes"]
    require(
        term is None
        or (isinstance(term, str) and "\n" not in term and term.startswith(SIZES_OPENING)),
        f"The sizes of {key} are neither null nor a single-line term beginning "
        f"'{SIZES_OPENING}'",
    )
    return term


def compared_sizes(name, key, answer):
    """The frozen term of the sizes when the model registers a set to compare with it.

    The kernel compares the two only when both exist. One without the other is a
    finding for a person, see `adjudicate`.
    """
    term = frozen_sizes(answer, key)
    return term if term is not None and size_set(name, key) else None


def reference_definition(term):
    """The frozen reference as the check file of a predicate states it."""
    return definition("reference", "Parameters → Prop", term)


def sizes_definition(term):
    """The frozen chain lengths as the check file states them."""
    return definition("referenceSizes", "ℕ → Prop", term)


def definitions(name, key, answer):
    """The definitions that the check file states for a frozen reference, by name."""
    found = {"reference": reference_definition(frozen_term(answer, key))}
    sizes = compared_sizes(name, key, answer)
    if sizes is not None:
        found["referenceSizes"] = sizes_definition(sizes)
    return found


def equivalence_statement(name, key):
    """The theorem that proves the registered predicate equivalent, as stated."""
    predicate = mapping(name)["conditions"][key].rsplit(".", 1)[-1]
    return f"theorem equivalent (p : Parameters) :\n    {predicate} p ↔ reference p"


def sizes_statement(name, key):
    """The theorem that proves the registered size set equivalent, as stated.

    Every chain family admits positive sizes alone, so the set and the reference need
    not agree on zero.
    """
    sizes = size_set(name, key).rsplit(".", 1)[-1]
    return (
        "theorem sizesEquivalent (N : ℕ) :\n"
        f"    0 < N → (N ∈ {sizes} ↔ referenceSizes N)"
    )


def statements(name, key, answer):
    """The theorems of a check file, each under the name of what a file may lack."""
    found = {"theorem equivalent": equivalence_statement(name, key)}
    if compared_sizes(name, key, answer) is not None:
        found["theorem sizesEquivalent"] = sizes_statement(name, key)
    return found


def unstated(name, key, answer):
    """What the check file of a predicate lacks of the frozen reference, by name.

    This is the textual part of the check, which needs no kernel: each definition with
    its signed term, and the statement of each theorem.
    """
    stated, proved = definitions(name, key, answer), statements(name, key, answer)
    path = check_file(name, key)
    if not path.exists():
        return [*stated, *proved]
    source = path.read_text()
    missing = [declared for declared, text in stated.items() if text not in source]
    for label, statement in proved.items():
        # The statement may be broken into lines in another way.
        pattern = r"\s+".join(map(re.escape, statement.split("\n    ")))
        if not re.search("^" + pattern + " :=", source, re.MULTILINE):
            missing.append(label)
    return missing


def kernel(name, key, answer):
    """Prove the registered predicate equivalent to the frozen reference.

    With a registered size set and frozen sizes, prove those two equivalent as well.
    """
    spec = mapping(name)
    predicate = spec["conditions"][key]
    term, sizes = frozen_term(answer, key), compared_sizes(name, key, answer)
    path = check_file(name, key)
    require(
        path.exists(),
        f"The reference of {key} is frozen. State it in {path.name} of the folder "
        f"{registry.CONDITIONS}/ of this target and prove the registered predicate equivalent",
    )
    source = path.read_text()
    require(
        not FORBIDDEN.search(source),
        f"The check file of {key} declares syntax, instances or options",
    )
    require(
        not unstated(name, key, answer),
        f"The check file of {key} differs from the frozen reference",
    )
    for text in definitions(name, key, answer).values():
        if ignores_binder(text.split(":=\n  ", 1)[1].removesuffix("\n")):
            # The check file may set no option and cannot change the signed term. The
            # runner keeps the linter off the definitions whose text it prescribes.
            source = unlinted(source, text)
    # Stated on the registered names, so that nothing in the check file can stand in
    # for the predicate or for the parameter type of a registered boundary.
    closing = "".join(
        f"\nexample (p : ({PREFIX}{entry}).Param) : {PREFIX}{predicate} p ↔ "
        "ReviewChecks.reference p := ReviewChecks.equivalent p\n"
        for entry in spec["boundaries"].values()
    )
    if sizes is not None:
        closing += (
            f"\nexample (N : ℕ) : 0 < N → (N ∈ {PREFIX}{size_set(name, key)} ↔ "
            "ReviewChecks.referenceSizes N) := ReviewChecks.sizesEquivalent N\n"
        )
    axioms = prove(name, source + closing)
    require("equivalent" in axioms, "Missing equivalence theorem")
    require(
        sizes is None or "sizesEquivalent" in axioms,
        "Missing equivalence theorem of the sizes",
    )
    return {
        "reference": term,
        # What the row says of the chain length, what the model registers for it,
        # and whether the kernel compared the two.
        "sizes": {
            "reference": frozen_sizes(answer, key),
            "registered": size_set(name, key),
            "proved": sizes is not None,
        },
        "axioms": axioms,
    }


def reveal_prompt(name, key, graph, proved):
    material = {
        "subdomain": key,
        "specification": section_text(sections(name, key)),
        "registered": mapping(name)["conditions"][key],
        "registered_sizes": size_set(name, key),
        "definitions": graph["declarations"],
        "kernel": proved,
        "required_checks": list(CHECKS),
    }
    return (
        (HERE / "condition-reveal.md").read_text()
        + "\n"
        + json.dumps(material, ensure_ascii=False)
    )


def findings(answer):
    checks = answer.get("checks") if isinstance(answer, dict) else None
    require(
        isinstance(checks, dict) and set(CHECKS) <= set(checks),
        "The reveal does not cover " + ", ".join(CHECKS),
    )
    for name, row in checks.items():
        require(
            isinstance(row, dict)
            and row.get("status") in STATUSES
            and all(
                isinstance(row.get(k), str) and row[k].strip()
                for k in ("evidence", "location")
            ),
            f"Invalid finding: {name}",
        )
    return checks


def unmatched_sizes(sizes):
    """Why the kernel could not compare the sizes of a subdomain, or None.

    `sizes` is that part of the kernel result. The row and the registration have to
    agree on whether the subdomain restricts the chain length at all.
    """
    reference, declared = sizes["reference"], sizes["registered"]
    if reference is not None and declared is None:
        return (
            f"The reference reads a restriction of the chain length from the row, "
            f"{reference}, and the model registers no size set for this subdomain. "
            "Propositions on it would range over every size of the model"
        )
    if reference is None and declared is not None:
        return (
            f"The model registers the size set {declared} for this subdomain, and the "
            "reference reads no restriction of the chain length from the row"
        )
    return None


def adjudicate(checks, unreviewed=(), sizes=None):
    """The equivalence is proved before a report exists. A doubt goes to a person.

    So do sizes that the kernel could not compare, and units that no domain reviewer
    has approved. A receipt that waits on units alone is settled at replay once the
    ledger holds each, see `units.settlement`.
    """
    found = [
        {"check": name, "decision": "human", "evidence": row["evidence"]}
        for name, row in checks.items()
        if row["status"] != "match"
    ]
    doubt = unmatched_sizes(sizes) if sizes else None
    if doubt:
        found.append({"check": "registered_sizes", "decision": "human", "evidence": doubt})
    if unreviewed:
        found.append(
            {"check": units.CORE_CHECK, "decision": "human", "evidence": list(unreviewed)}
        )
    return {"decision": "human" if found else "pass", "findings": found}


def identity(name, key):
    predicates = registered(name)
    require(key in predicates, f"Unregistered subdomain predicate {name}/{key}")
    return {"target": name, "condition": key, "declaration": predicates[key]}


def review(name, key, work, signing_key, seen):
    """Issue or independently replay the receipt of one registered predicate."""
    who = identity(name, key)
    shared = tools()
    where = folder(work, name, key)
    if signing_key:
        where.mkdir(parents=True, exist_ok=True)
    # A replay that finds no stage or no receipt names this folder and the command.
    pilot = Pilot(where, signing_key, issue_command(name, key, work))
    kept = units.kept(where, f"{name}/{key}")
    if check_file(name, key).exists():
        units.replaceable(where, policy(name, key), signing_key, kept)
    print(f"Checking {name}/{key} ({who['declaration']})", flush=True)
    # The row is read from a specification whose own review is current.
    upstream(name)
    graph = inspect(name, roots=roots(name, key))
    bound = binding(name, key, graph)
    reference = pilot.review("reference", reference_prompt(name, key, graph))
    answer = reference["payload"]["answer"]
    frozen_term(answer, key)
    # The check file can only be written once the reference is frozen. A run stops
    # here for its author, before the kernel and the reveal.
    missing = unstated(name, key, answer)
    if missing:
        selection = f"--target {name} --condition {key}"
        raise waiting(
            where / "reference.json",
            check_file(name, key),
            missing,
            reference_command(selection, work),
        )
    rules = policy(name, key)
    require(
        all(rules[path] == value for path, value in shared.items()),
        "Review rules changed during run",
    )
    proved = kernel(name, key, answer)
    frozen = pilot.record(
        "definition",
        {
            **who,
            "binding": bound,
            "reference_sha256": fingerprint(reference),
            "kernel": proved,
        },
    )
    reveal = pilot.review(
        "reveal",
        reveal_prompt(name, key, graph, proved),
        fingerprint(frozen),
        reference["payload"]["session"],
    )
    checks = findings(reveal["payload"]["answer"])
    ledger = units.entries(work)
    unreviewed = units.unreviewed(
        where, bound, units.reviewed(ledger), signing_key is not None and kept is None
    )
    verdict = adjudicate(checks, unreviewed, proved["sizes"])
    require(
        not seen.intersection(pilot.sessions.values()),
        "Reviewer session reused across targets",
    )
    seen.update(pilot.sessions.values())
    require(
        policy(name, key) == rules and binding(name, key, graph) == bound,
        "Review inputs changed during run",
    )
    report = pilot.report(
        {
            "format": FORMAT,
            "reviewer_model": reference["payload"]["model"],
            **who,
            "policy": rules,
            "stages": {
                stage: fingerprint(read(where / (stage + ".json")))
                for stage in ("reference", "definition", "reveal")
            },
            "result": {"binding": bound, "kernel": proved, "checks": checks},
            "verdict": verdict,
        },
        kept,
    )
    sha = fingerprint(report)
    # The signed receipt keeps its verdict. Its decision follows the approvals on file.
    decision, said = units.status(where, work, who, sha, report["payload"], ledger)
    print(f"{name}/{key}: {decision}, report SHA-256 {sha}", flush=True)
    for finding in verdict["findings"]:
        print(" ", finding)
    for line in said:
        print(" ", line)
    if unmatched_sizes(proved["sizes"]):
        # The stages after the reference were signed for the registration as it is.
        stages = " and ".join(
            os.path.relpath(where / (stage + ".json"), ROOT) for stage in ("definition", "reveal")
        )
        print(
            f"  To compare the sizes, change the `[sizes]` table of the model or the row, "
            f"remove {stages}, and run again. The frozen reference is used again."
        )
    return decision


def awaiting(name, key, work, sha):
    """The identity and binding of a report that awaits a domain reviewer."""
    who = identity(name, key)
    envelope = read(folder(work, name, key) / "report.json")
    data = authenticated(envelope, "lean-review")
    require(
        data["format"] == FORMAT
        and data["policy"] == policy(name, key)
        and all(data.get(k) == v for k, v in who.items())
        and fingerprint(envelope) == sha,
        "Report, review target or policy changed",
    )
    require(
        data["result"]["binding"]
        == binding(name, key, inspect(name, roots=roots(name, key))),
        "Registered Lean predicate or specification changed since review",
    )
    require(
        data["verdict"]["decision"] == "human", "Report is not awaiting domain approval"
    )
    return who, data["result"]["binding"]
