"""Checks that a person has read what the propositions of relations are stated with (Python 3.11+).

The proposition of a registered relation is put together by tasks/generate.py.
The models, criteria and subdomains it names have Lean reviews of their own.
Two kinds of Lean text in it have none, and a maintainer signs for them here.

1. The definition of the relation itself: `Model.Specializes`,
   `Criterion.Implies`, `Criterion.Excludes` or `Criterion.Covers` in
   `Core/Catalog/Relation.lean`, and `Model.range`, which states the domain of
   a cover.  An approval binds the digest that `Core/interface.json` records,
   so each definition is signed once and again only after its meaning changes.
2. The predicate of the extra hypotheses of a criterion relation.  An approval
   binds the source file that declares it.

`--check` fails while a stated proposition uses a definition or a predicate that
no signed approval covers at its current digest.  `--approve` signs the ones
that are still missing and appends the record.  Nothing here runs Lean: the
interface snapshot is kept current by tasks/check_core.py.
"""

import argparse
import hashlib
import json
import sys
from pathlib import Path

import generate
from model_review import signatures
from model_review.evaluate import require, words
from model_review.signatures import authenticated, sign
from model_review.storage import read, save

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "Lean4QIntegrability."
SNAPSHOT = ROOT / "Lean4QIntegrability" / "Core" / "interface.json"
APPROVALS = ROOT / "catalog" / "relation_reviews" / "approvals.json"
ROLE = "relation-human"
# The signed Lean reviews bind signatures.py, so this role is registered from here.
signatures.ROLES.setdefault(ROLE, ("RELATION_HUMAN_PUBLIC_KEY", ROLE))
# The definition that states each kind of relation.
DEFINITIONS = {
    "specialization": PREFIX + "Model.Specializes",
    "implies": PREFIX + "Criterion.Implies",
    "excludes": PREFIX + "Criterion.Excludes",
    "covers": PREFIX + "Criterion.Covers",
}
# What else the proposition of a kind is stated with. The domain of a cover is the
# range of a model on a subdomain; the model and the subdomain have Lean reviews.
ALSO = {"covers": (PREFIX + "Model.range",)}


def interface(path=None):
    """Declaration -> "kind digest" for every declaration of the Core snapshot."""
    modules = json.loads((path or SNAPSHOT).read_text())
    return {name: entry for names in modules.values() for name, entry in names.items()}


def units(rows, declarations, root=None):
    """What the stated relation propositions use that no Lean review covers, each with its digest."""
    root = root or ROOT
    found = {}
    for row in rows:
        if not row.get("statement"):
            continue
        for name in (DEFINITIONS[row["kind"]], *ALSO.get(row["kind"], ())):
            require(name in declarations, f"{name} is not in the Core interface snapshot")
            found[name] = declarations[name]
        predicate = row.get("hypothesis")
        if predicate:
            source = root / (predicate["module"].replace(".", "/") + ".lean")
            require(source.is_file(), f"No Lean source for {predicate['module']}")
            digest = hashlib.sha256(source.read_bytes()).hexdigest()[:16]
            found[PREFIX + predicate["declaration"]] = f"source {digest}"
    return dict(sorted(found.items()))


def record(names, reviewer, reason):
    require(
        words(reviewer) and words(reason),
        "An approval names its reviewer and gives a reason",
    )
    require(names, "Nothing is waiting for approval")
    return {"approved": dict(sorted(names.items())), "reviewer": reviewer, "reason": reason}


def approved(path=None):
    """Every (name, digest) pair covered by the signed approvals.  A bad signature fails the run."""
    path = path or APPROVALS
    pairs = set()
    for envelope in read(path) if path.exists() else []:
        payload = authenticated(envelope, ROLE)
        expected = record(payload["approved"], payload["reviewer"], payload["reason"])
        require(payload == expected, "Malformed approval")
        pairs.update(payload["approved"].items())
    return pairs


def unapproved(found, pairs):
    return {name: digest for name, digest in found.items() if (name, digest) not in pairs}


def approve(found, reviewer, reason, key, path=None):
    """Append a signed approval of what has none at its current digest and return it."""
    path = path or APPROVALS
    missing = unapproved(found, approved(path))
    envelope = sign(record(missing, reviewer, reason), key, ROLE)
    # Checked before it is written: a key that CI does not trust leaves no record.
    authenticated(envelope, ROLE)
    save(path, [*(read(path) if path.exists() else []), envelope])
    return missing


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--check",
        action="store_true",
        help="reject a relation proposition stated with an unapproved definition or predicate",
    )
    mode.add_argument(
        "--approve",
        action="store_true",
        help="maintainers only: sign an approval of what has none",
    )
    parser.add_argument("--reviewer", help="with --approve: the maintainer's name")
    parser.add_argument(
        "--reason", help="with --approve: what was compared and why it is accepted"
    )
    parser.add_argument(
        "--key", type=Path, help="with --approve: the maintainer's private signing key"
    )
    args = parser.parse_args()
    found = units(generate.relations()[2], interface())
    if args.approve:
        require(
            args.reviewer and args.reason and args.key,
            "--approve needs --reviewer, --reason and --key",
        )
        names = approve(found, args.reviewer, args.reason, args.key)
        print(f"Approved {len(names)} item(s):")
        for name, digest in names.items():
            print(f"  {name.removeprefix(PREFIX)}  {digest}")
        return 0
    missing = unapproved(found, approved()) if found else {}
    if missing:
        print(
            f"{len(missing)} item(s) used by relation propositions have no maintainer approval:",
            file=sys.stderr,
        )
        for name, digest in missing.items():
            print(f"  {name.removeprefix(PREFIX)}  {digest}", file=sys.stderr)
        print(
            "A maintainer compares each definition with the meaning written in "
            "tasks/registry/relations/README.md and signs with --approve.",
            file=sys.stderr,
        )
        return 1
    print(f"Relation propositions: {len(found)} definition(s) and predicate(s) approved.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, TypeError, OSError) as error:
        print(error, file=sys.stderr)
        sys.exit(1)
