"""Replay the Lean reviews that a change can affect.

`review_lean.py check` replays every registered review. A replay contacts no reviewer
and is decided by the files it reads, so a review none of whose files changed since a
commit that passed gives the same result again. This command measures a change from
`--base` and replays the reviews whose files it touches:

- the toolchain, the dependencies, a review tool, a shared catalog or the workflow
  reaches every review, and so does a path this command does not know;
- the mapping of an entry, its upstream receipt and the shared files of its review
  target reach the reviews of that entry;
- the English specification of an entry reaches the reviews that read a changed part
  of it, see `Scope.reach_page`, and its translation reaches none;
- the directory of one boundary or one subdomain, in the review target or among the
  signed reports, reaches that review alone;
- a Lean module reaches the entries whose registered module imports it;
- an entry of the literature library reaches the entries whose specification names it.

The measure is sound only from a commit where every review passed. A pull request is
measured from the default branch. A push to that branch is measured with `--since`
from the newest commit of it where this job passed, see tasks/last_verified.py, and a
run of a night or by hand runs `--all`, which is `review_lean.py check`.

`--since` moves only the measure. A replay still compares the declaration of a
criterion with the one at `--base`, the commit just before the change: the crosswalk
of a criterion names the declaration it was issued against, and a criterion that
changed twice since an older commit would name another one.

This file is no review tool that a signed report binds, see `policy` in review_lean.py.
"""

import argparse
import json
import subprocess
import sys
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parent.parent
EVERY = "every review"
LIBRARY = "catalog/references/references.bib"
LEDGER = "catalog/lean_reviews/approved_units"
# Read by every replay: the Lean toolchain and its dependencies.
BUILD = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")
# Where nothing is read by a replay. `verifier/` and the task registry only feed the
# printed lists of affected tasks and proofs, which stay out of the signed result.
UNREAD = ("docs/", "verifier/", ".github/ISSUE_TEMPLATE/", ".github/pull_request_template.md")
# Files at the top of the repository that no replay reads.
UNREAD_AT_TOP = (".md", ".i18n.toml", "LICENSE", ".gitignore")
# In a specification directory: the contribution guide and the generated overview.
UNREAD_PAGES = ("README", "INDEX")
# Files under `tasks/` that are no review tool and still need the job: its unit tests.
TESTS = "tasks/test_"
# Reviews read the English specification. The translation and the record of the pair
# belong to the bilingual check.
TRANSLATION = (".zh.md", ".i18n.toml")
# The receipt of the review that every Lean review of an entry checks first.
UPSTREAM = {"models": "catalog/reviews", "criteria": "catalog/criterion_reviews"}


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True)


def changes(base):
    """{path: status letter} of the files that differ between `base` and HEAD."""
    rows = git("diff", "--name-status", "--no-renames", base, "HEAD").splitlines()
    return {path: status for status, path in (row.split("\t", 1) for row in rows)}


def label(registration):
    name, boundary, subdomain = registration
    return f"{name}/{boundary}" if boundary else f"{name}/conditions/{subdomain}"


def report_folder(work, registration):
    name, boundary, subdomain = registration
    return work / name / boundary if boundary else work / name / "conditions" / subdomain


def entry_name(path):
    """The entry a file of a specification directory belongs to, or None for a page."""
    stem = PurePosixPath(path).name.split(".")[0]
    return None if stem in UNREAD_PAGES else stem


def library_changes(base):
    """The keys of the literature library whose entries differ between `base` and HEAD."""
    import references

    def library(commit):
        found = git("ls-tree", "--name-only", commit, "--", LIBRARY).strip()
        return references.read(git("show", f"{commit}:{LIBRARY}"))[0] if found else {}

    old, new = library(base), library("HEAD")
    return {
        key
        for key in old.keys() | new.keys()
        if key not in old
        or key not in new
        or (old[key].kind, old[key].fields) != (new[key].kind, new[key].fields)
    }


def reviewed_sections(kind):
    """The sections that the upstream review of a model or a criterion binds."""
    if kind == "models":
        from model_review.packet import REVIEWED
    else:
        from criterion_review.packet import REVIEWED
    return REVIEWED


def readings(name, kind, registrations, work, source, stated):
    """What each review of an entry reads of its specification, from the text alone.

    Returns the digests that the upstream receipt binds, then {registration: text}.
    The text of a review is the sections that its report binds, as its boundary or
    its subdomain reads them. It is None for a report that is replayed with the tools
    of an earlier commit, which may read the page in another way. `stated` gives the
    sections that the row of a subdomain is stated in besides the parameters, as the
    mapping registers them now. A change of the mapping reaches every review of the
    entry by itself.
    """
    from lean_review import conditions, packet
    from lean_review_versions import published_pilot
    from review_sections import section_digests

    blocks = packet.review_sections(name, source, kind)
    found = {}
    for registration in registrations:
        _, boundary, subdomain = registration
        if subdomain:
            found[registration] = conditions.reading(
                blocks, subdomain, stated.get(registration, ())
            )
        elif published_pilot(name, boundary, work) is not None:
            found[registration] = None
        elif kind == "models":
            found[registration] = packet.boundary_reading(blocks, boundary)
        else:
            found[registration] = blocks
    return section_digests(source, reviewed_sections(kind)), found


class Scope:
    """What a change needs of the lean-review job."""

    def __init__(self, base):
        import rehearse_submission
        import review_lean
        from lean_review import conditions, impact, packet, registry

        self.base = base
        self.work = ROOT / packet.WORK
        self.registrations = review_lean.registrations(self.work)
        # {subdomain registration: the sections its row is stated in besides the parameters}
        self.stated = {
            r: conditions.stated_in(r[0], r[2]) for r in self.registrations if r[2]
        }
        self.changed = changes(base)
        # A review tool is defined once, by the rehearsal of a submission.
        self.tools = rehearse_submission.tool_changes(base)
        self.tests = [p for p in self.changed if p.startswith(TESTS)]
        self.folders = {
            name: folder.relative_to(ROOT).as_posix()
            for name, folder in registry.FOLDERS.items()
        }
        self.category = dict(packet.TARGETS)
        self.documents = {
            name: (ROOT / packet.document_path(name)).read_text() for name in self.category
        }
        self.modules = {
            name: impact.imports(packet.mapping(name)["module"]) for name in self.category
        }
        self.library = None
        # {registration or EVERY: the changed paths that reach it}
        self.reasons = {}
        for path in sorted(self.changed):
            for reached in self.reach(path):
                self.reasons.setdefault(reached, []).append(path)

    def of(self, name, boundary=None, subdomain=None):
        """The registrations of an entry, or the one of a boundary or a subdomain.

        A boundary or a subdomain without a review of its own reaches every review of
        the entry: an early report of a model reads its predicates as well.
        """
        own = [r for r in self.registrations if r[0] == name]
        part = [
            r
            for r in own
            if (boundary is None or r[1] == boundary)
            and (subdomain is None or r[2] == subdomain)
        ]
        return part or own

    def reach(self, path):
        """The registrations a changed path reaches, or [EVERY]."""
        parts = PurePosixPath(path).parts
        if path in BUILD or path.startswith(".github/workflows/"):
            return [EVERY]
        if path.startswith(UNREAD) or (len(parts) == 1 and path.endswith(UNREAD_AT_TOP)):
            return []
        if parts[0] == "Lean4QIntegrability" or path == "Lean4QIntegrability.lean":
            if not path.endswith(".lean"):
                return []
            module = ".".join(PurePosixPath(path).with_suffix("").parts)
            return [
                r for name, found in self.modules.items() if module in found for r in self.of(name)
            ]
        if parts[0] == "tasks":
            return self.reach_tasks(path)
        if parts[0] == "catalog":
            return self.reach_catalog(path, parts[1:])
        return [EVERY]

    def reach_tasks(self, path):
        if path in self.tools:
            return [EVERY]
        for name, folder in self.folders.items():
            if not path.startswith(folder + "/"):
                continue
            inner = PurePosixPath(path).relative_to(folder).parts
            if inner[0] == "boundaries" and len(inner) > 2:
                return self.of(name, boundary=inner[1])
            if inner[0] == "conditions" and len(inner) > 1:
                return self.of(name, subdomain=inner[1].split(".")[0])
            return self.of(name)
        # A test, a guide, the task registry, or the directory of a withdrawn entry.
        return []

    def reach_catalog(self, path, parts):
        kind = parts[0]
        if path == LIBRARY:
            # A specification cites a work by its key in backticks.
            if self.library is None:
                self.library = library_changes(self.base)
            return [
                r
                for name, document in self.documents.items()
                if any(f"`{key}`" in document for key in self.library)
                for r in self.of(name)
            ]
        # The receipts of proofs under `results` are replayed by check_core.py. No
        # review reads them: a review settles a statement, and a proof changes none.
        if kind in ("templates", "knowledge", "references", "results"):
            return []
        if kind in ("models", "criteria") and len(parts) == 2:
            name = entry_name(path)
            if self.category.get(name) != kind or path.endswith(TRANSLATION):
                return []
            return self.reach_page(path, name) if path.endswith(".md") else self.of(name)
        upstream = {"reviews": "models", "criterion_reviews": "criteria"}
        if kind in upstream and len(parts) == 2 and not parts[1].startswith("_"):
            name = entry_name(path)
            return self.of(name) if self.category.get(name) == upstream[kind] else []
        if path.startswith(LEDGER + "/"):
            return self.reach_ledger(path)
        if kind == "lean_reviews" and len(parts) > 3 and parts[2] == "conditions":
            return self.of(parts[1], subdomain=parts[3])
        if kind == "lean_reviews" and len(parts) > 2:
            return self.of(parts[1], boundary=parts[2])
        # The shared catalogs of sites, boundaries and terms, and their approval.
        return [EVERY]

    def reach_page(self, path, name):
        """The reviews of an entry that read a changed part of its English specification.

        A replay reads the page in two ways. It checks the upstream receipt, which
        binds a digest of each section of the model or criterion review, and it binds
        the review sections as its own boundary or subdomain reads them. A review for
        which both are the same at the base and now reads the same text again, so a
        change elsewhere on the page reaches no review, and a change in the Lean
        correspondence reaches the boundaries and subdomains that read the changed
        part. A change in a section of the upstream review reaches every review of
        the entry, which all check that receipt.

        Whatever cannot be compared reaches every review of the entry as well: a page
        that was added or removed, an upstream receipt that does not bind these
        digests, and text that the tools of today cannot split. A report that is
        replayed with the tools of an earlier commit is reached by any change of the
        page, since those tools may read it in another way.
        """
        own = self.of(name)
        if self.changed[path] != "M":
            return own
        kind = self.category[name]
        try:
            receipt = json.loads((ROOT / UPSTREAM[kind] / f"{name}.json").read_text())
            bound = receipt["payload"]["binding"]["sections"]
            before, old = readings(
                name, kind, own, self.work, git("show", f"{self.base}:{path}"), self.stated
            )
            now, new = readings(name, kind, own, self.work, (ROOT / path).read_text(), self.stated)
        except Exception:  # noqa: BLE001  Whatever fails here, replay the reviews of the entry.
            return own
        if not before == now == bound:
            return own
        return [r for r in own if old[r] is None or old[r] != new[r]]

    def reach_ledger(self, path):
        """An approval added to the ledger is read with the report it was given for.

        More approvals settle more reports and unsettle none. One that was changed or
        removed can leave any report waiting, so it reaches every review.
        """
        if self.changed[path] != "A":
            return [EVERY]
        try:
            payload = json.loads((ROOT / path).read_text())["payload"]
            found = self.of(payload["target"], boundary=payload["boundary"])
        except (OSError, ValueError, KeyError, TypeError):
            return [EVERY]
        return found or [EVERY]

    @property
    def everything(self):
        return EVERY in self.reasons

    @property
    def selected(self):
        if self.everything:
            return list(self.registrations)
        return [r for r in self.registrations if r in self.reasons]

    @property
    def needed(self):
        """Whether the job has anything to do: a replay, the rehearsal or its tests."""
        return bool(self.reasons or self.tools or self.tests)

    def describe(self):
        lines = []
        if self.everything:
            shown = ", ".join(self.reasons[EVERY][:5])
            more = len(self.reasons[EVERY]) - 5
            lines.append(
                f"Every review is replayed: {shown}"
                + (f" and {more} more" if more > 0 else "")
                + f" changed since {self.base}"
            )
            return lines
        for r in self.registrations:
            if r in self.reasons:
                lines.append(f"{label(r)}: replayed, changed {', '.join(self.reasons[r])}")
            else:
                lines.append(f"{label(r)}: unchanged since {self.base}, not replayed")
        return lines


def sessions(folder):
    """The reviewer sessions behind the stages of one report."""
    found = set()
    for path in sorted(folder.glob("*.json")):
        payload = json.loads(path.read_text()).get("payload")
        if isinstance(payload, dict) and payload.get("session"):
            found.add(payload["session"])
    return found


def replay(scope, base=None):
    """Replay the selected reviews as `review_lean.py check` replays all of them.

    The sessions of the reviews that are not replayed count as seen, so a session
    that a changed report shares with an unchanged one is still refused. `base` is the
    commit that a replay compares a criterion declaration with, by default the one
    the change was measured from.
    """
    import review_lean
    from lean_review import conditions

    selected = scope.selected
    seen = set()
    for r in scope.registrations:
        if r not in selected:
            seen.update(sessions(report_folder(scope.work, r)))
    review_lean.command(["lake", "build", "--wfail"])
    decisions = [
        review_lean.review_target(
            name, boundary, scope.work, None, scope.base if base is None else base, seen
        )
        if boundary
        else conditions.review(name, subdomain, scope.work, None, seen)
        for name, boundary, subdomain in selected
    ]
    if "revise" in decisions:
        return 1
    return 0 if all(d in review_lean.DONE for d in decisions) else 2


def plan(base):
    """The scope of a change, or the reason why it could not be measured."""
    try:
        import review_lean

        review_lean.check_coverage()
        return Scope(base), None
    except Exception as error:  # noqa: BLE001  Whatever fails here, replay everything.
        return None, f"{type(error).__name__}: {error}"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument(
        "--base",
        required=True,
        help="The commit before the change, where every review passed unless --since "
        "names an earlier one",
    )
    parser.add_argument(
        "--since",
        help="Measure the change from this commit, where every review passed, "
        "instead of --base",
    )
    parser.add_argument("--all", action="store_true", help="Replay every review")
    parser.add_argument("--plan", action="store_true", help="Say what would run, and stop")
    parser.add_argument(
        "--output", type=Path, help="With --plan, append lean_review=true or false here"
    )
    args = parser.parse_args()
    def commit(name):
        return git("rev-parse", "--verify", "--end-of-options", name + "^{commit}").strip()

    base = commit(args.base)
    check = [sys.executable, "tasks/review_lean.py", "check", "--base", base]
    if args.all:
        return subprocess.call(check, cwd=ROOT)
    scope, failure = plan(commit(args.since) if args.since else base)
    if scope is None:
        print(f"The change could not be measured, so every review is replayed. {failure}")
    else:
        print("\n".join(scope.describe()), flush=True)
    if args.plan:
        needed = scope is None or scope.needed
        if scope is not None and not needed:
            print("Nothing that the lean-review job reads changed")
        if args.output:
            with args.output.open("a") as out:
                out.write(f"lean_review={'true' if needed else 'false'}\n")
        return 0
    if scope is None or scope.everything:
        return subprocess.call(check, cwd=ROOT)
    if not scope.selected:
        return 0
    return replay(scope, base)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (
        OSError,
        ValueError,
        TypeError,
        KeyError,
        IndexError,
        subprocess.SubprocessError,
    ) as error:
        sys.exit(f"Lean review failed: {error}")
