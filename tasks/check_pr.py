"""Check that a pull request keeps to one lane and that its title says what it does.

A pull request goes through one of three lanes, and the lane decides who has to
accept it. A statement waits for a signed review. A result waits for the Lean kernel
and the verifier and for no signature. Infrastructure is read by a maintainer as
code. A change that needs two of them waits for the slower one as a whole, and so a
pull request stays in one. The shared Lean library, `Core/` and `Knowledge/`, goes
in a pull request of its own.

The lane is read from the paths that the pull request changes, compared with the
commit of the target branch it was merged onto for the test. The title then opens
with a verb of that lane, and names what the change is about by its registered name.

    python3 tasks/check_pr.py --base HEAD^1

The title, the description and the labels are read from the environment variables
PR_TITLE, PR_BODY and PR_LABELS, the last as a JSON list of names.
"""

import argparse
import json
import os
import re
import subprocess
import sys
from pathlib import Path

import tomllib

ROOT = Path(__file__).resolve().parents[1]
GUIDE = "CONTRIBUTING.md#pull-requests-and-merging"

STATEMENT, RESULT, INFRASTRUCTURE, LIBRARY = (
    "statement",
    "result",
    "infrastructure",
    "shared library",
)
# The verbs that open a title, each with its Chinese form. A title in either lane of
# content opens with one of its verbs, and no other title does.
VERBS = {
    STATEMENT: {"Specify": "表述", "Formalize": "形式化", "Revise": "修订"},
    RESULT: {"Register": "登记", "Prove": "证明", "Correct": "更正"},
}
RESERVED = {
    word: lane
    for lane, verbs in VERBS.items()
    for pair in verbs.items()
    for word in pair
}
# How a title states each expectation of the registry.
VERDICTS = {
    "holds": ("holds", "成立"),
    "fails": ("fails", "不成立"),
    "not_applicable": ("not applicable", "不适用"),
}
TITLE_LIMIT = 110
# A pull request above this many files draws a remark and is not refused.
FILE_LIMIT = 30
# A maintainer sets this label on a change that cannot be split, such as a new kind
# of relation, whose definition, tools and guides depend on one another.
EXCEPTION = "lane-exception"
# The three headings of the pull request template, each by the words that mark it.
SECTIONS = (
    ("贡献内容", "Contribution"),
    ("请审核者核对", "For reviewers"),
    ("验证依据", "Verification"),
)

LEAN = "Lean4QIntegrability/"
REVIEW_TARGETS = "tasks/lean_review/targets/"
RECORDS = "catalog/results/"
TARGETS = "verifier/targets/"
PROOFS = (LEAN + "Results/", TARGETS)
SPECIFICATIONS = ("catalog/models/", "catalog/criteria/")
# The first prefix that a path starts with gives its lane. None is for a file that
# follows whatever the pull request is about: a generated file, an entry of the
# literature library, or a receipt, which belongs to what it signs.
RULES = (
    (LEAN + "Tasks/", None),
    ("Lean4QIntegrability.lean", None),
    ("STATUS.md", None),
    ("catalog/references/", None),
    ("catalog/reviews/", None),
    ("catalog/criterion_reviews/", None),
    ("catalog/lean_reviews/", None),
    ("catalog/relation_reviews/", None),
    (LEAN + "Core/", LIBRARY),
    (LEAN + "Knowledge/", LIBRARY),
    ("catalog/models/", STATEMENT),
    ("catalog/criteria/", STATEMENT),
    ("catalog/sites.md", STATEMENT),
    ("catalog/boundaries.md", STATEMENT),
    ("catalog/terms.md", STATEMENT),
    (LEAN + "Models/", STATEMENT),
    (LEAN + "Criteria/", STATEMENT),
    (REVIEW_TARGETS, STATEMENT),
    ("tasks/registry/", RESULT),
    ("catalog/knowledge/", RESULT),
    (LEAN + "Results/", RESULT),
    (TARGETS, RESULT),
    ("solving/", RESULT),
    (RECORDS, RESULT),
)


def page(path):
    """The English page that a translation or a record of a pair belongs to."""
    for suffix in (".i18n.toml", ".zh.md"):
        if path.endswith(suffix):
            return path.removesuffix(suffix) + ".md"
    return path


def shared_by_a_family(path, is_file):
    """Whether a file under the review targets is shared by the objects of a family.

    The directory of an object holds a `target.py`. A file above every such directory,
    like `targets/spin_half/hooks.py`, is read by the review of each object below it,
    and is a tool of the review like the programs that issue the reports.
    """
    folder = path.rsplit("/", 1)[0]
    while len(folder) >= len(REVIEW_TARGETS):
        if is_file(folder + "/target.py"):
            return False
        folder = folder.rsplit("/", 1)[0]
    return True


def lane_of(status, path, is_file=lambda path: (ROOT / path).is_file()):
    """The lane of one changed file, or None when it follows the others.

    `status` is the letter that `git diff --name-status` gives it.
    """
    path = page(path)
    name = path.rsplit("/", 1)[-1]
    # The guide of the knowledge base lists its theorems, and each registration of a
    # relation adds a row to it.
    if path == "catalog/knowledge/README.md":
        return None
    # Any other guide is infrastructure wherever it lies, and so is a page among the
    # registry files. An overview is generated.
    if name == "README.md" or (
        path.startswith("tasks/registry/") and name.endswith(".md")
    ):
        return INFRASTRUCTURE
    if name == "INDEX.md" and path.startswith("catalog/"):
        return None
    # A record that existed before is issued again, as after a change to the
    # statement it binds. A new one comes with its proof.
    if path.startswith(RECORDS) and status == "M":
        return None
    if path.startswith(REVIEW_TARGETS) and shared_by_a_family(path, is_file):
        return INFRASTRUCTURE
    for prefix, lane in RULES:
        if path.startswith(prefix):
            return lane
    return INFRASTRUCTURE


def lanes(changes, is_file=lambda path: (ROOT / path).is_file()):
    """{lane: its changed files}, without the files that follow the others."""
    found = {}
    for status, path in changes:
        lane = lane_of(status, path, is_file)
        if lane is not None:
            found.setdefault(lane, []).append(path)
    return found


def lane_problems(found, labels=()):
    """Why the changed files do not make one pull request, and the lane if they do."""
    if len(found) <= 1:
        return next(iter(found), None), []
    lines = [
        (
            f"The pull request changes files of {len(found)} lanes. Split it so that "
            f"each pull request keeps to one, and merge them in order. {GUIDE}"
        )
    ]
    for lane in sorted(found, key=lambda lane: (len(found[lane]), lane)):
        files = sorted(found[lane])
        shown = ", ".join(files[:5]) + (", …" if len(files) > 5 else "")
        lines.append(f"  {lane} ({len(files)}): {shown}")
    if EXCEPTION in labels:
        return None, [
            ("warning", "\n".join(lines) + f"\n  Let through by `{EXCEPTION}`.")
        ]
    lines.append(
        f"  A maintainer who finds that it cannot be split sets the label `{EXCEPTION}`."
    )
    return None, [("error", "\n".join(lines))]


def named(name, text):
    """Whether a registered name stands in a text as a word of its own."""
    return re.search(rf"(?<![A-Za-z0-9_]){re.escape(name)}(?![A-Za-z0-9_])", text)


def states(verdict, title):
    """Whether a title gives an expectation of the registry in either language."""
    english, chinese = VERDICTS[verdict]
    if verdict == "holds":
        # 不成立 is the word for `fails`, and it contains the word for `holds`.
        return named(english, title) or chinese in title.replace("不成立", "")
    return named(english, title) or chinese in title


def title_problems(title, lane, facts=None):
    """What a title lacks, given the lane of the change and what the change is about.

    `facts` holds `proves`, `specifies`, `names` and `verdicts`, as `read_facts` finds
    them. A missing key is not checked.
    """
    facts = facts or {}
    found = []
    if not title.strip():
        return ["The title is empty."]
    if len(title) > TITLE_LIMIT:
        found.append(
            f"The title has {len(title)} characters. The limit is {TITLE_LIMIT}."
        )
    if title != title.strip() or title.endswith((".", "。")):
        found.append("The title ends without a full stop and without spaces around it.")
    if re.match(r"\[?(wip|draft)\b", title, re.IGNORECASE):
        found.append(
            "Open unfinished work as a draft pull request and leave the title as it will be."
        )
    if re.search(r"#\d+", title):
        found.append(
            "Link an issue or a pull request in the description, not in the title."
        )

    first = title.split(" ", 1)[0]
    verbs = VERBS.get(lane)
    if verbs is None:
        if first in RESERVED:
            found.append(
                f"`{first}` opens the title of a {RESERVED[first]}, and this pull request "
                "changes none. Open the title with another word."
            )
        return found
    listed = ", ".join(f"{english} / {chinese}" for english, chinese in verbs.items())
    if first not in RESERVED:
        glued = next((word for word in RESERVED if title.startswith(word)), None)
        found.append(
            f"The title of a {lane} opens with one of {listed}, followed by a space."
            + (f" Put a space after `{glued}`." if glued else "")
        )
        return found
    if RESERVED[first] != lane:
        found.append(
            f"`{first}` opens the title of a {RESERVED[first]}, and the changed files "
            f"are those of a {lane}. Use one of {listed}."
        )
        return found

    verb = next(
        english for english, chinese in verbs.items() if first in (english, chinese)
    )
    if verb == "Prove" and facts.get("proves") is False:
        found.append(
            "`Prove` is for a pull request with a proof under "
            "`Lean4QIntegrability/Results/`. Use `Register` for a registration alone."
        )
    if verb == "Register" and facts.get("proves"):
        found.append("The pull request holds a proof. Open the title with `Prove`.")
    if verb == "Specify" and facts.get("specifies") is False:
        found.append(
            "`Specify` is for a new specification under `catalog/models/` or "
            "`catalog/criteria/`. Use `Revise` for a change to an existing one."
        )
    names = facts.get("names") or ()
    if names and not any(named(name, title) for name in names):
        found.append(
            "The title names what the change is about as it is registered. "
            "It has none of: " + ", ".join(sorted(names)) + "."
        )
    if verb == "Prove":
        for verdict in sorted(facts.get("verdicts") or ()):
            if not states(verdict, title):
                english, chinese = VERDICTS[verdict]
                found.append(
                    f"A proved target is registered as `{verdict}`. Say so in the title "
                    f"with `{english}` or `{chinese}`."
                )
    return found


def body_problems(body):
    """The headings of the template that a description leaves out or leaves empty."""
    text = re.sub(r"<!--.*?-->", "", body or "", flags=re.DOTALL)
    sections, current = {}, None
    for line in text.splitlines():
        if match := re.match(r"#{1,6}\s+(.*)", line):
            current = match[1]
            sections[current] = ""
        elif current is not None:
            sections[current] += line.strip()
    found = []
    for words in SECTIONS:
        filled = [
            content
            for heading, content in sections.items()
            if any(word.lower() in heading.lower() for word in words)
        ]
        if not any(filled):
            found.append(
                f"The description needs the heading `{' / '.join(words)}` of the "
                "pull request template with text below it."
            )
    return found


def size_remarks(found, facts):
    """Remarks on a pull request that is larger than one unit of its lane."""
    remarks = []
    count = sum(len(files) for files in found.values())
    if count > FILE_LIMIT:
        remarks.append(
            f"The pull request changes {count} files besides receipts and generated "
            f"files. Above {FILE_LIMIT}, consider whether it holds more than one unit."
        )
    criteria = sorted(facts.get("criteria") or ())
    if len(criteria) > 1:
        remarks.append(
            "The targets proved here belong to several criteria: "
            + ", ".join(criteria)
            + ". A pull request of results is about one criterion on one model."
        )
    return remarks


def git(*arguments, root=ROOT):
    return subprocess.run(
        ["git", *arguments], cwd=root, check=True, capture_output=True, text=True
    ).stdout


def changed(base, root=ROOT):
    """[(status, path)] for every file that differs from the base commit."""
    lines = git("diff", "--name-status", "--no-renames", "-z", base, "HEAD", root=root)
    parts = lines.split("\0")
    return list(zip(parts[0::2], parts[1::2], strict=False))


def tables(text, *keys):
    """The tables of a registry file, each as the values that identify it."""
    try:
        data = tomllib.loads(text)
    except tomllib.TOMLDecodeError:
        return {}
    return {
        tuple(str(entry.get(key)) for key in keys): entry
        for kind in ("task", "specialization")
        for entry in data.get(kind, [])
        if isinstance(entry, dict)
    }


def registered_names(table):
    """The models, the criteria and the relation that a record or a mapping names."""
    if not isinstance(table, dict):
        return set()
    values = [
        table.get(key) for key in ("model", "criterion", "from", "to", "relation")
    ]
    listed = table.get("criteria")
    values += listed if isinstance(listed, list) else []
    return {value for value in values if isinstance(value, str)}


def read_facts(changes, base, root=ROOT):
    """What the change is about, read from the files it adds and alters.

    `names` are the registered names that a title can use for it. `verdicts` and
    `criteria` are those of the targets that it registers a proof for. A conclusion
    that a relation carries over from such a target gets a record here too, with a
    generated proof, and is not counted: it may be of another criterion.
    """
    names, verdicts, criteria = set(), set(), set()
    proved = {
        path.removeprefix(TARGETS).removesuffix(".toml")
        for status, path in changes
        if status == "A" and path.startswith(TARGETS)
    }

    def read(path):
        file = root / path
        return file.read_text(encoding="utf-8") if file.is_file() else None

    def old(path):
        try:
            return git("show", f"{base}:{path}", root=root)
        except subprocess.CalledProcessError:
            return ""

    for status, path in changes:
        english = page(path)
        stem = english.rsplit("/", 1)[-1].rsplit(".", 1)[0]
        if path.startswith(RECORDS) and status == "A" and (text := read(path)):
            record = json.loads(text)
            names.update(registered_names(record))
            if record.get("expectation") in VERDICTS and record.get("target") in proved:
                verdicts.add(record["expectation"])
                criteria.add(record.get("criterion"))
        elif re.fullmatch(r"tasks/registry/[^/]+\.toml", path):
            keys = ("model", "criterion", "condition", "boundary", "general")
            before, after = tables(old(path), *keys), tables(read(path) or "", *keys)
            for key in before.keys() ^ after.keys() | {
                key for key in before.keys() & after.keys() if before[key] != after[key]
            }:
                names.update(part for part in key[:2] if part != "None")
        elif path.startswith(("catalog/knowledge/", *SPECIFICATIONS)) and stem not in (
            "README",
            "INDEX",
        ):
            names.add(stem)
            mapping = read(english.removesuffix(".md").removesuffix(".toml") + ".toml")
            try:
                data = tomllib.loads(mapping or "")
            except tomllib.TOMLDecodeError:
                data = {}
            if isinstance(data.get("id"), str):
                names.add(data["id"])
            # The mapping of a relation names its criteria, and a covering its model.
            relation = data.get("relation")
            if isinstance(relation, dict):
                names.update(registered_names(relation))
                names.update(registered_names(relation.get("domain")))
        elif match := re.match(LEAN + r"(?:Models|Criteria)/([^/]+)/", path):
            names.add(match[1])
    return {
        "proves": any(
            page(path).startswith(PROOFS) and not page(path).endswith("README.md")
            for _, path in changes
        ),
        "specifies": any(
            status == "A"
            and path.startswith(SPECIFICATIONS)
            and path.endswith(".md")
            and page(path).rsplit("/", 1)[-1] not in ("README.md", "INDEX.md")
            for status, path in changes
        ),
        "names": names,
        "verdicts": verdicts,
        "criteria": criteria - {None},
    }


def check(
    title, body, labels, changes, facts, is_file=lambda path: (ROOT / path).is_file()
):
    """[(level, message)] for a pull request, where level is `error` or `warning`."""
    found = lanes(changes, is_file)
    lane, notes = lane_problems(found, labels)
    # With files of several lanes there is no lane to hold the title to.
    if len(found) <= 1:
        notes += [("error", line) for line in title_problems(title, lane, facts)]
    notes += [("error", line) for line in body_problems(body)]
    notes += [("warning", line) for line in size_remarks(found, facts)]
    return lane, notes


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--base", default="HEAD^1", help="the commit to compare with")
    base = parser.parse_args().base
    title = os.environ.get("PR_TITLE", "")
    body = os.environ.get("PR_BODY", "")
    labels = json.loads(os.environ.get("PR_LABELS") or "[]")
    changes = changed(base)
    lane, notes = check(title, body, labels, changes, read_facts(changes, base))
    for level, message in notes:
        if os.environ.get("GITHUB_ACTIONS"):
            print(f"::{level}::" + message.split("\n")[0])
        print(f"{level}: {message}", file=sys.stderr)
    if any(level == "error" for level, _ in notes):
        sys.exit(f"The pull request does not follow the rules in {GUIDE}")
    print(f"Lane: {lane or 'none, only receipts and generated files'}. Title: {title}")


if __name__ == "__main__":
    main()
