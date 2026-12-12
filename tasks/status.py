"""Collect what the repository currently holds into STATUS.md and STATUS.zh.md (Python 3.11+).

The pages are committed so that they can be read on GitHub, but only CI writes
them: after each push to the default branch it runs this script with --write
and commits the result.  A contribution leaves them alone, so two open
contributions never conflict over them; without --write the script only builds
the pages, which checks that they can be generated.

The same run writes an overview of each specification directory to
catalog/models/INDEX.md and catalog/criteria/INDEX.md and their Chinese
versions.  An overview quotes each specification and is for browsing only.
catalog/references/INDEX.md lists the works of the literature library and who
cites each of them.

Models and criteria move through: named, stated rigorously (complete Markdown
spec), formalized (Lean declaration registered in the sibling TOML).  Both are
formalized one boundary at a time: the TOML maps each covered boundary to its
Lean declaration, an entry counts as formalized from its first boundary on,
and the boundaries still open are reported one by one.  An
expected result picks a model, a boundary, a subdomain and a criterion and
cites evidence.  It is a draft while it carries `draft = true`; without the
mark it is final, and then everything it refers to must be stated rigorously.
Once the model and the criterion have Lean declarations for its boundary and
the subdomain has a Lean predicate, a final entry
becomes a generated Lean proposition, which is then proved and verified.  A
registered relation, a specialization of models or an implication, exclusion
or cover of criteria, states a proposition of its own and goes through the same stages.
The page also lists what each relation carries from the final expected results
to another subdomain or criterion.  This
script reads catalog/, tasks/registry/, verifier/targets/ and
catalog/results/, reports where each item stands, and lists the next steps
that are open.
"""

import argparse
import difflib
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

import tomllib
import references
from catalog_markdown import (
    CODE,
    RULE,
    SPEC_ID,
    scope_boundaries,
    sections,
    settings,
    table_cells,
    table_rows,
    visible_lines,
)
from catalog_paths import (
    INDEX,
    OVERVIEWS,
    declarations,
    mappings,
    proof_targets,
    size_sets,
    specs,
)
from check_i18n import registry_fields
import generate
from expected_results import (
    EVIDENCE,
    RegistryError,
    default_target,
    hint,
    load,
    load_specializations,
)
from generate import statement as statement_name

ROOT = Path(__file__).resolve().parents[1]
TEMPLATES = Path(__file__).with_name("status_templates")
TITLE = re.compile(r"^# (.+?)\s*$", re.MULTILINE)
DRAFT = re.compile(r"^Specification status: incomplete\.", re.MULTILINE)
# A label records which side the literature files a criterion under.
# It is read by people only; nothing in Lean corresponds to it.
LABEL_ZH = {"integrable": "可积", "nonintegrable": "不可积"}
LABEL = re.compile(r"^Stable ID: `[^`\n]+`\. Label: ([^.\n]+)\.", re.MULTILINE)
REQUIRED = {
    "models": ("Hamiltonian", "Parameters and subdomains", "Test cases", "Sources and rationale"),
    "criteria": ("Criterion condition", "Scope", "Sources and rationale"),
}
SECTION_ZH = {
    "Sources and rationale": "来源与依据",
    "Criterion condition": "判别条件",
    "Scope": "适用范围",
    "Parameters and subdomains": "参数与子域",
    "Test cases": "测试用例",
    "Standard forms": "标准形",
}
NEEDS = {"named": "待写成严谨表述", "proposed": "待形式化"}
# The lists of open work on the status page, each in a third-level section of the
# template.  A list with nothing in it is left out together with its section.
OPEN_WORK = (
    "named_models",
    "named_criteria",
    "proposed_models",
    "proposed_criteria",
    "drafts",
    "domains",
    "boundaries",
    "statements",
    "proofs",
)
# Stands in for an empty list until its section is dropped from the page.
VOID = "\0"
# The English name of each kind of evidence; expected_results.EVIDENCE holds the Chinese one.
EVIDENCE_EN = {
    "known_theorem": "Theorem in the literature",
    "literature_to_adapt": "Literature result to adapt",
    "explicit_witness": "Explicit witness",
    "conjecture": "Conjecture",
}
# The table of a model spec that defines its subdomains, identified by its header.
SUBDOMAIN = ("Subdomain ID", "Exact condition", "Motivation")
# An optional section of a model spec that shows subdomains in familiar notation.
# It is read by people only: no review binds it and nothing in Lean corresponds to it.
# Once a spec has it, every subdomain has a row there.
STANDARD_FORMS = "Standard forms"
STANDARD_FORM = ("Subdomain ID", "Name", "Standard form", "Parameter values")
# The last two cells of a row whose subdomain has no single familiar form.  The key
# says whether the page is Chinese.
NO_FORM = {False: "None", True: "无"}
# Marks a row of the standard-form table as a member of the family of the nearest
# unmarked row above it.  The results site groups its rows by these families.
NESTED = "↳"
# What an overview quotes from a specification.  The key says whether the page is Chinese.
SUMMARY = {
    False: re.compile(
        r"^Stable ID: `[^`\n]+`\.(?: Label: [^.\n]+\.)?[ \t]*(.*)$", re.MULTILINE
    ),
    True: re.compile(
        r"^(?:稳定|建议) ID 为 `[^`\n]+`(?:[，,]\s*标签为[^。.\n]+)?[。.][ \t]*(.*)$",
        re.MULTILINE,
    ),
}
DRAFT_NOTE = {
    False: re.compile(r"^Specification status: incomplete\..*$", re.MULTILINE),
    True: re.compile(r"^表述状态[:：]\s*待补全.*$", re.MULTILINE),
}
# The section whose first displayed formula states the Hamiltonian or the condition.
FORMULA_SECTION = {
    "models": {False: "Hamiltonian", True: "Hamiltonian"},
    "criteria": {False: "Criterion condition", True: "判别条件"},
}
DISPLAY = re.compile(r"^[ \t]*\$\$(.+?)\$\$[ \t]*$", re.DOTALL | re.MULTILINE)
# Every model keeps its Lean files in its own directory below this namespace.
MODELS = "Lean4QIntegrability.Models"
# A Lean declaration of one of the given spellings of a name, at the start of a line.
DECLARES = (
    r"^[ \t]*(?:@\[[^\]\n]*\]\s*)?"
    r"(?:(?:private|protected|public|noncomputable|nonrec)[ \t]+)*"
    r"(?:def|abbrev|structure|inductive|class)[ \t]+(?:{})(?![\w.'])"
)
IMPORTS = r"^(?:public[ \t]+)?import[ \t]+{}[ \t]*$"


def wording(language):
    def choose(en, zh):
        return en if language == "en" else zh

    return choose


def field_text(row, name, language):
    # A draft may carry its text in one language only, so each page falls back to the other.
    if language == "zh":
        return row.get(name + "_zh") or row.get(name)
    return row.get(name) or row.get(name + "_zh")


def read(path):
    with path.open("rb") as stream:
        return tomllib.load(stream)


def rel(path):
    return path.relative_to(ROOT).as_posix()


def lean_path(module):
    return "/".join(module.split(".")) + ".lean"


def declares(source, name):
    """Whether Lean source text declares `name`, written in full or inside its namespace."""
    parts = name.split(".")
    spelling = "|".join(re.escape(".".join(parts[i:])) for i in range(len(parts)))
    return bool(re.search(DECLARES.format(spelling), source, re.MULTILINE))


def model_layout(key, data, where):
    """Yield where the Lean files of a model depart from the two-file layout.

    `Basic.lean` holds the parameter type, the Hamiltonian and the declaration
    of every boundary.  `Conditions.lean` imports it and holds the subdomain
    predicates, so a new subdomain leaves the file of the Hamiltonian
    untouched.  The mapping names `Conditions`, whose import shows both.  The
    comparison reads the source text and needs no Lean build.
    """
    basic, conditions = (f"{MODELS}.{key}.{name}" for name in ("Basic", "Conditions"))
    if data["module"] != conditions:
        yield (
            f"{where} 的 `module` 须为 `{conditions}`。"
            "模型的定义写在该目录的 `Basic.lean`，参数域的谓词写在 `Conditions.lean`。"
        )
        return
    files = [ROOT / lean_path(module) for module in (basic, conditions)]
    if not files[1].exists():
        # Reported with the other missing modules.
        return
    if not files[0].exists():
        yield (
            f"缺少 `{rel(files[0])}`。"
            "参数类型、Hamiltonian 和各边界的 `Model` 声明写在这个文件里。"
        )
        return
    texts = [path.read_text() for path in files]
    if not re.search(IMPORTS.format(re.escape(basic)), texts[1], re.MULTILINE):
        yield f"`{rel(files[1])}` 须导入 `{basic}`。"
    for boundary, declaration in declarations(data, where).items():
        if not declares(texts[0], declaration):
            yield (
                f"边界 `{boundary}` 的声明 `{declaration}` 须定义在 `{rel(files[0])}`。"
            )
    for condition, predicate in data.get("conditions", {}).items():
        if not declares(texts[1], predicate):
            yield (
                f"参数域 `{condition}` 的谓词 `{predicate}` 须定义在 `{rel(files[1])}`。"
            )
    for condition, sizes in size_sets(data, where).items():
        if not declares(texts[1], sizes):
            yield (
                f"参数域 `{condition}` 的尺寸集合 `{sizes}` 须定义在 `{rel(files[1])}`。"
            )


def definitions(lines, *, chinese=False):
    """What an expected result may refer to in a model spec.

    Return the boundary IDs of the 设定 table and the exact condition of each
    subdomain.  These are the only definitions of a boundary and a subdomain.
    """
    boundaries, subdomains = [], {}
    for _, name, body in sections(lines):
        if name == "Hamiltonian":
            for _, row, value in settings(body) or []:
                if row == "Boundary":
                    boundaries = CODE.findall(value)
        if name == ("参数与子域" if chinese else "Parameters and subdomains"):
            for i, line in enumerate(body):
                if table_cells(line)[:1] != ["子域 ID" if chinese else SUBDOMAIN[0]]:
                    continue
                for _, cells in table_rows(body, i + 1):
                    if RULE.fullmatch(cells[0]) or len(cells) < 2:
                        continue
                    for key in CODE.findall(cells[0]):
                        subdomains.setdefault(key, cells[1].replace("\\|", "|"))
                break
    return boundaries, subdomains


def standard_form_rows(lines, *, chinese=False):
    """The rows of the standard-form table of a model spec, each as its list of cells."""
    title = SECTION_ZH[STANDARD_FORMS] if chinese else STANDARD_FORMS
    for _, name, body in sections(lines):
        if name != title:
            continue
        for i, line in enumerate(body):
            if table_cells(line)[:1] != ["子域 ID" if chinese else STANDARD_FORM[0]]:
                continue
            for _, cells in table_rows(body, i + 1):
                if not RULE.fullmatch(cells[0]) and len(cells) == len(STANDARD_FORM):
                    yield cells
            return
        return


def standard_forms(lines, *, chinese=False):
    """How a model spec shows its subdomains to a reader.

    Return {subdomain ID: (name, standard form, parameter values)}, in the order of
    the table.  A row that writes `NO_FORM` in place of a form gives the name alone,
    with the form and the values empty.  A spec without the section gives no rows.
    The exact condition of the subdomain table defines the subdomain.
    """
    found = {}
    for cells in standard_form_rows(lines, chinese=chinese):
        label, form, values = (cell.replace("\\|", "|") for cell in cells[1:])
        if form == NO_FORM[chinese]:
            form = values = ""
        for key in CODE.findall(cells[0]):
            found.setdefault(key, (label, form, values))
    return found


def standard_form_families(lines, *, chinese=False):
    """The family that the standard-form table puts each nested subdomain in.

    A row whose first cell starts with `NESTED` belongs to the family of the
    nearest row above it that does not.  Return {subdomain ID: family ID} for
    the nested rows.
    """
    found, family = {}, None
    for cells in standard_form_rows(lines, chinese=chinese):
        keys = CODE.findall(cells[0])
        if not cells[0].startswith(NESTED):
            family = keys[0] if keys else None
        elif family:
            for key in keys:
                found.setdefault(key, family)
    return found


def quotes(kind, lines, chinese):
    """The parts of one specification that its directory overview shows."""
    text = "\n".join(lines)
    summary = SUMMARY[chinese].search(text)
    note = DRAFT_NOTE[chinese].search(text)
    formula = None
    rows = []
    setting_section = "Hamiltonian" if kind == "models" else ("适用范围" if chinese else "Scope")
    for _, name, body in sections(lines):
        if name == setting_section:
            rows = [(key, value) for _, key, value in settings(body, chinese=chinese) or []]
        if name == FORMULA_SECTION[kind][chinese]:
            found = DISPLAY.search("\n".join(body))
            formula = found[1].strip("\n") if found else None
    return {
        "summary": summary[1].strip() if summary else "",
        "note": note[0].strip() if note else "",
        "formula": formula,
        "settings": rows,
    }


def catalog(kind, problems, language="zh"):
    """Merge Markdown specs and TOML mappings of one catalog directory by ID."""
    t = wording(language)
    entries = {}
    folder = ROOT / "catalog" / kind
    for path in specs(folder):
        lines = list(visible_lines(path.read_text()))
        text = "\n".join(lines)
        if kind == "criteria":
            labels = LABEL.findall(text)
            if len(labels) != 1 or labels[0] not in LABEL_ZH:
                raise ValueError(
                    f"{rel(path)} 须有且仅有一行「Stable ID: `…`. Label: ….」，标签取值为{'、'.join(LABEL_ZH)}之一。"
                )
        found = SPEC_ID.search(text)
        if not found:
            problems.append(
                t(
                    f"`{rel(path)}` lacks a stable ID.",
                    f"`{rel(path)}` 缺少「Stable ID: `...`」一行。",
                )
            )
            continue
        key = found.group(1)
        if key in entries:
            problems.append(
                t(
                    f"Duplicate ID `{key}` in `{rel(path)}`.",
                    f"`{rel(path)}` 与另一份文档重复使用 ID `{key}`。",
                )
            )
            continue
        display_path = path
        if language == "zh" and path.with_suffix(".zh.md").is_file():
            display_path = path.with_suffix(".zh.md")
        display_lines = (
            lines
            if display_path == path
            else list(visible_lines(display_path.read_text()))
        )
        title = TITLE.search("\n".join(display_lines))
        entries[key] = {
            "id": key,
            "title": title.group(1) if title else key,
            "spec": rel(display_path),
            "missing": [
                t(section, SECTION_ZH.get(section, section))
                for section in REQUIRED[kind]
                if not re.search(rf"^## {re.escape(section)}", text, re.MULTILINE)
            ],
            "draft": bool(DRAFT.search(text)),
        } | quotes(kind, display_lines, display_path != path)
        if kind == "criteria":
            entries[key]["label"] = t(labels[0], LABEL_ZH[labels[0]])
            entries[key]["boundaries"] = scope_boundaries(lines)
        else:
            boundaries, domains = definitions(lines)
            forms = standard_forms(lines)
            families = standard_form_families(lines)
            if display_path != path:
                translated = definitions(display_lines, chinese=True)[1]
                if translated.keys() != domains.keys():
                    raise ValueError(
                        f"{display_path}: subdomain IDs differ from {path}"
                    )
                domains = translated
                translated = standard_forms(display_lines, chinese=True)
                if translated.keys() != forms.keys():
                    raise ValueError(
                        f"{display_path}: standard-form IDs differ from {path}"
                    )
                forms = translated
                if standard_form_families(display_lines, chinese=True) != families:
                    raise ValueError(
                        f"{display_path}: the standard forms nest other subdomains than {path}"
                    )
            entries[key]["boundaries"], entries[key]["subdomains"] = boundaries, domains
            entries[key]["standard_forms"] = forms
            entries[key]["families"] = families
    for path in mappings(folder):
        data = read(path)
        key = data["id"]
        entry = entries.setdefault(
            key, {"id": key, "title": key, "spec": None, "missing": [], "draft": False}
        )
        if entry["spec"] is None:
            if kind == "criteria":
                raise ValueError(f"{rel(path)} 缺少同 ID 且已填写标签的判据文档。")
            problems.append(
                t(
                    f"`{rel(path)}` has no matching specification.",
                    f"`{rel(path)}` 没有同 ID 的 Markdown 文档。",
                )
            )
        source = ROOT / lean_path(data["module"])
        if not source.exists():
            problems.append(
                t(
                    f"Missing module `{data['module']}` in `{rel(path)}`.",
                    f"`{rel(path)}` 指向不存在的模块 `{data['module']}`。",
                )
            )
        if kind == "models":
            departures = list(model_layout(key, data, f"`{rel(path)}`"))
            if departures:
                raise ValueError("\n".join(departures))
            # The boundary declarations that the pages link live beside the predicates.
            source = source.with_name("Basic.lean")
        entry |= {
            "mapping": rel(path),
            "module": data["module"],
            "lean": rel(source),
            # The Lean declaration of each boundary formalized so far.
            "declarations": declarations(data, f"`{rel(path)}`"),
            "conditions": sorted(data.get("conditions", {})),
        }
    for entry in entries.values():
        stated = entry["stated"] = bool(
            entry["spec"] and not entry["draft"] and not entry["missing"]
        )
        if "declarations" in entry:
            entry["stage"] = "formalized"
            if entry["spec"] and not stated:
                problems.append(
                    t(
                        f"`{entry['spec']}` has a Lean declaration and an incomplete specification.",
                        f"`{entry['spec']}` 已形式化，但自然语言表述仍未写完整。",
                    )
                )
        else:
            entry["stage"] = "proposed" if stated else "named"
        entry["waiting"] = 0
    return entries


def receipt(target, proof, *, statement=None, expectation=None, boundary=None):
    path = ROOT / "catalog" / "results" / f"{target}.json"
    if not path.exists():
        return None
    data = json.loads(path.read_text())
    if data.get("target") != target or data.get("status") != "verified":
        return None
    # A receipt counts for the proof it names.  One that names no proof, or that
    # belongs to a proposition without a proof, shows nothing as verified.
    if proof is None or data.get("proof") != proof:
        return None
    # Receipts from before failure targets existed describe a holds claim.
    # The proposition of a relation carries no expectation.
    if statement is not None and (
        data.get("statement") != statement
        or (
            expectation is not None
            and data.get("expectation", "holds") != expectation
        )
        or data.get("boundary", boundary) != boundary
    ):
        return None
    return rel(path)


def stage_of(row):
    """Where a stated proposition stands, from its proof and its receipt."""
    return "verified" if row["receipt"] else "proved" if row["proof"] else "stated"


def relation_state(t, proof_of):
    """Every registered relation with its proposition, what it waits for and its progress."""
    missing = {
        "model": lambda owner, name: t(
            f"formalize model `{owner}`", f"模型 `{owner}` 待形式化"
        ),
        "criterion": lambda owner, name: t(
            f"formalize criterion `{owner}`", f"判据 `{owner}` 待形式化"
        ),
        "condition": lambda owner, name: t(
            f"formalize subdomain `{owner}.{name}`", f"参数域 `{owner}.{name}` 待形式化"
        ),
        "map": lambda owner, name: t(
            "give the Lean declaration of the parameter map as `map_lean`",
            "参数映射待形式化，在登记中用 `map_lean` 给出 Lean 声明",
        ),
        "hypotheses": lambda owner, name: t(
            f"register the hypothesis predicate for `{name}` in `[relation.hypotheses]`",
            f"边界 `{name}` 的前提谓词待形式化，登记到 `[relation.hypotheses]`",
        ),
        "module": lambda owner, name: t(
            "name the Lean module of the hypothesis predicates as `module`",
            "用 `module` 指明前提谓词所在的 Lean 模块",
        ),
        # A cover waits for its criteria and for the model of its domain, so the
        # boundary of the model is named apart from the boundary of a criterion.
        "model_boundary": lambda owner, name: t(
            f"formalize boundary `{name}` of model `{owner}`",
            f"模型 `{owner}` 的边界 `{name}` 待形式化",
        ),
    }
    rows = []
    for row in generate.relations(ROOT)[2]:
        owner = t("model", "模型") if row["kind"] == "specialization" else t("criterion", "判据")
        missing["boundary"] = lambda name, boundary, owner=owner: t(
            f"formalize boundary `{boundary}` of {owner} `{name}`",
            f"{owner} `{name}` 的边界 `{boundary}` 待形式化",
        )
        row = dict(row)
        row["blockers"] = [missing[what](a, b) for what, a, b in row.pop("missing")]
        statement = row.get("statement")
        row["statement_file"] = lean_path(row["module"]) if statement else None
        row |= (
            proof_of(row["target"], statement=statement, boundary=row["boundary"])
            if statement
            else {"proof": None, "proof_file": None, "receipt": None}
        )
        row["stage"] = "waiting" if not statement else stage_of(row)
        rows.append(row)
    return rows


def derived_state(t, tasks, models, criteria, proof_of):
    """What the registered relations carry from the final expected results, one row per conclusion."""
    names = {task.key: task.target for task in tasks if task.valid}
    index = generate.render(ROOT)[1]

    def name(key):
        model, criterion, condition, boundary = key
        return names.get(key) or default_target(model, criterion, boundary, condition)

    rows = {}
    for item in generate.derivations(ROOT):
        model, criterion, condition, boundary = item["key"]
        row = rows.setdefault(
            (item["key"], item["expectation"]),
            {
                "model": model,
                "criterion": criterion,
                "condition": condition,
                "boundary": boundary,
                "domain": (models.get(model) or {}).get("subdomains", {}).get(condition, ""),
                "expectation": item["expectation"],
                "registered": item["registered"],
                "target": name(item["key"]),
                "routes": [],
            },
        )
        row["routes"].append(
            {"source": name(item["source"]), "via": item["via"], "needs": item["needs"]}
        )
    for row in rows.values():
        # A route that needs nothing settles the conclusion; the others only suggest it.
        free = [route for route in row["routes"] if not route["needs"]]
        row["needs"] = [] if free else row["routes"][0]["needs"]
        agrees = row["registered"] == row["expectation"]
        if row["registered"] is not None:
            row["verdict"] = (
                "consistent" if agrees else "conflict" if free else "premises"
            )
            continue
        if not free:
            row["verdict"] = "conditional"
            continue
        row["verdict"] = "corollary"
        stated = index.get(row["target"])
        m, c = models.get(row["model"]), criteria.get(row["criterion"])
        blockers = []
        for label, entry, key in (
            (t("model", "模型"), m, row["model"]),
            (t("criterion", "判据"), c, row["criterion"]),
        ):
            if entry is None or entry["stage"] != "formalized":
                blockers.append(t(f"formalize {label} `{key}`", f"{label} `{key}` 待形式化"))
            elif row["boundary"] not in entry["declarations"]:
                blockers.append(
                    t(
                        f"formalize boundary `{row['boundary']}` of {label} `{key}`",
                        f"{label} `{key}` 的边界 `{row['boundary']}` 待形式化",
                    )
                )
        if m and m["stage"] == "formalized" and row["condition"] not in m["conditions"]:
            blockers.append(
                t(
                    f"formalize subdomain `{row['condition']}`",
                    f"参数域 `{row['condition']}` 待形式化",
                )
            )
        row["blockers"] = blockers
        row["statement"] = row["statement_file"] = None
        row |= {"proof": None, "proof_file": None, "receipt": None}
        if stated:
            row["statement"] = stated["statement"]
            row["statement_file"] = lean_path(stated["module"])
            row |= proof_of(
                row["target"],
                composed=stated.get("proof"),
                statement=stated["statement"],
                expectation=row["expectation"],
                boundary=row["boundary"],
            )
        row["stage"] = "waiting" if not stated else stage_of(row)
    return list(rows.values())


def shared_boundaries():
    """The boundary IDs of the shared catalogue.  Any other boundary belongs to one model."""
    path = ROOT / "catalog" / "boundaries.md"
    if not path.is_file():
        return set()
    lines = list(visible_lines(path.read_text()))
    return {
        found[1]
        for _, name, _ in sections(lines)
        if (found := re.match(r"`([A-Za-z][A-Za-z0-9_]*)`", name))
    }


def specialization_problems(entry, models, shared):
    """Yield what a specialization refers to that the catalogue does not define."""
    boundary = entry["boundary"]
    general_model, general_condition = entry.general
    ends = ((entry["model"], entry["condition"]), (general_model, general_condition))
    listed = True
    for model, condition in dict.fromkeys(ends):
        m = models.get(model)
        if m is None or not m["spec"]:
            listed = False
            yield f"模型 `{model}` 不在模型目录中。" + hint(model, models)
            continue
        if condition not in m["subdomains"]:
            yield (
                f"子域 `{model}.{condition}` 未出现在模型文档的子域表中。"
                + hint(condition, m["subdomains"])
            )
    for model in dict.fromkeys(model for model, _ in ends):
        m = models.get(model)
        if m and m["spec"] and boundary not in m["boundaries"]:
            listed = False
            yield (
                f"边界 `{boundary}` 不在模型 `{model}` 设定表的「边界」一行中。"
                + hint(boundary, m["boundaries"])
            )
    if listed and entry["model"] != general_model and boundary not in shared:
        yield (
            f"跨模型的特化须使用公用边界目录中的边界 ID，`{boundary}` 是模型内定义的特殊边界。"
        )
    lean = entry.get("map_lean")
    if lean and not (ROOT / lean_path(lean["module"])).exists():
        yield f"`map_lean` 指向不存在的模块 `{lean['module']}`。"


def collect(language="zh"):
    t = wording(language)
    problems = []
    models = catalog("models", problems, language)
    criteria = catalog("criteria", problems, language)
    targets = proof_targets(ROOT)

    def proof_of(key, composed=None, **claim_metadata):
        target = targets.get(key, {})
        # A proof registered by hand takes precedence over the composed proof of a corollary.
        proof = target.get("proof") or composed
        return {
            "proof": proof.lstrip("@") if proof else None,
            "proof_file": lean_path(target["proof_module"]) if "proof" in target else None,
            "receipt": receipt(key, proof, **claim_metadata),
        }

    claims, proposed, pending_domains = [], {}, {}
    # The shape of each entry is checked where the registry is read.  Entries that
    # pass are compared with the catalogue below, and everything is reported at once.
    registered, errors = load(ROOT / "tasks" / "registry")
    library = references.load_from(ROOT)
    # How many expected results wait for a boundary of a formalized model or criterion.
    demand = Counter()
    for task in registered:
        if not task.valid:
            continue
        model, criterion, condition, boundary = task.key
        path = task.path
        if criterion not in criteria:
            errors.append(
                task.problem(
                    "criterion 必须引用判据目录中已登记的 ID。" + hint(criterion, criteria)
                )
            )
            continue
        expectation = task["expectation"]
        draft = task.get("draft", False)
        key = task.target

        # What keeps the entry a draft.  A final entry has none of these.  Status
        # pages show them in their own language; an error is always in Chinese.
        # An error also names the registered spelling that a misspelt ID most likely meant.
        gaps, lacking = [], []

        def gap(en, zh, near="", gaps=gaps, lacking=lacking):
            gaps.append(t(en, zh))
            lacking.append(zh + (f"（{near}）" if near else ""))

        kind = task.get("scientific_status")
        if kind not in EVIDENCE:
            gap(
                f"Set `scientific_status` to one of {', '.join(EVIDENCE)}",
                f"`scientific_status` 须为 {'、'.join(EVIDENCE)} 之一",
            )
        # A citation is recommended and never required, so its absence is no gap.
        # One that is written names an entry of the literature library.
        cited = library.get(task.get("reference"))
        if task.get("reference") and cited is None:
            errors.append(
                task.problem(
                    f"`reference` 须为文献库的键名，`{task['reference']}` 不在文献库里。"
                    + hint(task["reference"], library)
                )
            )
        if not (task.get("summary") or task.get("summary_zh")):
            gap("missing `summary`", "缺少 `summary`")
        # A draft may wait for its other language; a final entry carries both.
        for _, name, pair in registry_fields(task):
            if not pair["en"].strip():
                gap(f"missing English `{name}`", f"缺少英文的 `{name}`")
            elif not pair["zh"].strip():
                gap(f"missing Chinese `{name}_zh`", f"缺少中文的 `{name}_zh`")
        # What a final entry still waits for before its Lean proposition is generated.
        blockers = []
        for label, entries, name in (
            (t("model", "模型"), models, model),
            (t("criterion", "判据"), criteria, criterion),
        ):
            entry = entries.get(name)
            if entry is None:
                zh = "模型" if entries is models else "判据"
                gap(
                    f"register {label} `{name}`",
                    f"{zh} `{name}` 待登记",
                    hint(name, entries),
                )
                continue
            if entry["stage"] != "formalized":
                entry["waiting"] += 1
                need = (
                    "complete the specification of"
                    if entry["stage"] == "named"
                    else "formalize"
                )
                blockers.append(
                    t(
                        f"{need} {label} `{name}`",
                        f"{label} `{name}` {NEEDS[entry['stage']]}",
                    )
                )
            if not entry["stated"]:
                zh = "模型" if entries is models else "判据"
                gap(
                    f"complete the specification of {label} `{name}`",
                    f"{zh} `{name}` {NEEDS['named']}",
                )
        m = models.get(model)
        # The model spec holds the only definition of a boundary and a subdomain.
        # An entry writes `domain` itself only to propose a subdomain not defined there.
        domain = (m or {}).get("subdomains", {}).get(condition)
        suggested = domain is None
        if suggested:
            domain = field_text(task, "domain", language) or ""
            near = hint(condition, (m or {}).get("subdomains", {}))
            gap(
                f"add subdomain `{condition}` to the model specification",
                f"子域 `{condition}` 待写进模型文档的子域表",
                near,
            )
            # A missing definition is reported on its own and not repeated among the
            # reasons that keep the entry from being final.  A final entry whose
            # model is not registered has nowhere to define it yet.
            if not domain and (m or draft):
                lacking.pop()
                errors.append(
                    task.problem(
                        f"子域 `{condition}` 尚无定义。"
                        + (
                            near
                            or "请把它写进模型文档的子域表，或在草稿中用 `domain` 写出提议的定义。"
                        )
                    )
                )
            elif domain and proposed.setdefault((model, condition), domain) != domain:
                errors.append(task.problem("`domain` 与同名子域的其他草稿不一致。"))
        elif "domain" in task or "domain_zh" in task:
            errors.append(
                task.problem(f"子域 `{condition}` 已由模型文档定义，请删去 `domain`。")
            )
        if m and m["spec"] and boundary not in m["boundaries"]:
            gap(
                f"add boundary `{boundary}` to the model settings",
                f"边界 `{boundary}` 待列入模型设定表的「边界」一行",
                hint(boundary, m["boundaries"]),
            )
        if lacking and not draft:
            errors.append(
                task.problem(
                    f"还不能定稿：{'；'.join(lacking)}。"
                    "请补全，或加上 `draft = true` 作为草稿登记。"
                )
            )

        if m and m["stage"] == "formalized" and condition not in m["conditions"]:
            blockers.append(
                t(
                    f"formalize subdomain `{condition}`",
                    f"参数域 `{condition}` 待形式化",
                )
            )
            pending = pending_domains.setdefault(
                (model, condition),
                {
                    "model": model,
                    "condition": condition,
                    "domain": domain,
                    "mapping": m["mapping"],
                    "waiting": 0,
                },
            )
            pending["waiting"] += 1
        # A Lean declaration covers one boundary.  The model and the criterion
        # each need one for the registered boundary before they are paired.
        for label, group, entry in (
            (t("model", "模型"), "models", m),
            (t("criterion", "判据"), "criteria", criteria[criterion]),
        ):
            if (
                entry
                and entry["stage"] == "formalized"
                and boundary not in entry["declarations"]
            ):
                blockers.append(
                    t(
                        f"formalize boundary `{boundary}` of {label} `{entry['id']}`",
                        f"{label} `{entry['id']}` 的边界 `{boundary}` 待形式化",
                    )
                )
                demand[group, entry["id"], boundary] += 1

        statement = statement_name(model, criterion, boundary, condition)
        claim = {
            "target": key,
            "draft": bool(draft),
            "gaps": gaps,
            "expectation": expectation,
            "model": model,
            "criterion": criterion,
            "condition": condition,
            "boundary": boundary,
            "domain": domain,
            "domain_suggested": suggested,
            "summary": field_text(task, "summary", language) or "",
            "scientific_status": kind,
            "reference": task.get("reference"),
            "reference_label": cited and references.label(cited, language == "zh"),
            "reference_url": cited and (task.get("url") or references.home(cited)),
            "locator": field_text(task, "locator", language),
            "registry": rel(path),
            "blockers": blockers,
            "statement": None,
            "statement_file": None,
        } | proof_of(
            key, statement=statement, expectation=expectation, boundary=boundary
        )
        if not draft and not blockers:
            claim["statement"] = statement
            claim["statement_file"] = (
                f"Lean4QIntegrability/Tasks/{model}/{criterion}.lean"
            )
        claim["stage"] = (
            "draft"
            if draft
            else "waiting"
            if blockers
            else "verified"
            if claim["receipt"]
            else "proved"
            if claim["proof"]
            else "stated"
        )
        claims.append(claim)
    # A specialization refers to subdomains and a boundary that the model specs define.
    specializations = []
    shared = shared_boundaries()
    for entry in load_specializations(ROOT / "tasks" / "registry"):
        if not entry.valid:
            continue
        found = list(specialization_problems(entry, models, shared))
        errors += [entry.problem(message) for message in found]
        general_model, general_condition = entry.general
        specializations.append(
            {
                "model": entry["model"],
                "condition": entry["condition"],
                "boundary": entry["boundary"],
                "general_model": general_model,
                "general_condition": general_condition,
                "map": entry.get("map"),
                "map_lean": entry.get("map_lean"),
                "registry": rel(entry.path),
            }
        )
    if errors:
        errors.sort(key=lambda problem: (problem.path, problem.line))
        raise RegistryError(errors, ROOT)
    # Every boundary that a formalized model or criterion lists, or that an expected
    # result asks of it, and that has no Lean declaration yet.
    pending_boundaries = []
    for group, entries in (("models", models), ("criteria", criteria)):
        for entry in entries.values():
            if entry["stage"] != "formalized":
                continue
            asked = [b for g, i, b in demand if (g, i) == (group, entry["id"])]
            for boundary in dict.fromkeys([*entry.get("boundaries", []), *asked]):
                if boundary not in entry["declarations"]:
                    pending_boundaries.append(
                        {
                            "kind": group,
                            "id": entry["id"],
                            "boundary": boundary,
                            "mapping": entry["mapping"],
                            "waiting": demand[group, entry["id"], boundary],
                        }
                    )
    relations = relation_state(t, proof_of)
    derived = derived_state(t, registered, models, criteria, proof_of)
    generated_targets = {
        row["target"] for row in (*claims, *relations, *derived) if row["target"]
    }
    lemmas = [
        {"target": key, "statement": target.get("statement")} | proof_of(key)
        for key, target in targets.items()
        if key not in generated_targets
    ]
    return {
        "models": list(models.values()),
        "criteria": list(criteria.values()),
        "claims": claims,
        "specializations": specializations,
        "relations": relations,
        "derived": derived,
        "pending_domains": list(pending_domains.values()),
        "pending_boundaries": pending_boundaries,
        "lemmas": lemmas,
        "problems": problems,
    }


def link(text, path):
    return f"[{text}]({path})" if path else text


def without_sections(page, marker):
    """Drop each third-level section of a page that holds `marker`.

    Such a section runs from its heading to the next heading of its level or above.
    """
    kept, section = [], None

    def close():
        if section is not None and not any(marker in line for line in section):
            kept.extend(section)

    for line in page.splitlines(keepends=True):
        if line.startswith(("# ", "## ", "### ")):
            close()
            section = [line] if line.startswith("### ") else None
        if section is None:
            kept.append(line)
        elif not line.startswith("### "):
            section.append(line)
    close()
    return "".join(kept)


def coverage(entry, t, prefix=""):
    """Each formalized boundary with its Lean declaration, then the listed ones still open."""
    done = [
        f"`{boundary}` " + link(f"`{declaration}`", prefix + entry["lean"])
        for boundary, declaration in entry["declarations"].items()
    ]
    todo = [
        f"`{boundary}` " + t("awaiting formalization", NEEDS["proposed"])
        for boundary in entry.get("boundaries", [])
        if boundary not in entry["declarations"]
    ]
    return t("; ", "；").join(done + todo)


def render(state, language="zh"):
    t = wording(language)
    models, criteria, claims = state["models"], state["criteria"], state["claims"]
    titles = {entry["id"]: entry for entry in (*models, *criteria)}
    empty = t("None.", "暂无。")
    sep = t("; ", "；")
    colon = t(": ", "：")

    def table(headers, rows):
        lines = ["| " + " | ".join(headers) + " |", "|" + " --- |" * len(headers)]
        for row in rows:
            cells = [str(value).replace("|", "\\|").replace("\n", " ") for value in row]
            lines.append("| " + " | ".join(cells) + " |")
        return "\n".join(lines) if len(lines) > 2 else empty

    def bullets(items):
        return "\n".join(f"- {item}" for item in items) or empty

    def parentheses(text):
        return t(f" ({text})", f"（{text}）")

    def waiting(count):
        if not count:
            return ""
        noun = "expected result" if count == 1 else "expected results"
        return t(f", blocking {count} {noun}", f"，{count} 条预期结果在等它")

    def gaps(c):
        return sep.join(c["gaps"]) or t(
            "ready to remove `draft = true`", "检查项已齐，删去 `draft = true` 即可定稿"
        )

    verified = t("Verified", "已验收")
    awaiting_proof = t("Awaiting proof", "待证明")
    awaiting_receipt = t("Awaiting verification", "待验收")

    def progress(c):
        if c["stage"] == "draft":
            return (t("To complete: ", "待补：") if c["gaps"] else "") + gaps(c)
        # A relation whose criterion has no Lean declaration yet has no target either.
        if c["stage"] == "waiting" and not c["target"]:
            return t("Waiting: ", "等待：") + sep.join(c["blockers"])
        if c["stage"] == "waiting":
            return t("Waiting: ", "等待：") + sep.join(c["blockers"])
        label, path = {
            "verified": (verified, c["receipt"]),
            "proved": (awaiting_receipt, c["proof_file"]),
            "stated": (awaiting_proof, c["statement_file"]),
        }[c["stage"]]
        return f"{link(label, path)} `{c['target']}`"

    def evidence(c):
        kind = c["scientific_status"]
        label = t(
            EVIDENCE_EN.get(kind, "Unknown evidence"),
            EVIDENCE.get(kind, ("依据类型未知",))[0],
        )
        if c["reference_label"]:
            cited = c["reference_label"] + (t(", ", "，") + c["locator"] if c["locator"] else "")
            label += colon + link(cited, c["reference_url"])
        return label

    def named(key):
        entry = titles.get(key)
        if not entry:
            return f"`{key}`"
        label = parentheses(entry["label"]) if "label" in entry else ""
        return link(entry["title"], entry["spec"]) + label

    blocks = {}
    stages = Counter(c["stage"] for c in claims)
    final = len(claims) - stages["draft"]
    overview = []
    for kind, entries, title in (
        ("models", models, t("Models", "模型")),
        ("criteria", criteria, t("Criteria", "判据")),
    ):
        overview.append(
            [
                title,
                len(entries),
                sum(e["stage"] != "named" for e in entries),
                sum(e["stage"] == "formalized" for e in entries),
                "",
                "",
            ]
        )
        for stage in ("named", "proposed"):
            items = []
            for e in entries:
                if e["stage"] != stage:
                    continue
                item = link(e["title"], e["spec"]) + parentheses(f"`{e['id']}`")
                if e["missing"]:
                    item += t(", missing: ", "，缺少：") + t(", ", "、").join(
                        e["missing"]
                    )
                items.append(item + waiting(e["waiting"]))
            blocks[f"{stage}_{kind}"] = bullets(items)

    overview.append(
        [
            t("Expected results", "预期结果"),
            len(claims),
            final,
            final - stages["waiting"],
            stages["verified"] + stages["proved"],
            stages["verified"],
        ]
    )
    relations, derived = state["relations"], state["derived"]
    special = [r for r in relations if r["kind"] == "specialization"]
    between = [r for r in relations if r["kind"] != "specialization"]
    # A registered relation is fully stated: its two sides are checked on registration.
    for title, rows in (
        (t("Model specializations", "模型之间的特化"), special),
        (t("Criterion relations", "判据之间的关系"), between),
    ):
        count = Counter(r["stage"] for r in rows)
        overview.append(
            [
                title,
                len(rows),
                len(rows),
                len(rows) - count["waiting"],
                count["verified"] + count["proved"],
                count["verified"],
            ]
        )
    blocks["overview"] = table(
        t(
            [
                "Object",
                "Registered",
                "Fully stated",
                "Formalized",
                "Proved",
                "Verified",
            ],
            ["对象", "已登记", "表述完整", "已形式化", "已有证明", "已验收"],
        ),
        overview,
    )
    corollaries = [d for d in derived if d["verdict"] == "corollary"]
    blocks["drafts"] = bullets(
        f"`{c['model']}` × `{c['condition']}` × `{c['criterion']}`"
        + parentheses(f"`{c['boundary']}`")
        + colon
        + gaps(c)
        + t(". See ", "。登记在")
        + link(t("registry", "注册表"), c["registry"])
        for c in claims
        if c["stage"] == "draft"
    )
    blocks["domains"] = bullets(
        f"`{d['model']}`"
        + t(" / ", " 的 ")
        + f"`{d['condition']}`"
        + colon
        + d["domain"]
        + t(", register in ", "，登记到")
        + link(t("model TOML", "模型 TOML"), d["mapping"])
        + waiting(d["waiting"])
        for d in state["pending_domains"]
    )
    kinds = {
        "models": (t("Model", "模型"), t("model TOML", "模型 TOML")),
        "criteria": (t("Criterion", "判据"), t("criterion TOML", "判据 TOML")),
    }
    blocks["boundaries"] = bullets(
        f"{kinds[b['kind']][0]} `{b['id']}`"
        + t(" / ", " 的 ")
        + f"`{b['boundary']}`"
        + t(", register in ", "，登记到")
        + link(kinds[b["kind"]][1], b["mapping"])
        + waiting(b["waiting"])
        for b in state["pending_boundaries"]
    )
    blocks["statements"] = bullets(
        f"`{c['target']}`" + colon + link(c["statement"], c["statement_file"])
        for c in (*claims, *relations, *corollaries)
        if c["stage"] == "stated"
    )
    blocks["proofs"] = bullets(
        f"`{x['target']}`"
        + t(": run ", "：运行 ")
        + f"`python3 verifier/check.py {x['target']} --self-test --receipt catalog/results/{x['target']}.json`"
        for x in (*claims, *relations, *corollaries, *state["lemmas"])
        if x["proof"] and not x["receipt"] and x.get("stage") != "waiting"
    )
    blocks["problems"] = ""
    if state["problems"]:
        blocks["problems"] = (
            t("### Registration issues", "### 需要修正的登记")
            + "\n\n"
            + bullets(state["problems"])
            + "\n\n"
        )

    def catalog_table(kind, entries):
        needs = {
            "named": t("Needs a rigorous specification", NEEDS["named"]),
            "proposed": t("Awaiting formalization", NEEDS["proposed"]),
        }
        return table(
            [kind, "ID", t("Lean declaration by boundary", "各边界的 Lean 声明")],
            (
                [
                    link(e["title"], e["spec"]),
                    f"`{e['id']}`",
                    coverage(e, t)
                    if e["stage"] == "formalized"
                    else needs[e["stage"]],
                ]
                for e in entries
            ),
        )

    blocks["models"] = catalog_table(t("Model", "模型"), models)
    for key, label in LABEL_ZH.items():
        blocks[key] = catalog_table(
            t("Criterion", "判据"), (e for e in criteria if e["label"] == t(key, label))
        )
    blocks["claims"] = table(
        t(
            [
                "Model",
                "Boundary",
                "Subdomain",
                "Criterion (label)",
                "Expectation",
                "Conclusion",
                "Registration",
                "Evidence",
                "Progress",
            ],
            [
                "模型",
                "边界",
                "参数域",
                "判据（标签）",
                "预期",
                "具体结论",
                "登记",
                "依据",
                "进度",
            ],
        ),
        (
            [
                named(c["model"]),
                f"`{c['boundary']}`",
                c["domain"]
                + parentheses(
                    f"`{c['condition']}`"
                    + (t(", proposed", "，提议") if c["domain_suggested"] else "")
                ),
                named(c["criterion"]),
                f"`{c['expectation']}`",
                c["summary"],
                t("Draft", "草稿") if c["draft"] else t("Final", "定稿"),
                evidence(c),
                progress(c),
            ]
            for c in claims
        ),
    )
    def subdomain(model, condition):
        return f"{named(model)} `{condition}`"

    def localized(page):
        """The Chinese version of a knowledge page on the Chinese status page, when there is one."""
        chinese = Path(page).with_suffix(".zh.md")
        return chinese.as_posix() if language == "zh" and (ROOT / chinese).is_file() else page

    blocks["specializations"] = table(
        t(
            ["Special side", "General side", "Boundary", "Parameter map", "Progress"],
            ["特例一端", "一般一端", "边界", "参数映射", "进度"],
        ),
        (
            [
                subdomain(r["model"], r["condition"]),
                subdomain(r["general_model"], r["general_condition"]),
                f"`{r['boundary']}`",
                (r["map"] or t("identity", "恒等"))
                + (
                    parentheses(f"`{r['map_lean']['declaration']}`")
                    if r["map_lean"]
                    else ""
                ),
                progress(r),
            ]
            for r in special
        ),
    )
    def stated(r):
        """A relation in one line: the criteria it joins and, for a cover, its domain."""
        if r["kind"] == "covers":
            listed = t(", ", "、").join(named(criterion) for criterion in r["criteria"])
            return f"{listed} `covers` {subdomain(r['model'], r['condition'])}"
        return f"{named(r['from'])} `{r['kind']}` {named(r['to'])}"

    blocks["criterion_relations"] = table(
        t(
            ["Theorem", "Relation", "Boundary", "Extra hypotheses", "Progress"],
            ["定理", "关系", "边界", "额外前提", "进度"],
        ),
        (
            [
                link(f"`{r['relation']}`", localized(r["document"])),
                stated(r),
                f"`{r['boundary']}`" if r["boundary"] else "",
                t("yes", "有") if r["extra_hypotheses"] else t("none", "无"),
                progress(r),
            ]
            for r in between
        ),
    )
    needs = {
        "hypotheses": t(
            "the extra hypotheses hold on the whole subdomain", "额外前提在子域上处处成立"
        ),
        "scope": t(
            "the criterion applies on the whole subdomain", "判据在子域上处处适用"
        ),
    }

    def route(r):
        text = f"`{r['source']}`" + t(" by ", " 经 ") + f"`{r['via']['target']}`"
        if r["needs"]:
            text += parentheses(
                t("needs: ", "还需要：") + sep.join(needs[n] for n in r["needs"])
            )
        return text

    def verdict(d):
        registered = f"`{d['registered']}`"
        if d["verdict"] == "consistent":
            return t("Agrees with the registered ", "与登记一致：") + f"`{d['target']}`"
        if d["verdict"] == "conflict":
            return t(
                f"**Conflicting expectations**: registered as {registered}",
                f"**预期冲突**：登记为 {registered}",
            )
        if d["verdict"] == "premises":
            return t(
                f"**Premises to check**: registered as {registered}",
                f"**前提待核对**：登记为 {registered}",
            )
        if d["verdict"] == "conditional":
            return t(
                "Not stated: register an expected result to prove it",
                "未生成命题，登记一条预期结果后证明",
            )
        return progress(d)

    blocks["derived"] = table(
        t(
            ["Model", "Boundary", "Subdomain", "Criterion (label)", "Conclusion", "Carried from", "Progress"],
            ["模型", "边界", "参数域", "判据（标签）", "推出的结论", "来自", "进度"],
        ),
        (
            [
                named(d["model"]),
                f"`{d['boundary']}`",
                d["domain"] + parentheses(f"`{d['condition']}`"),
                named(d["criterion"]),
                f"`{d['expectation']}`",
                sep.join(route(r) for r in d["routes"]),
                verdict(d),
            ]
            for d in derived
        ),
    )
    blocks["lemmas"] = table(
        t(["Target", "Proof", "Verification"], ["目标", "证明", "验收"]),
        (
            [
                f"`{x['target']}`",
                link(f"`{x['proof']}`", x["proof_file"])
                if x["proof"]
                else awaiting_proof,
                link(verified, x["receipt"])
                if x["receipt"]
                else awaiting_receipt
                if x["proof"]
                else "",
            ]
            for x in state["lemmas"]
        ),
    )
    nothing = [key for key in OPEN_WORK if blocks[key] == empty]
    blocks |= dict.fromkeys(nothing, VOID)
    blocks["nothing_open"] = (
        t("Nothing is open at the moment.", "目前没有待做的工作。") + "\n\n"
        if len(nothing) == len(OPEN_WORK) and not state["problems"]
        else ""
    )
    template = TEMPLATES / t("status.md", "status.zh.md")
    return without_sections(template.read_text().format_map(blocks), VOID)


def overview(state, kind, language="zh"):
    """The browsing page of catalog/models or catalog/criteria, written next to the specifications."""
    t = wording(language)
    empty = t("None.", "暂无。")
    comma = t(", ", "、")

    def progress(e):
        if e["stage"] == "formalized":
            return t("Lean declaration: ", "Lean 声明：") + coverage(e, t, "../../")
        if e["stage"] == "proposed":
            return t("Awaiting formalization", NEEDS["proposed"])
        text = t("Needs a rigorous specification", NEEDS["named"])
        if e["missing"]:
            text += t(", missing: ", "，缺少：") + comma.join(e["missing"])
        return text

    def block(e, depth):
        # The page lies in the directory of the specifications it links to.
        title = link(e["title"], e["spec"] and Path(e["spec"]).name)
        parts = [f"{'#' * depth} {title}", f"`{e['id']}` · {progress(e)}"]
        parts += [text for text in (e.get("summary"), e.get("note")) if text]
        if e.get("formula"):
            parts.append(f"$$\n{e['formula']}\n$$")
        if rows := e.get("settings"):
            parts.append(
                "\n".join(
                    "| " + " | ".join(cells) + " |"
                    for cells in zip(*((name, "---", value) for name, value in rows))
                )
            )
        if e.get("subdomains"):
            parts.append(
                t("Subdomains: ", "子域：")
                + comma.join(f"`{key}`" for key in e["subdomains"])
            )
        return "\n\n".join(parts)

    def blocks(entries, depth):
        return "\n\n".join(block(e, depth) for e in entries) or empty

    entries = state[kind]
    if kind == "models":
        fields = {"entries": blocks(entries, 2)}
    else:
        fields = {
            key: blocks((e for e in entries if e["label"] == t(key, label)), 3)
            for key, label in LABEL_ZH.items()
        }
    template = TEMPLATES / f"{kind}_index{t('', '.zh')}.md"
    return template.read_text().format_map(fields)


def cited_by(state, library, language="zh"):
    """Markdown for who cites each work: {key: (specifications, expected results)}."""
    t = wording(language)
    found = {key: ([], []) for key in library}
    for kind in ("models", "criteria"):
        for entry in state[kind]:
            if not entry["spec"]:
                continue
            text = "\n".join(visible_lines((ROOT / entry["spec"]).read_text()))
            for key in references.cited(text, library):
                target = f"../{kind}/{Path(entry['spec']).name}"
                found[key][0].append(link(entry["title"], target))
    for claim in state["claims"]:
        if claim["reference"] in found:
            label = " × ".join(
                f"`{claim[name]}`" for name in ("model", "condition", "criterion")
            ) + t(f" (`{claim['boundary']}`)", f"（`{claim['boundary']}`）")
            if claim["locator"]:
                label += t(", ", "，") + claim["locator"]
            found[claim["reference"]][1].append(link(label, claim["reference_url"]))
    return found


def reference_overview(state, language="zh"):
    """The browsing page of the literature library."""
    t = wording(language)
    library = references.load_from(ROOT)
    uses = cited_by(state, library, language)
    blocks = []
    for key, entry in library.items():
        # Two works of one author and year keep the letter that tells their keys apart.
        title = references.label(entry, language == "zh") + references.KEY.fullmatch(key)[3]
        parts = [
            f"## {title}",
            " · ".join(
                [f"`{key}`", references.describe(entry, language == "zh"), *references.links(entry)]
            ),
        ]
        if entry.get("numbering"):
            parts.append(
                t("Formulas and theorems are numbered as in: ", "公式和定理的编号依据：")
                + t(entry.get("numbering"), entry.get("numbering").replace("published", "正式发表版"))
                + t(".", "。")
            )
        specifications, results = uses[key]
        if specifications:
            parts.append(t("Cited by: ", "引用它的表述：") + " · ".join(specifications))
        if results:
            parts.append(
                t("Expected results:", "引用它的预期结果：")
                + "".join(f"\n- {item}" for item in results)
            )
        blocks.append("\n\n".join(parts))
    template = TEMPLATES / f"references_index{t('', '.zh')}.md"
    return template.read_text().format_map(
        {"entries": "\n\n".join(blocks) or t("None.", "暂无。")}
    )


def page_paths():
    """The paths of the generated pages, whether or not they exist yet."""
    result = []
    for suffix in (".md", ".zh.md"):
        result.append(ROOT / f"STATUS{suffix}")
        for kind in OVERVIEWS:
            result.append((ROOT / "catalog" / kind / INDEX).with_suffix(suffix))
    return result


def pages(languages=("en", "zh")):
    """Every generated page and its text."""
    result = {}
    for language in languages:
        state = collect(language)
        suffix = ".md" if language == "en" else ".zh.md"
        result[ROOT / f"STATUS{suffix}"] = render(state, language)
        for kind in ("models", "criteria"):
            path = ROOT / "catalog" / kind / INDEX
            result[path.with_suffix(suffix)] = overview(state, kind, language)
        path = ROOT / "catalog" / "references" / INDEX
        result[path.with_suffix(suffix)] = reference_overview(state, language)
    return result


def changed_since(base, added=False):
    """The generated pages that the commits since `base` change, or the ones they add.

    A page that did not exist at `base` belongs to the change that introduces it:
    guides link to it, so it is committed once, exactly as generated.
    """
    names = subprocess.run(
        ["git", "diff", "--name-only", "--diff-filter=" + ("A" if added else "a")]
        + ["--end-of-options", base, "HEAD", "--"]
        + [rel(path) for path in page_paths()],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    ).stdout.split()
    return sorted(names)


def diff(path, body):
    old = path.read_text().splitlines(keepends=True) if path.exists() else []
    return "".join(
        difflib.unified_diff(
            old, body.splitlines(keepends=True), f"a/{rel(path)}", f"b/{rel(path)}"
        )
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--json", action="store_true", help="print status data as JSON")
    mode.add_argument(
        "--write",
        action="store_true",
        help="rewrite the pages (CI does this on the default branch after each merge)",
    )
    mode.add_argument(
        "--check",
        action="store_true",
        help="build the pages without writing them (the default)",
    )
    parser.add_argument(
        "--diff", action="store_true", help="print how the pages would change"
    )
    parser.add_argument(
        "--base",
        metavar="REV",
        help="also fail if the commits since REV change a generated page",
    )
    parser.add_argument(
        "--lang",
        choices=("en", "zh"),
        help="select one language (JSON defaults to English)",
    )
    args = parser.parse_args()
    try:
        if args.json:
            print(json.dumps(collect(args.lang or "en"), ensure_ascii=False, indent=2))
            return
        outputs = {
            path: body
            for path, body in pages([args.lang] if args.lang else ["en", "zh"]).items()
            if not path.exists() or path.read_text() != body
        }
        if args.write:
            for path, body in outputs.items():
                path.write_text(body)
            return
        if args.diff:
            print("".join(diff(path, body) for path, body in outputs.items()), end="")
        elif outputs:
            print(
                "Pages updated by CI after the merge: "
                + ", ".join(sorted(rel(p) for p in outputs))
            )
        else:
            print("The generated pages are up to date.")
        stale = sorted(
            name
            for name in (changed_since(args.base, added=True) if args.base else [])
            if ROOT / name in outputs
        )
        if stale:
            sys.exit(
                "A generated page that this change introduces is committed as generated; "
                "run `python3 tasks/status.py --write` and commit: " + ", ".join(stale)
            )
        if args.base and (touched := changed_since(args.base)):
            # The base can be ahead of the branch, as in a pull request, so the pages go
            # back to the last commit that the branch shares with it.
            sys.exit(
                "CI regenerates these pages on the default branch; leave them out of "
                "the change: "
                + ", ".join(touched)
                + "\nRestore them on the branch with: git checkout "
                + f"$(git merge-base HEAD {args.base}) -- "
                + " ".join(touched)
            )
    except ValueError as exc:
        sys.exit(str(exc))


if __name__ == "__main__":
    main()
