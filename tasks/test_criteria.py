import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import expected_results
import generate
import references
import status
from catalog_paths import specs


MODEL_MODULE = "Lean4QIntegrability.Models.M.Conditions"
MODEL_FILES = "Lean4QIntegrability/Models/M"


def write_model(root, basic, conditions, imports=True):
    """Write the two Lean files of model M; `None` leaves a file out."""
    folder = root / MODEL_FILES
    folder.mkdir(parents=True, exist_ok=True)
    head = "module\n\npublic import Lean4QIntegrability.Models.M.Basic\n" if imports else ""
    for name, text in (("Basic", basic), ("Conditions", conditions)):
        path = folder / f"{name}.lean"
        path.unlink(missing_ok=True)
        if text is not None:
            lead = head if name == "Conditions" else ""
            path.write_text(lead + "namespace Lean4QIntegrability.M\n" + text)


class ReceiptTests(unittest.TestCase):
    """A receipt shows a proposition as verified only for the proof registered for it."""

    TARGET = "M_C_periodic_full"
    CLAIM = {"statement": "Tasks.M.C.periodic.full", "expectation": "holds", "boundary": "periodic"}

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(patch.object(status, "ROOT", self.root))
        (self.root / "catalog/results").mkdir(parents=True)

    def shown(self, registered, **fields):
        """The receipt as the page shows it; a field given as None is left out of it."""
        data = {"target": self.TARGET, "status": "verified", "proof": "@R.full"}
        data |= self.CLAIM | fields
        path = self.root / "catalog/results" / f"{self.TARGET}.json"
        path.write_text(json.dumps({k: v for k, v in data.items() if v is not None}))
        return status.receipt(self.TARGET, registered, **self.CLAIM)

    def test_the_receipt_of_the_registered_proof_counts(self):
        self.assertEqual(self.shown("@R.full"), f"catalog/results/{self.TARGET}.json")

    def test_a_receipt_without_a_registered_proof_shows_nothing(self):
        # Such a receipt once marked a proposition that nobody had proved as verified.
        self.assertIsNone(self.shown(None, proof=None))
        self.assertIsNone(self.shown(None))
        self.assertIsNone(self.shown("@R.full", proof=None))

    def test_a_receipt_of_another_proof_or_claim_shows_nothing(self):
        self.assertIsNone(self.shown("@R.other"))
        self.assertIsNone(self.shown("@R.full", statement="Tasks.M.C.periodic.other"))
        self.assertIsNone(self.shown("@R.full", expectation="fails"))
        self.assertIsNone(self.shown("@R.full", boundary="openFree"))
        self.assertIsNone(self.shown("@R.full", status="failed"))


class CriterionCatalogTests(unittest.TestCase):
    def setUp(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(patch.object(status, "ROOT", root))
        self.criteria = root / "catalog/criteria"
        self.criteria.mkdir(parents=True)
        (root / "verifier").mkdir()
        (root / "verifier/targets.toml").write_text("")
        self.registry = root / "tasks/registry"
        self.registry.mkdir(parents=True)

    def write_spec(self, name, label, rest=""):
        """A draft whose ID line carries the label text exactly as given."""
        (self.criteria / f"{name}.md").write_text(
            f"# {name}\n\nStable ID: `{name}`{label}\n\nSpecification status: incomplete.\n\n{rest}\n"
        )

    def test_both_labels_are_reported_for_drafts(self):
        for name, label in [("A", "integrable"), ("B", "nonintegrable")]:
            self.write_spec(name, f". Label: {label}. An example.")
        state = status.collect()
        self.assertEqual([e["label"] for e in state["criteria"]], list(status.LABEL_ZH.values()))
        report = status.render(state)
        for label in status.LABEL_ZH.values():
            self.assertIn(f"### 标为{label}\n", report)

    def test_a_list_of_open_work_with_nothing_in_it_is_left_out(self):
        for language, nothing, heading in (
            ("zh", "目前没有待做的工作。", "### 待写成严谨表述的判据\n"),
            ("en", "Nothing is open at the moment.", "### Criteria needing a rigorous specification\n"),
        ):
            with self.subTest(language=language):
                title = "## 下一步可以做什么" if language == "zh" else "## Open work"

                def section():
                    page = status.render(status.collect(language), language)
                    start = page.index(title)
                    return page, page[start : page.index("\n## ", start)].strip()

                (self.criteria / "A.md").unlink(missing_ok=True)
                self.assertEqual(section()[1], f"{title}\n\n{nothing}")
                # One draft opens its own list and no other.
                self.write_spec("A", ". Label: integrable. An example.")
                page, section = section()
                self.assertEqual(section.count("\n### "), 1)
                self.assertIn(heading, section)
                self.assertIn("- [A](catalog/criteria/A.md)", section)
                self.assertNotIn(nothing, page)
                self.assertNotIn(status.VOID, page)

    def test_a_section_is_dropped_up_to_the_next_heading_of_its_level_or_above(self):
        page = "# P\n\n## A\n\n### a\n\nx\n\n### b\n\n\0\n\n#### c\n\ny\n\n### d\n\nz\n\n## B\n\n### e\n\n\0\n"
        self.assertEqual(
            status.without_sections(page, status.VOID),
            "# P\n\n## A\n\n### a\n\nx\n\n### d\n\nz\n\n## B\n\n",
        )

    def test_missing_unknown_and_multiple_labels_are_rejected(self):
        for label, rest in [
            (".", ""),
            (".", "Label: integrable."),
            (".", "Label: integrable."),
            (". Label: auxiliary step.", ""),
            (". Label: sufficient for integrability.", ""),
            (". Label: integrable.", "Stable ID: `Example`. Label: nonintegrable."),
            (".", "<!--\nStable ID: `Example`. Label: nonintegrable.\n-->"),
            (".", "```\nStable ID: `Example`. Label: integrable.\n```"),
            # A row of the same name in a table is not the label.
            (".", "| Setting | Value |\n| --- | --- |\n| Label | integrable |"),
        ]:
            with self.subTest(label=label, rest=rest):
                self.write_spec("Example", label, rest)
                with self.assertRaisesRegex(ValueError, "标签"):
                    status.collect()

    def test_the_label_is_shown_next_to_the_criterion_of_an_expected_result(self):
        self.write_spec("B", ". Label: nonintegrable.")
        (self.registry / "example.toml").write_text(
            '[[task]]\ndraft = true\nmodel = "M"\ncriterion = "B"\ncondition = "all"\n'
            'boundary = "periodic"\nexpectation = "holds"\ndomain = "全部参数"\n'
        )
        self.assertIn("(catalog/criteria/B.md)（不可积） |", status.render(status.collect()))

    def test_a_criterion_is_stated_once_every_required_section_is_written(self):
        body = "# {0}\n\nStable ID: `{0}`. Label: integrable.\n\n## Criterion condition\n\n条件。\n\n{1}"
        rest = "## Sources and rationale\n\n出处。\n"
        (self.criteria / "full.md").write_text(
            body.format("Full", "## Scope\n\n1. 自伴。\n\n" + rest)
        )
        (self.criteria / "partial.md").write_text(body.format("Partial", rest))
        by_id = {e["id"]: e for e in status.collect()["criteria"]}
        self.assertEqual(by_id["Full"]["stage"], "proposed")
        self.assertEqual(by_id["Partial"]["stage"], "named")
        self.assertEqual(by_id["Partial"]["missing"], ["适用范围"])

    def test_a_failing_expectation_is_registered_like_a_holding_one(self):
        self.write_spec("B", ". Label: nonintegrable.")
        entry = (
            '[[task]]\ndraft = true\nmodel = "M"\ncriterion = "B"\ncondition = "all"\n'
            'boundary = "periodic"\ndomain = "全部参数"\nsummary = "有反例 Q"\n'
            'scientific_status = "explicit_witness"\n'
        )
        (self.registry / "example.toml").write_text(entry + 'expectation = "fails"\n')
        state = status.collect()
        [row] = state["claims"]
        self.assertEqual((row["criterion"], row["expectation"]), ("B", "fails"))
        self.assertEqual(row["stage"], "draft")
        self.assertEqual([e["waiting"] for e in state["criteria"]], [1])
        report = status.render(state)
        table = report.split("## 预期结果")[1].split("## 辅助定理")[0]
        self.assertIn("| `fails` | 有反例 Q | 草稿 |", table)
        self.assertIn("| `periodic` | 全部参数（`all`，提议） |", table)
        self.assertEqual(state["problems"], [])
        self.assertIn("| 预期结果 | 1 | 0 |", report)
        (self.registry / "example.toml").write_text(
            entry + 'expectation = "fails"\nverification_target = "t"\n'
        )
        self.assertEqual(status.collect()["claims"][0]["target"], "t")
        (self.registry / "example.toml").write_text(entry + 'expectation = "not_applicable"\n')
        [row] = status.collect()["claims"]
        self.assertEqual(row["expectation"], "not_applicable")
        self.assertIn("| `not_applicable` | 有反例 Q | 草稿 |", status.render(status.collect()))
        (self.registry / "example.toml").write_text(entry + 'expectation = "unknown"\n')
        with self.assertRaisesRegex(ValueError, "expectation"):
            status.collect()

    def test_an_expected_result_names_its_boundary(self):
        self.write_spec("B", ". Label: nonintegrable.")
        (self.registry / "example.toml").write_text(
            '[[task]]\ndraft = true\nmodel = "M"\ncriterion = "B"\ncondition = "all"\n'
            'domain = "全部参数"\n'
        )
        with self.assertRaisesRegex(ValueError, "缺少 `boundary`"):
            status.collect()

    def test_the_directory_guide_is_not_a_criterion(self):
        self.write_spec("A", ". Label: integrable.")
        (self.criteria / "README.md").write_text("# 提交判据\n\n指南没有标签行。\n")
        self.assertEqual([e["id"] for e in status.collect()["criteria"]], ["A"])

    def test_an_expected_result_cannot_use_a_knowledge_entry(self):
        knowledge = self.criteria.parent / "knowledge"
        knowledge.mkdir()
        (knowledge / "witness.md").write_text("# 见证\n\nStable ID: `Witness`。\n")
        (self.registry / "example.toml").write_text(
            '[[task]]\nmodel = "M"\ncriterion = "Witness"\ncondition = "all"\n'
            'boundary = "periodic"\nexpectation = "holds"\n'
        )
        with self.assertRaisesRegex(ValueError, "criterion 必须引用判据目录"):
            status.collect()


MODEL = """# 示例链

Stable ID: `M`.

## Hamiltonian

| Setting | Value |
| --- | --- |
| Boundary | `periodic`、`openFree` |

## Parameters and subdomains

| Subdomain ID | Exact condition | Motivation |
| --- | --- | --- |
| `all` | $J\\in\\mathbb R$ | 全部Parameters |
| `gapped` | $\\lvert J\\rvert>1$，即 $J\\notin[-1,1]$ | 有能隙 |

## Test cases

用例。

## Sources and rationale

出处。
"""
CRITERION = (
    "# {0}\n\nStable ID: `{0}`. Label: integrable.\n\n## Criterion condition\n\n条件。\n\n"
    "## Scope\n\n1. 自伴。\n\n## Sources and rationale\n\n出处。\n"
)
ENTRY = """[[task]]
model = "M"
criterion = "C"
condition = "all"
boundary = "periodic"
expectation = "holds"
summary = "Explicit witness Q"
summary_zh = "显式见证 Q"
scientific_status = "explicit_witness"
"""


SPECIALIZATION = """[[specialization]]
model = "M"
condition = "gapped"
boundary = "periodic"
general = "M.all"

"""


class RegistryShapeTests(unittest.TestCase):
    """The shape of an entry is checked where the registry is read, and reported with its line."""

    def setUp(self):
        self.folder = Path(self.enterContext(tempfile.TemporaryDirectory()))

    def problems(self, source, name="example.toml"):
        (self.folder / name).write_text(source)
        return expected_results.load(self.folder)[1]

    def messages(self, source):
        return [problem.message for problem in self.problems(source)]

    def test_a_well_formed_entry_and_a_file_without_entries_pass(self):
        self.assertEqual(self.problems(ENTRY), [])
        self.assertEqual(self.problems("# No expected result yet.\n", "empty.toml"), [])
        # The record of a bilingual guide in the same folder is not a registry file.
        self.assertEqual(self.problems('["/title"]\nen = "0"\nzh = "1"\n', "README.i18n.toml"), [])
        [entry] = expected_results.load(self.folder)[0]
        self.assertEqual((entry.line, entry.valid, entry.target), (1, True, "M_C_periodic_all"))

    def test_a_misspelt_field_is_refused_instead_of_ignored(self):
        # Left alone, the entry would silently fall back to `holds`.
        source = "# 注释\n\n" + ENTRY + 'expecation = "fails"\n'
        [problem] = self.problems(source)
        self.assertEqual(problem.line, 3)
        self.assertEqual(problem.label, "M × all × C（periodic）")
        self.assertEqual(problem.message, "未知字段 `expecation`。是否想写 `expectation`？")
        self.assertFalse(expected_results.load(self.folder)[0][0].valid)
        self.assertEqual(
            self.messages(ENTRY + "note = 1\n"),
            ["未知字段 `note`。可用的字段见 tasks/registry/README.zh.md。"],
        )

    def test_fields_have_the_expected_values(self):
        self.assertEqual(
            self.messages(ENTRY.replace('"holds"', '"fail"')),
            ["`expectation` 须为 holds、fails、not_applicable 之一。是否想写 `fails`？"],
        )
        [message] = self.messages(ENTRY.replace("explicit_witness", "conjectur"))
        self.assertTrue(message.endswith("之一。是否想写 `conjecture`？"))
        self.assertEqual(
            self.messages(ENTRY.replace('boundary = "periodic"\n', "")), ["缺少 `boundary`。"]
        )
        self.assertIn("`condition` 须为字母开头", self.messages(ENTRY.replace('"all"', '"J>0"'))[0])
        self.assertEqual(self.messages(ENTRY + "locator_zh = 3\n"), ["`locator_zh` 须为字符串。"])
        self.assertEqual(
            self.messages(ENTRY + 'locator_shared = "yes"\n'),
            ["`locator_shared` 须为 true，或整行删去。"],
        )

    def test_every_entry_writes_its_expectation(self):
        # With a default, an entry that forgot `fails` would be read as `holds`.
        self.assertEqual(
            self.messages(ENTRY.replace('expectation = "holds"\n', "")),
            ["缺少 `expectation`。须为 holds、fails、not_applicable 之一。"],
        )
        draft = "[[task]]\ndraft = true\n" + ENTRY.removeprefix("[[task]]\n")
        self.assertEqual(len(self.messages(draft.replace('expectation = "holds"\n', ""))), 1)

    def test_a_field_outside_every_entry_is_refused(self):
        [problem] = self.problems("draft = true\n" + ENTRY)
        self.assertEqual((problem.line, problem.label), (1, ""))
        self.assertIn("顶层只能有 `[[task]]`", problem.message)
        [problem] = self.problems("[[task]\n")
        self.assertIn("无法读取", problem.message)

    def test_a_long_summary_is_reported_and_not_refused(self):
        limits = expected_results.SUMMARY_LIMITS
        self.assertEqual(limits, {"summary": 500, "summary_zh": 300})
        fits = ENTRY.replace("Explicit witness Q", "a" * 500).replace("显式见证 Q", "字" * 300)
        self.assertEqual(self.problems(fits), [])
        self.assertEqual(expected_results.long_summaries(self.folder), [])
        self.assertEqual(self.problems(fits.replace('字"', '字字"')), [])
        [(entry, field, length, limit)] = expected_results.long_summaries(self.folder)
        self.assertEqual((entry.line, field, length, limit), (1, "summary_zh", 301, 300))

    def test_two_entries_cannot_share_a_proposition_or_a_target(self):
        other = ENTRY.replace('"all"', '"gapped"')
        [problem] = self.problems(ENTRY + ENTRY.replace('"holds"', '"fails"'))
        self.assertEqual(problem.line, 10)
        self.assertIn("与 example.toml:1 的登记重复", problem.message)
        named = 'verification_target = "full"\n'
        [problem] = self.problems(ENTRY + named + other + named)
        self.assertIn("验收目标名 `full` 已被 example.toml:1 使用", problem.message)
        self.assertEqual(self.problems(ENTRY + named + other), [])

    def test_a_specialization_sits_beside_the_expected_results(self):
        self.assertEqual(self.problems(ENTRY + SPECIALIZATION), [])
        [entry] = expected_results.load_specializations(self.folder)
        self.assertEqual((entry.line, entry.valid, entry.general), (10, True, ("M", "all")))
        self.assertEqual(entry.label, "M.gapped → M.all（periodic）")
        # The expected results are read as before.
        self.assertEqual(len(expected_results.read_file(self.folder / "example.toml")[0]), 1)

    def test_a_specialization_has_only_its_own_fields(self):
        self.assertEqual(
            self.messages(SPECIALIZATION + 'summary = "x"\n'),
            ["未知字段 `summary`。可用的字段见 tasks/registry/specializations.zh.md。"],
        )
        self.assertEqual(
            self.messages(SPECIALIZATION.replace('boundary = "periodic"\n', "")),
            ["缺少 `boundary`。"],
        )
        [message] = self.messages(SPECIALIZATION.replace('"M.all"', '"all"'))
        self.assertIn("`general` 须写成 `<model>.<condition>`", message)
        self.assertEqual(
            self.messages(SPECIALIZATION.replace('"M.all"', '"M.gapped"')),
            ["特例一端和一般一端是同一个子域。"],
        )

    def test_a_parameter_map_goes_with_two_different_models(self):
        mapped = "map = '$a=b$'\n"
        self.assertEqual(
            self.messages(SPECIALIZATION + mapped),
            ["两端是同一模型时参数映射为恒等映射，请删去 `map`。"],
        )
        across = SPECIALIZATION.replace('"M.all"', '"Other.all"')
        self.assertEqual(self.messages(across), ["两端是不同模型时须用 `map` 写出参数映射。"])
        self.assertEqual(self.messages(across + mapped), [])
        lean = 'map_lean = { module = "A.B", declaration = "f" }\n'
        self.assertEqual(self.messages(across + mapped + lean), [])
        [message] = self.messages(across + mapped + 'map_lean = "f"\n')
        self.assertIn("`map_lean` 须写成", message)

    def test_two_specializations_cannot_share_their_sides_and_boundary(self):
        [problem] = self.problems(SPECIALIZATION + SPECIALIZATION)
        self.assertEqual(problem.line, 7)
        self.assertIn("与 example.toml:1 的登记重复", problem.message)
        other = SPECIALIZATION.replace('"periodic"', '"openFree"')
        self.assertEqual(self.problems(SPECIALIZATION + other), [])


class ExpectedResultTests(unittest.TestCase):
    """A draft lists what it lacks; a final entry may only use finished definitions."""

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for module in (status, generate):
            self.enterContext(patch.object(module, "ROOT", self.root))
        for folder in ("catalog/models", "catalog/criteria", "verifier", "tasks/registry"):
            (self.root / folder).mkdir(parents=True)
        (self.root / "verifier/targets.toml").write_text("")
        (self.root / "catalog/models/m.md").write_text(MODEL)
        (self.root / "catalog/criteria/c.md").write_text(CRITERION.format("C"))
        # A criterion that is only named so far.
        (self.root / "catalog/criteria/d.md").write_text(
            "# D\n\nStable ID: `D`. Label: integrable.\n\nSpecification status: incomplete.\n"
        )

    def register(self, entry):
        (self.root / "tasks/registry/example.toml").write_text(entry)

    def cite(self, key):
        """Enter one work into the literature library."""
        fields = {
            "author": "Doe, Jane",
            "title": "A theorem",
            "year": key[-4:],
            "url": "https://example.org/doe",
        }
        folder = self.root / "catalog/references"
        folder.mkdir()
        (folder / "references.bib").write_text(
            references.render([references.Reference("misc", key, fields, 1)])
        )

    def claim(self, entry):
        self.register(entry)
        [claim] = status.collect()["claims"]
        return claim

    def rejected(self, entry, reason):
        self.register(entry)
        with self.assertRaisesRegex(ValueError, reason):
            status.collect()

    def test_a_final_entry_reads_its_domain_from_the_model(self):
        claim = self.claim(ENTRY)
        self.assertEqual((claim["draft"], claim["gaps"]), (False, []))
        self.assertEqual(claim["domain"], "$J\\in\\mathbb R$")
        # Finished, and waiting only for Lean declarations.
        self.assertEqual(claim["stage"], "waiting")
        report = status.render(status.collect())
        self.assertIn("| `periodic` | $J\\in\\mathbb R$（`all`） |", report)
        self.assertIn("| 显式见证 Q | 定稿 | 显式见证，可直接验算 | 等待：模型 `M` 待形式化", report)
        self.assertIn("| 预期结果 | 1 | 1 | 0 |", report)

    def test_a_conjecture_can_be_final(self):
        entry = ENTRY.replace("explicit_witness", "conjecture")
        self.assertEqual(self.claim(entry)["gaps"], [])

    def test_a_final_entry_cannot_rest_on_a_draft_criterion(self):
        entry = ENTRY.replace('"C"', '"D"')
        self.rejected(entry, "还不能定稿：判据 `D` 待写成严谨表述")
        claim = self.claim("[[task]]\ndraft = true\n" + entry.removeprefix("[[task]]\n"))
        self.assertEqual(claim["stage"], "draft")
        self.assertEqual(claim["gaps"], ["判据 `D` 待写成严谨表述"])
        report = status.render(status.collect())
        self.assertIn("| 草稿 | 显式见证，可直接验算 | 待补：判据 `D` 待写成严谨表述 |", report)
        self.assertIn(
            "- `M` × `all` × `D`（`periodic`）：判据 `D` 待写成严谨表述。", report
        )

    def test_a_final_entry_cites_what_its_kind_of_evidence_requires(self):
        theorem = ENTRY.replace("explicit_witness", "known_theorem")
        # Citing the literature is recommended and never required.
        self.assertEqual(self.claim(theorem)["gaps"], [])
        cited = theorem + 'reference = "Doe2020"\nlocator = "Thm. 1"\n'
        self.rejected(cited, "`reference` 须为文献库的键名，`Doe2020` 不在文献库里")
        self.rejected(theorem + 'reference = "https://example.org"\n', "指向具体页面的网址写进 `url`")
        self.rejected(theorem + 'url = "https://example.org"\n', "写了 `url` 就须用 `reference`")
        self.cite("Doe2020")
        claim = self.claim(cited + 'url = "https://example.org/doe#thm1"\n')
        self.assertEqual(claim["gaps"], [])
        self.assertEqual(
            (claim["reference_label"], claim["reference_url"]),
            ("Doe 2020", "https://example.org/doe#thm1"),
        )
        self.assertEqual(self.claim(cited)["reference_url"], "https://example.org/doe")
        self.assertIn(
            "文献定理：[Doe 2020，Thm. 1](https://example.org/doe)",
            status.render(status.collect()),
        )
        self.rejected(ENTRY.replace("explicit_witness", "folklore"), "scientific_status")
        self.rejected(
            ENTRY.replace('summary = "Explicit witness Q"\nsummary_zh = "显式见证 Q"\n', ""),
            "缺少 `summary`",
        )

    def test_boundary_and_subdomain_are_defined_by_the_model(self):
        self.rejected(ENTRY.replace('"periodic"', '"twisted"'), "边界 `twisted` 待列入模型设定表")
        # The model already defines the subdomain, so a second wording is refused.
        self.rejected(ENTRY + "domain = '$J$ 任意'\n", "已由模型文档定义，请删去 `domain`")
        unlisted = ENTRY.replace('"all"', '"critical"')
        self.rejected(unlisted, "子域 `critical` 尚无定义")
        self.rejected(unlisted + "domain = '$J=1$'\n", "还不能定稿：子域 `critical` 待写进模型文档的子域表")
        draft = "[[task]]\ndraft = true\n" + unlisted.removeprefix("[[task]]\n")
        self.rejected(draft, "子域 `critical` 尚无定义")
        claim = self.claim(draft + "domain = '$J=1$'\n")
        self.assertEqual((claim["domain"], claim["domain_suggested"]), ("$J=1$", True))
        self.assertIn("$J=1$（`critical`，提议）", status.render(status.collect()))
        self.rejected(
            draft + "domain = '$J=1$'\n" + draft.replace('"C"', '"D"') + "domain = '$J=-1$'\n",
            "与同名子域的其他草稿不一致",
        )

    def test_a_misspelt_id_names_the_registered_spelling(self):
        self.rejected(ENTRY.replace('"all"', '"gaped"'), "子域 `gaped` 尚无定义。是否想写 `gapped`？")
        self.rejected(
            ENTRY.replace('"periodic"', '"periodc"'),
            "边界 `periodc` 待列入模型设定表的「边界」一行（是否想写 `periodic`？）",
        )
        self.rejected(ENTRY.replace('"C"', '"CC"'), "criterion 必须引用判据目录中已登记的 ID。是否想写 `C`？")
        # A final entry whose model is unknown is told so once, not also about its subdomain.
        self.register(ENTRY.replace('"M"', '"MM"'))
        with self.assertRaises(expected_results.RegistryError) as failure:
            status.collect()
        [problem] = failure.exception.problems
        self.assertIn("模型 `MM` 待登记（是否想写 `M`？）；子域 `all` 待写进", problem.message)

    def test_a_specialization_refers_to_what_the_models_define(self):
        self.register(ENTRY + SPECIALIZATION)
        state = status.collect()
        self.assertEqual(len(state["claims"]), 1)
        [found] = state["specializations"]
        self.assertEqual(
            (found["model"], found["condition"], found["general_model"], found["general_condition"]),
            ("M", "gapped", "M", "all"),
        )
        self.rejected(
            SPECIALIZATION.replace('"gapped"', '"gaped"'),
            "子域 `M.gaped` 未出现在模型文档的子域表中。是否想写 `gapped`？",
        )
        self.rejected(
            SPECIALIZATION.replace('"periodic"', '"twisted"'),
            "边界 `twisted` 不在模型 `M` 设定表的「边界」一行中。",
        )
        self.rejected(
            SPECIALIZATION.replace('"M.all"', '"MM.all"') + "map = '$a=b$'\n",
            "模型 `MM` 不在模型目录中。是否想写 `M`？",
        )

    def test_a_specialization_across_models_uses_a_shared_boundary(self):
        other = MODEL.replace("`M`", "`Other`").replace("示例链", "另一条链")
        (self.root / "catalog/models/other.md").write_text(other)
        (self.root / "catalog/boundaries.md").write_text(
            "# Boundary conditions\n\n## `periodic` Periodic chain\n\n定义。\n"
        )
        across = SPECIALIZATION.replace('"M.all"', '"Other.all"') + "map = '$a=b$'\n"
        self.register(across)
        [found] = status.collect()["specializations"]
        self.assertEqual(found["map"], "$a=b$")
        # `openFree` is listed by both models and is not in the shared catalogue.
        self.rejected(
            across.replace('"periodic"', '"openFree"'),
            "跨模型的特化须使用公用边界目录中的边界 ID",
        )
        self.rejected(
            across + 'map_lean = { module = "No.Such", declaration = "f" }\n',
            "`map_lean` 指向不存在的模块 `No.Such`。",
        )

    def test_an_error_is_worded_once_in_chinese_and_carries_its_line(self):
        self.register(ENTRY + "\n" + ENTRY.replace('"all"', '"critical"'))
        for language in ("en", "zh"):
            with self.assertRaises(expected_results.RegistryError) as failure:
                status.collect(language)
            [problem] = failure.exception.problems
            self.assertEqual((problem.path.name, problem.line), ("example.toml", 11))
            self.assertEqual(problem.label, "M × critical × C（periodic）")
            self.assertEqual(
                str(failure.exception),
                "tasks/registry/example.toml:11: M × critical × C（periodic）：子域 `critical` 尚无定义。"
                "请把它写进模型文档的子域表，或在草稿中用 `domain` 写出提议的定义。",
            )
        self.rejected(
            ENTRY.replace("explicit_witness", "known_theorem").replace('"C"', '"D"'),
            "还不能定稿：判据 `D` 待写成严谨表述。",
        )

    def test_a_draft_may_carry_one_language_and_a_final_entry_carries_both(self):
        chinese_only = ENTRY.replace('summary = "Explicit witness Q"\n', "")
        self.rejected(chinese_only, "还不能定稿：缺少英文的 `summary`。")
        self.rejected(
            ENTRY.replace('summary_zh = "显式见证 Q"\n', ""), "还不能定稿：缺少中文的 `summary_zh`。"
        )
        draft = "[[task]]\ndraft = true\n" + chinese_only.removeprefix("[[task]]\n")
        self.assertEqual(self.claim(draft)["gaps"], ["缺少英文的 `summary`"])
        self.register(draft)
        [claim] = status.collect("en")["claims"]
        self.assertEqual(claim["gaps"], ["missing English `summary`"])
        # Until the translation arrives, the English page shows the text that exists.
        self.assertEqual(claim["summary"], "显式见证 Q")
        # A formula and a numbered locator are shared by both languages.
        shared = draft + "domain = '$J=1$'\nlocator = \"Eq. (3)\"\n"
        self.assertEqual(
            self.claim(shared.replace('"all"', '"critical"'))["gaps"],
            ["缺少英文的 `summary`", "子域 `critical` 待写进模型文档的子域表"],
        )

    def test_a_table_cell_with_an_escaped_bar_survives(self):
        claim = self.claim(ENTRY.replace('"all"', '"gapped"'))
        self.assertEqual(claim["domain"], "$\\lvert J\\rvert>1$，即 $J\\notin[-1,1]$")

    def test_a_draft_that_lacks_nothing_says_so(self):
        claim = self.claim("[[task]]\ndraft = true\n" + ENTRY.removeprefix("[[task]]\n"))
        self.assertEqual((claim["stage"], claim["gaps"]), ("draft", []))
        self.assertIn("检查项已齐，删去 `draft = true` 即可定稿", status.render(status.collect()))
        self.rejected('[[task]]\ndraft = "yes"\n' + ENTRY.removeprefix("[[task]]\n"), "`draft` 须为 true")

    def formalize(self, model, criterion):
        """Register Lean declarations for the given boundaries of M and of C."""
        rows = lambda table: "".join(f'{b} = "{d}"\n' for b, d in table.items())
        (self.root / "catalog/models/m.toml").write_text(
            f'id = "M"\nmodule = "{MODEL_MODULE}"\n[boundaries]\n' + rows(model)
            + '[conditions]\nall = "M.all"\ngapped = "M.gapped"\n'
        )
        (self.root / "catalog/criteria/c.toml").write_text(
            'id = "C"\nmodule = "Lib.C"\n[boundaries]\n' + rows(criterion)
        )

    def test_only_final_entries_state_a_lean_proposition(self):
        self.formalize({"periodic": "M.model"}, {"periodic": "C.criterion"})
        draft = "[[task]]\ndraft = true\n" + ENTRY.removeprefix("[[task]]\n")
        self.register(ENTRY + draft.replace('"all"', '"gapped"'))
        files, index = generate.render()
        self.assertEqual(list(index), ["M_C_periodic_all"])
        self.assertEqual(index["M_C_periodic_all"]["statement"], "Tasks.M.C.periodic.all")
        [body] = files.values()
        self.assertIn("namespace periodic\n\nnonrec abbrev all : Prop :=\n  Claim M.model C.criterion M.all", body)
        self.assertNotIn("gapped", body)

    def test_no_generated_file_lists_the_propositions(self):
        # lakefile.toml builds Tasks/ through a glob, so two contributions that each
        # add a proposition write different files.
        anchor = self.root / "Lean4QIntegrability/Tasks/Anchor.lean"
        self.assertEqual(generate.sync(check=True), [anchor])
        self.assertFalse(anchor.exists())
        self.assertEqual(generate.sync(), [anchor])
        fixed = anchor.read_text()
        self.assertTrue(fixed.startswith("module\n\n-- Generated by tasks/generate.py."))
        self.assertNotIn("import", fixed)
        self.formalize({"periodic": "M.model"}, {"periodic": "C.criterion"})
        self.register(ENTRY)
        self.assertEqual(generate.sync(), [self.root / "Lean4QIntegrability/Tasks/M/C.lean"])
        self.assertEqual(anchor.read_text(), fixed)
        self.assertEqual(generate.sync(check=True), [])

    def test_the_retired_list_of_propositions_is_rejected(self):
        (self.root / "Lean4QIntegrability").mkdir()
        (self.root / "Lean4QIntegrability/Tasks.lean").write_text("module\n")
        with self.assertRaisesRegex(ValueError, "Tasks.lean is no longer generated: delete it"):
            generate.sync(check=True)

    def test_a_criterion_outside_its_scope_states_its_own_proposition(self):
        self.formalize({"periodic": "M.model"}, {"periodic": "C.criterion"})
        self.register(
            ENTRY
            + ENTRY.replace('"all"', '"gapped"').replace('"holds"', '"not_applicable"')
        )
        files, index = generate.render()
        self.assertEqual(index["M_C_periodic_gapped"]["expectation"], "not_applicable")
        [body] = files.values()
        self.assertIn(
            "nonrec abbrev gapped : Prop :=\n  NotApplicableClaim M.model C.criterion M.gapped",
            body,
        )
        self.assertIn("public import Lean4QIntegrability.Core.Catalog.NotApplicable\n", body)
        # The other two expectations need nothing beyond the model and the criterion.
        self.register(ENTRY)
        [body] = generate.render()[0].values()
        self.assertNotIn("NotApplicable", body)

    def test_a_formalized_model_lists_the_boundaries_it_does_not_cover(self):
        self.formalize({"periodic": "M.model"}, {"periodic": "C.criterion"})
        self.register(ENTRY)
        state = status.collect()
        self.assertEqual(
            state["pending_boundaries"],
            [{"kind": "models", "id": "M", "boundary": "openFree",
              "mapping": "catalog/models/m.toml", "waiting": 0}],
        )
        report = status.render(state)
        self.assertIn("- 模型 `M` 的 `openFree`，登记到[模型 TOML](catalog/models/m.toml)\n", report)
        self.assertIn("`periodic` [`M.model`](Lean4QIntegrability/Models/M/Basic.lean)；`openFree` 待形式化 |", report)
        # The model counts as formalized from its first boundary on.
        self.assertIn("| 模型 | 1 | 1 | 1 |", report)

    def test_a_model_and_a_criterion_are_paired_on_the_registered_boundary(self):
        other = ENTRY.replace('"periodic"', '"openFree"')
        # The criterion has no declaration for the open chain, so its periodic one is not used.
        self.formalize({"periodic": "M.model", "openFree": "M.open"}, {"periodic": "C.criterion"})
        claim = self.claim(other)
        self.assertEqual(claim["stage"], "waiting")
        self.assertEqual(claim["blockers"], ["判据 `C` 的边界 `openFree` 待形式化"])
        state = status.collect()
        self.assertEqual(
            [(b["kind"], b["id"], b["boundary"], b["waiting"]) for b in state["pending_boundaries"]],
            [("criteria", "C", "openFree", 1)],
        )
        self.assertIn("- 判据 `C` 的 `openFree`，登记到[判据 TOML](catalog/criteria/c.toml)，1 条预期结果在等它", status.render(state))
        self.assertEqual(generate.render(), ({}, {}))
        # The model alone does not suffice either.
        self.formalize({"periodic": "M.model"}, {"periodic": "C.criterion", "openFree": "C.open"})
        self.assertEqual(self.claim(other)["blockers"], ["模型 `M` 的边界 `openFree` 待形式化"])
        self.assertEqual(generate.render(), ({}, {}))
        self.formalize(
            {"periodic": "M.model", "openFree": "M.open"},
            {"periodic": "C.criterion", "openFree": "C.open"},
        )
        claim = self.claim(other)
        self.assertEqual((claim["stage"], claim["statement"]), ("stated", "Tasks.M.C.openFree.all"))

    def test_one_subdomain_on_two_boundaries_gives_two_propositions(self):
        self.formalize(
            {"periodic": "M.model", "openFree": "M.open"},
            {"periodic": "C.criterion", "openFree": "C.open"},
        )
        self.register(ENTRY + ENTRY.replace('"periodic"', '"openFree"'))
        files, index = generate.render()
        self.assertEqual(
            {key: row["statement"] for key, row in index.items()},
            {"M_C_periodic_all": "Tasks.M.C.periodic.all", "M_C_openFree_all": "Tasks.M.C.openFree.all"},
        )
        [body] = files.values()
        self.assertIn("namespace openFree\n\nnonrec abbrev all : Prop :=\n  Claim M.open C.open M.all\n\nend openFree", body)
        self.assertIn("namespace periodic\n\nnonrec abbrev all : Prop :=\n  Claim M.model C.criterion M.all\n\nend periodic", body)

    def test_a_model_keeps_its_subdomain_predicates_in_their_own_file(self):
        self.register(ENTRY)
        basic = "structure Parameters where\n  J : ℝ\n\nnoncomputable abbrev model : Nat := 0\n"
        conditions = "def all (p : Parameters) : Prop := True\n@[simp] def M.gapped (p) : Prop := True\n"
        self.formalize({"periodic": "M.model"}, {"periodic": "C.criterion"})
        write_model(self.root, basic, conditions)
        [model] = status.collect()["models"]
        self.assertEqual(model["lean"], MODEL_FILES + "/Basic.lean")
        for files, reason in (
            ((None, conditions), "缺少 `Lean4QIntegrability/Models/M/Basic.lean`"),
            ((basic + conditions, ""), r"参数域 `all` 的谓词 `M.all` 须定义在 `\S+/Conditions.lean`"),
            (("", basic + conditions), r"边界 `periodic` 的声明 `M.model` 须定义在 `\S+/Basic.lean`"),
            # A name that only starts like the registered one is another declaration.
            ((basic, conditions.replace("def all ", "def all' ")), "谓词 `M.all` 须定义在"),
            ((basic, conditions.replace("def all ", "-- def all ")), "谓词 `M.all` 须定义在"),
        ):
            with self.subTest(reason=reason):
                write_model(self.root, *files)
                with self.assertRaisesRegex(ValueError, reason):
                    status.collect()
        write_model(self.root, basic, conditions, imports=False)
        with self.assertRaisesRegex(ValueError, "须导入 `Lean4QIntegrability.Models.M.Basic`"):
            status.collect()
        # A model whose files sit elsewhere, or all in one module, is refused by name.
        for module in ("Lib.M", "Lean4QIntegrability.Models.M.Basic"):
            (self.root / "catalog/models/m.toml").write_text(
                f'id = "M"\nmodule = "{module}"\n[boundaries]\nperiodic = "M.model"\n'
            )
            with self.subTest(module=module):
                with self.assertRaisesRegex(ValueError, f"`module` 须为 `{MODEL_MODULE}`"):
                    status.collect()

    def test_a_mapping_names_its_declarations_by_boundary(self):
        self.register(ENTRY)
        for text in (
            f'id = "M"\nmodule = "{MODEL_MODULE}"\ndeclaration = "M.model"\nboundary = "periodic"\n',
            f'id = "M"\nmodule = "{MODEL_MODULE}"\n',
            f'id = "M"\nmodule = "{MODEL_MODULE}"\n[boundaries]\n',
        ):
            (self.root / "catalog/models/m.toml").write_text(text)
            for read in (status.collect, generate.render):
                with self.subTest(text=text, read=read.__module__):
                    with self.assertRaisesRegex(ValueError, r"`\[boundaries\]` 表"):
                        read()


OVERVIEW_MODEL = """# Example chain

English | [中文](m.zh.md)

Stable ID: `M`. Nearest-neighbor coupling in a field.

## Hamiltonian

$$
H_N=\\sum_j\\bigl(JZ_jZ_{j+1}+hX_j\\bigr)
$$

| Setting | Value |
| --- | --- |
| On-site degrees of freedom | `spinHalf` |
| Boundary | `periodic` |

Write the bond term as

$$
b_j=Z_jZ_{j+1}
$$

## Parameters and subdomains

| Subdomain ID | Exact condition | Motivation |
| --- | --- | --- |
| `all` | $J\\in\\mathbb R$ | Everything |
| `gapped` | $J>1$ | Gapped |

## Test cases

Cases.

## Sources and rationale

Sources.
"""
OVERVIEW_MODEL_ZH = """# 示例链

[English](m.md) | 中文

稳定 ID 为 `M`。最近邻耦合加外场。

## Hamiltonian

$$
H_N=\\sum_j\\bigl(JZ_jZ_{j+1}+hX_j\\bigr)
$$

| 设定 | 取值 |
| --- | --- |
| 单点自由度 | `spinHalf` |
| 边界 | `periodic` |

## 参数与子域

| 子域 ID | 精确条件 | 研究动机 |
| --- | --- | --- |
| `all` | $J\\in\\mathbb R$ | 全部 |
| `gapped` | $J>1$ | 有能隙 |

## 测试用例

用例。

## 来源与依据

出处。
"""
OVERVIEW_DRAFT = """# Draft criterion

Stable ID: `C`. Label: integrable. Some transfer matrix exists.

Specification status: incomplete. Settle the scope.

## Criterion condition

A transfer matrix exists.

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| Boundary | Undetermined |

## Sources and rationale

Sources.
"""
OVERVIEW_CRITERION = """# Stated criterion

Stable ID: `D`. Label: nonintegrable. Every charge is trivial.

## Criterion condition

$$
\\forall Q:\\quad[H_N,Q]=0\\ \\Longrightarrow\\ Q=aI+bH_N
$$

## Scope

| Setting | Value |
| --- | --- |
| Input | `chainFamily` |
| Boundary | `periodic` |

## Sources and rationale

Sources.
"""


RELATION = """id = "link"

[relation]
kind = "{kind}"
from = "C"
to = "D"
extra_hypotheses = {extra}
"""


COVER = """id = "cover"

[relation]
kind = "covers"
criteria = ["C", "D"]

[relation.domain]
model = "M"
condition = "gapped"
boundaries = ["periodic"]
"""


class RelationTests(unittest.TestCase):
    """A registered relation states its own proposition and carries expected results."""

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for module in (status, generate):
            self.enterContext(patch.object(module, "ROOT", self.root))
        for folder in ("catalog/models", "catalog/criteria", "catalog/knowledge", "verifier", "tasks/registry"):
            (self.root / folder).mkdir(parents=True)
        (self.root / "verifier/targets.toml").write_text("")
        (self.root / "catalog/models/m.md").write_text(MODEL)
        for key in "CD":
            (self.root / f"catalog/criteria/{key.lower()}.md").write_text(CRITERION.format(key))
        self.formalize()

    def formalize(self, conditions=("all", "gapped"), boundaries=("periodic",), criteria="CD"):
        (self.root / "catalog/models/m.toml").write_text(
            f'id = "M"\nmodule = "{MODEL_MODULE}"\n[boundaries]\n'
            + "".join(f'{b} = "M.{b}"\n' for b in boundaries)
            + "[conditions]\n"
            + "".join(f'{c} = "M.{c}"\n' for c in conditions)
        )
        for key in "CD":
            path = self.root / f"catalog/criteria/{key.lower()}.toml"
            path.unlink(missing_ok=True)
            if key in criteria:
                path.write_text(
                    f'id = "{key}"\nmodule = "Lib.{key}"\n[boundaries]\nperiodic = "{key}.criterion"\n'
                )

    def register(self, entry):
        (self.root / "tasks/registry/example.toml").write_text(entry)

    def relate(self, kind="implies", extra="false", more="", head=""):
        (self.root / "catalog/knowledge/link.toml").write_text(
            head + RELATION.format(kind=kind, extra=extra) + more
        )

    def prove(self, **proofs):
        folder = self.root / "verifier/targets"
        folder.mkdir(exist_ok=True)
        for target, name in proofs.items():
            (folder / f"{target}.toml").write_text(
                f'proof_module = "Lib.Proofs.{name}"\nproof = "@P.{name}"\n'
            )

    def test_a_specialization_states_its_own_proposition(self):
        self.register(SPECIALIZATION)
        files, index, [row] = generate.relations()
        target = "M_periodic_gapped_specializes_M_all"
        self.assertEqual(list(index), [target])
        self.assertEqual(
            index[target]["statement"], "Tasks.Specializations.M.periodic.gapped_to_M_all"
        )
        [(path, body)] = files.items()
        self.assertEqual(
            path, self.root / "Lean4QIntegrability/Tasks/Specializations/M.lean"
        )
        self.assertIn(
            "namespace periodic\n\nnonrec abbrev gapped_to_M_all : Prop :=\n"
            "  Model.Specializes M.periodic M.periodic M.gapped M.all id\n",
            body,
        )
        self.assertIn("public import Lean4QIntegrability.Core.Catalog.Relation\n", body)
        # Expected results and relations share one index of verification targets.
        self.assertEqual(list(generate.targets()), [target])
        [shown] = status.collect()["relations"]
        self.assertEqual((shown["stage"], shown["blockers"]), ("stated", []))
        report = status.render(status.collect())
        self.assertIn("| 模型之间的特化 | 1 | 1 | 1 | 0 | 0 |", report)
        self.assertIn(
            f"- `{target}`：[Tasks.Specializations.M.periodic.gapped_to_M_all]"
            "(Lean4QIntegrability/Tasks/Specializations/M.lean)",
            report,
        )

    def test_a_specialization_waits_for_the_lean_declarations_of_both_sides(self):
        self.register(SPECIALIZATION.replace('"periodic"', '"openFree"'))
        self.formalize(conditions=("all",))
        self.assertEqual(generate.relations()[:2], ({}, {}))
        [row] = status.collect()["relations"]
        self.assertEqual(row["stage"], "waiting")
        self.assertEqual(
            row["blockers"], ["模型 `M` 的边界 `openFree` 待形式化", "参数域 `M.gapped` 待形式化"]
        )
        self.assertIn("等待：模型 `M` 的边界 `openFree` 待形式化；", status.render(status.collect()))
        (self.root / "catalog/models/m.toml").unlink()
        [row] = status.collect()["relations"]
        self.assertEqual(row["blockers"], ["模型 `M` 待形式化"])

    def test_a_specialization_across_models_needs_the_lean_parameter_map(self):
        (self.root / "catalog/models/other.md").write_text(
            MODEL.replace("`M`", "`Other`").replace("示例链", "另一条链")
        )
        (self.root / "catalog/models/other.toml").write_text(
            'id = "Other"\nmodule = "Lean4QIntegrability.Models.Other.Conditions"\n'
            '[boundaries]\nperiodic = "Other.periodic"\n[conditions]\nall = "Other.all"\n'
        )
        (self.root / "catalog/boundaries.md").write_text(
            "# Boundary conditions\n\n## `periodic` Periodic chain\n\n定义。\n"
        )
        across = SPECIALIZATION.replace('"M.all"', '"Other.all"') + "map = '$a=b$'\n"
        self.register(across)
        _, index, [row] = generate.relations()
        self.assertEqual((index, row["missing"]), ({}, [("map", "M", "Other")]))
        self.register(across + 'map_lean = { module = "Lib.Maps", declaration = "M.toOther" }\n')
        files, index, _ = generate.relations()
        self.assertEqual(list(index), ["M_periodic_gapped_specializes_Other_all"])
        [body] = files.values()
        self.assertIn(
            "nonrec abbrev gapped_to_Other_all : Prop :=\n"
            "  Model.Specializes M.periodic Other.periodic M.gapped Other.all M.toOther\n",
            body,
        )
        self.assertIn("public import Lib.Maps\n", body)

    def test_a_criterion_relation_states_one_proposition_per_boundary(self):
        self.relate("excludes")
        files, index, _ = generate.relations()
        self.assertEqual(index["link_periodic"]["statement"], "Tasks.Relations.link.periodic")
        [(path, body)] = files.items()
        self.assertEqual(path, self.root / "Lean4QIntegrability/Tasks/Relations/link.lean")
        self.assertIn(
            "nonrec abbrev periodic : Prop :=\n"
            "  Criterion.Excludes C.criterion D.criterion (fun _ => True)\n",
            body,
        )
        self.assertIn("| 判据之间的关系 | 1 | 1 | 1 | 0 | 0 |", status.render(status.collect()))

    def test_extra_hypotheses_are_never_read_as_none(self):
        self.relate(extra="true")
        _, index, [row] = generate.relations()
        self.assertEqual((index, row["missing"]), ({}, [("hypotheses", "link", "periodic")]))
        [shown] = status.collect()["relations"]
        self.assertEqual(
            shown["blockers"], ["边界 `periodic` 的前提谓词待形式化，登记到 `[relation.hypotheses]`"]
        )
        self.relate(
            extra="true",
            more='\n[relation.hypotheses]\nperiodic = "C.linkHypotheses"\n',
            head='module = "Lib.C.Relations"\n',
        )
        files, index, [row] = generate.relations()
        [body] = files.values()
        self.assertIn("  Criterion.Implies C.criterion D.criterion C.linkHypotheses\n", body)
        self.assertIn("public import Lib.C.Relations\n", body)
        self.assertEqual(
            row["hypothesis"], {"module": "Lib.C.Relations", "declaration": "C.linkHypotheses"}
        )
        # A table without the explicit field, or against it, states nothing.
        self.relate(extra="false", more='\n[relation.hypotheses]\nperiodic = "C.h"\n')
        self.assertEqual(generate.relations(), ({}, {}, []))

    def test_a_criterion_relation_waits_for_both_criteria(self):
        self.relate()
        self.formalize(criteria="C")
        [row] = status.collect()["relations"]
        self.assertEqual((row["target"], row["blockers"]), (None, ["判据 `D` 待形式化"]))
        self.assertIn("等待：判据 `D` 待形式化", status.render(status.collect()))

    def cover(self, source=COVER):
        (self.root / "catalog/knowledge/cover.toml").write_text(source)

    def test_a_cover_states_one_proposition_on_each_boundary_of_its_domain(self):
        self.cover()
        files, index, [row] = generate.relations()
        self.assertEqual(index["cover_periodic"]["statement"], "Tasks.Relations.cover.periodic")
        [(path, body)] = files.items()
        self.assertEqual(path, self.root / "Lean4QIntegrability/Tasks/Relations/cover.lean")
        self.assertIn(
            "nonrec abbrev periodic : Prop :=\n"
            "  Criterion.Covers [C.criterion, D.criterion] (Model.range M.periodic M.gapped)\n",
            body,
        )
        for module in ("Lean4QIntegrability.Core.Catalog.Relation", MODEL_MODULE, "Lib.C", "Lib.D"):
            self.assertIn(f"public import {module}\n", body)
        self.assertEqual(
            (row["criteria"], row["model"], row["condition"], row["boundary"]),
            (["C", "D"], "M", "gapped", "periodic"),
        )
        report = status.render(status.collect())
        self.assertIn("| 判据之间的关系 | 1 | 1 | 1 | 0 | 0 |", report)
        self.assertRegex(report, r"\| .*C.*、.*D.* `covers` .*`gapped` \| `periodic` \| 无 \|")
        # The boundaries are the listed ones, whatever else the criteria formalize.
        self.cover(COVER.replace('["periodic"]', '["periodic", "openFree"]'))
        self.formalize(boundaries=("periodic", "openFree"))
        _, index, rows = generate.relations()
        self.assertEqual(list(index), ["cover_periodic"])
        self.assertEqual(
            rows[1]["missing"], [("boundary", "C", "openFree"), ("boundary", "D", "openFree")]
        )

    def test_a_cover_of_a_subdomain_with_a_size_set_reads_the_restricted_model(self):
        self.cover()
        with (self.root / "catalog/models/m.toml").open("a") as mapping:
            mapping.write('[sizes]\ngapped = "M.even"\n')
        [body] = generate.relations()[0].values()
        self.assertIn(
            "  Criterion.Covers [C.criterion, D.criterion] "
            "(Model.range (Model.restrictSizes M.periodic M.even) M.gapped)\n",
            body,
        )
        self.assertIn("public import Lean4QIntegrability.Core.Catalog.SizeRestriction\n", body)

    def test_a_cover_waits_for_its_criteria_and_for_the_model_of_its_domain(self):
        self.cover()
        self.formalize(conditions=("all",), boundaries=("openFree",), criteria="C")
        self.assertEqual(generate.relations()[:2], ({}, {}))
        [row] = status.collect()["relations"]
        self.assertEqual(row["target"], "cover_periodic")
        self.assertEqual(
            row["blockers"],
            ["判据 `D` 待形式化", "模型 `M` 的边界 `periodic` 待形式化", "参数域 `M.gapped` 待形式化"],
        )
        (self.root / "catalog/models/m.toml").unlink()
        [row] = generate.relations()[2]
        self.assertEqual(row["missing"], [("criterion", "D", "D"), ("model", "M", "M")])

    def test_a_cover_without_its_own_fields_states_nothing(self):
        for source in (
            COVER.replace('criteria = ["C", "D"]', 'from = "C"\nto = "D"'),
            COVER.replace('["C", "D"]', '["D", "C"]'),
            COVER.replace('["C", "D"]', '["C"]'),
            COVER.replace('boundaries = ["periodic"]', "boundaries = []"),
            # An entry that is not a string is left out like any other malformed one.
            COVER.replace('["C", "D"]', '[["C"], ["D"]]'),
            COVER.replace('["C", "D"]', '[{ id = "C" }, { id = "D" }]'),
            COVER.replace('boundaries = ["periodic"]', 'boundaries = [["periodic"]]'),
            COVER.split("\n[relation.domain]")[0],
            COVER.replace("criteria =", "extra_hypotheses = false\ncriteria ="),
        ):
            self.cover(source)
            self.assertEqual(generate.relations(), ({}, {}, []))
        # The fields of a cover make no other relation either.
        self.relate("excludes", more='criteria = ["C", "D"]\n')
        self.assertEqual(generate.relations(), ({}, {}, []))

    def test_nothing_is_carried_along_a_cover_yet(self):
        self.register(ENTRY.replace('"all"', '"gapped"').replace('"holds"', '"fails"'))
        self.cover()
        self.assertEqual(generate.derivations(), [])
        self.assertEqual(status.collect()["derived"], [])
        # The exclusion of the same criteria is still read from a holding result alone.
        self.register(ENTRY.replace('"all"', '"gapped"'))
        self.relate("excludes")
        [item] = generate.derivations()
        self.assertEqual((item["via"]["kind"], item["expectation"]), ("excludes", "fails"))

    def test_a_specialization_carries_a_result_to_the_special_side(self):
        self.register(ENTRY + SPECIALIZATION)
        files, index = generate.render()
        self.assertEqual(sorted(index), ["M_C_periodic_all", "M_C_periodic_gapped"])
        corollary = index["M_C_periodic_gapped"]
        self.assertEqual(
            corollary["derived"],
            {"from": "M_C_periodic_all", "relation": "M_periodic_gapped_specializes_M_all"},
        )
        self.assertNotIn("proof", corollary)
        [body] = files.values()
        self.assertIn("nonrec abbrev gapped : Prop :=\n  Claim M.periodic C.criterion M.gapped\n", body)
        [row] = status.collect()["derived"]
        self.assertEqual((row["verdict"], row["stage"]), ("corollary", "stated"))
        # Its proof is composed once both premises have registered proofs.
        self.prove(M_C_periodic_all="all")
        self.assertNotIn("proof", generate.render()[1]["M_C_periodic_gapped"])
        self.prove(M_C_periodic_all="all", M_periodic_gapped_specializes_M_all="spec")
        corollary = generate.render()[1]["M_C_periodic_gapped"]
        self.assertEqual(corollary["proof"], "Claim.specialize (@P.all) (@P.spec)")
        self.assertEqual(
            corollary["proof_modules"],
            ["Lean4QIntegrability.Core.Catalog.Relation", "Lib.Proofs.all", "Lib.Proofs.spec"],
        )
        state = status.collect()
        [row] = state["derived"]
        self.assertEqual((row["stage"], row["proof"]), ("proved", "Claim.specialize (@P.all) (@P.spec)"))
        self.assertEqual(state["lemmas"], [])
        report = status.render(state)
        self.assertIn("`M_C_periodic_all` 经 `M_periodic_gapped_specializes_M_all`", report)
        self.assertIn(
            "- `M_C_periodic_gapped`：运行 `python3 verifier/check.py M_C_periodic_gapped", report
        )
        # A proof registered by hand takes the place of the composed one.
        self.prove(
            M_C_periodic_all="all",
            M_periodic_gapped_specializes_M_all="spec",
            M_C_periodic_gapped="direct",
        )
        self.assertNotIn("proof", generate.render()[1]["M_C_periodic_gapped"])
        [row] = status.collect()["derived"]
        self.assertEqual(row["proof"], "P.direct")

    def test_conflicting_corollaries_are_rejected_before_generation_or_reporting(self):
        self.formalize(conditions=("all", "other", "gapped"))
        model = self.root / "catalog/models/m.md"
        model.write_text(MODEL.replace("| `all`", "| `other` | $J>0$ | 正 |\n| `all`"))
        other = ENTRY.replace('"all"', '"other"')
        routes = SPECIALIZATION + SPECIALIZATION.replace("M.all", "M.other")
        for outcome in ("fails", "not_applicable"):
            self.register(ENTRY + other.replace("holds", outcome) + routes)
            for check in (generate.targets, status.collect):
                with self.subTest(outcome=outcome, check=check.__name__):
                    with self.assertRaisesRegex(
                        ValueError, f"conflicting corollaries.*gapped.*holds.*M_all.*{outcome}.*M_other"
                    ):
                        check()

    def test_an_unproved_source_falls_back_to_a_proved_specialization(self):
        self.relate()
        self.register(ENTRY + ENTRY.replace('"all"', '"gapped"') + SPECIALIZATION)
        self.prove(M_C_periodic_all="all", link_periodic="link", M_periodic_gapped_specializes_M_all="spec")
        result = generate.render()[1]["M_D_periodic_gapped"]
        self.assertEqual(result["derived"]["from"], "M_D_periodic_all")
        self.assertEqual(
            result["proof"],
            "Claim.specialize (Claim.imply (@P.all) (@P.link) (fun _ _ => trivial)) (@P.spec)",
        )
        [row] = [r for r in status.collect()["derived"] if r["target"] == "M_D_periodic_gapped"]
        self.assertEqual((row["stage"], len(row["routes"])), ("proved", 2))

    def test_an_unproved_route_can_be_replaced_by_a_later_composed_proof(self):
        self.formalize(conditions=("all", "gapped", "other"))
        other = SPECIALIZATION.replace("gapped", "other")
        via_other = SPECIALIZATION.replace("M.all", "M.other")
        reverse = other.replace("M.all", "M.gapped")
        self.register(ENTRY + SPECIALIZATION + other + via_other + reverse)
        self.prove(
            M_C_periodic_all="all",
            M_periodic_gapped_specializes_M_other="forward",
            M_periodic_other_specializes_M_gapped="reverse",
        )
        # Neither direction of a cycle can be its own evidence.
        index = generate.render()[1]
        for key in ("M_C_periodic_gapped", "M_C_periodic_other"):
            self.assertNotIn("proof", index[key])
        self.prove(M_periodic_other_specializes_M_all="step")
        result = generate.render()[1]["M_C_periodic_gapped"]
        self.assertEqual(
            result["derived"],
            {"from": "M_C_periodic_other", "relation": "M_periodic_gapped_specializes_M_other"},
        )
        self.assertEqual(
            result["proof"], "Claim.specialize (Claim.specialize (@P.all) (@P.step)) (@P.forward)"
        )
        self.assertIn("Lib.Proofs.step", result["proof_modules"])
        self.assertNotIn("Lib.Proofs.reverse", result["proof_modules"])

    def test_multiple_complete_routes_are_independent_of_registry_order(self):
        self.formalize(conditions=("all", "left", "right", "gapped"))
        routes = [
            SPECIALIZATION.replace("gapped", side) + SPECIALIZATION.replace("M.all", f"M.{side}")
            for side in ("left", "right")
        ]
        self.prove(
            M_C_periodic_all="all",
            M_periodic_left_specializes_M_all="left",
            M_periodic_right_specializes_M_all="right",
            M_periodic_gapped_specializes_M_left="viaLeft",
            M_periodic_gapped_specializes_M_right="viaRight",
        )
        self.register(ENTRY + "".join(routes))
        result = generate.render()[1]["M_C_periodic_gapped"]
        self.assertIn("@P.viaLeft", result["proof"])
        self.register(ENTRY + "".join(reversed(routes)))
        self.assertEqual(generate.render()[1]["M_C_periodic_gapped"], result)

    def test_a_conditional_route_does_not_conflict_with_a_corollary(self):
        self.relate(extra="true")
        other = ENTRY.replace('"C"', '"D"').replace('"holds"', '"fails"')
        self.register(ENTRY + other + SPECIALIZATION)
        rows = status.collect()["derived"]
        self.assertEqual(
            {r["expectation"]: r["verdict"] for r in rows if r["target"] == "M_D_periodic_gapped"},
            {"holds": "conditional", "fails": "corollary"},
        )

    def test_other_expectations_use_their_own_transfer_theorem(self):
        self.register(ENTRY.replace('"holds"', '"not_applicable"') + SPECIALIZATION)
        self.prove(M_C_periodic_all="all", M_periodic_gapped_specializes_M_all="spec")
        files, index = generate.render()
        self.assertEqual(
            index["M_C_periodic_gapped"]["proof"],
            "NotApplicableClaim.specialize (@P.all) (@P.spec)",
        )
        [body] = files.values()
        self.assertIn("  NotApplicableClaim M.periodic C.criterion M.gapped\n", body)

    def test_a_registered_result_is_compared_with_the_carried_one(self):
        special = ENTRY.replace('"all"', '"gapped"')
        self.register(ENTRY + special + SPECIALIZATION)
        self.assertEqual(sorted(generate.render()[1]), ["M_C_periodic_all", "M_C_periodic_gapped"])
        [row] = status.collect()["derived"]
        self.assertEqual(row["verdict"], "consistent")
        self.assertIn("与登记一致：`M_C_periodic_gapped`", status.render(status.collect()))
        self.register(ENTRY + special.replace('"holds"', '"fails"') + SPECIALIZATION)
        index = generate.render()[1]
        self.assertEqual(index["M_C_periodic_gapped"]["expectation"], "fails")
        self.assertNotIn("derived", index["M_C_periodic_gapped"])
        [row] = status.collect()["derived"]
        self.assertEqual((row["verdict"], row["registered"]), ("conflict", "fails"))
        self.assertIn("**预期冲突**：登记为 `fails`", status.render(status.collect()))

    def test_a_draft_carries_nothing(self):
        draft = "[[task]]\ndraft = true\n" + ENTRY.removeprefix("[[task]]\n")
        self.register(draft + SPECIALIZATION)
        self.assertEqual(generate.derivations(), [])

    def test_an_implication_without_hypotheses_carries_a_holding_result(self):
        self.register(ENTRY)
        self.relate()
        self.prove(M_C_periodic_all="all", link_periodic="link")
        corollary = generate.render()[1]["M_D_periodic_all"]
        self.assertEqual(
            corollary["proof"], "Claim.imply (@P.all) (@P.link) (fun _ _ => trivial)"
        )
        # It is carried on along a specialization.
        self.register(ENTRY + SPECIALIZATION)
        self.assertEqual(
            sorted(generate.render()[1]),
            ["M_C_periodic_all", "M_C_periodic_gapped", "M_D_periodic_all", "M_D_periodic_gapped"],
        )

    def test_a_conclusion_with_further_obligations_states_no_proposition(self):
        self.register(ENTRY)
        self.relate("excludes")
        self.assertEqual(list(generate.render()[1]), ["M_C_periodic_all"])
        [row] = status.collect()["derived"]
        self.assertEqual(
            (row["criterion"], row["expectation"], row["verdict"], row["needs"]),
            ("D", "fails", "conditional", ["scope"]),
        )
        report = status.render(status.collect())
        self.assertIn("（还需要：判据在子域上处处适用）", report)
        self.assertIn("未生成命题，登记一条预期结果后证明", report)
        # Extra hypotheses must hold on the whole subdomain, so the implication is not automatic either.
        self.relate(extra="true")
        self.assertEqual(list(generate.render()[1]), ["M_C_periodic_all"])
        [row] = status.collect()["derived"]
        self.assertEqual((row["expectation"], row["needs"]), ("holds", ["hypotheses"]))
        # A failing consequent refutes the antecedent where its scope and the hypotheses hold.
        self.register(ENTRY.replace('"C"', '"D"').replace('"holds"', '"fails"'))
        [row] = status.collect()["derived"]
        self.assertEqual(
            (row["criterion"], row["expectation"], row["needs"]),
            ("C", "fails", ["hypotheses", "scope"]),
        )
        # A registered result that differs is a question about the premises, not yet a conflict.
        self.register(ENTRY + ENTRY.replace('"C"', '"D"').replace('"holds"', '"fails"'))
        verdicts = {row["criterion"]: row["verdict"] for row in status.collect()["derived"]}
        self.assertEqual(verdicts, {"D": "premises", "C": "premises"})

    def test_a_model_cannot_take_the_name_of_a_relation_directory(self):
        (self.root / "catalog/models/m.toml").write_text(
            'id = "Relations"\nmodule = "Lib.R"\n[boundaries]\nperiodic = "R.periodic"\n'
        )
        with self.assertRaisesRegex(ValueError, "cannot be a model ID"):
            generate.relations()


class OverviewTests(unittest.TestCase):
    """The browsing page of a specification directory quotes its specifications."""

    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(patch.object(status, "ROOT", self.root))
        for folder in ("catalog/models", "catalog/criteria", "verifier", "tasks/registry"):
            (self.root / folder).mkdir(parents=True)
        (self.root / "verifier/targets.toml").write_text("")
        self.models = self.root / "catalog/models"
        (self.models / "m.md").write_text(OVERVIEW_MODEL)
        (self.models / "m.zh.md").write_text(OVERVIEW_MODEL_ZH)
        (self.root / "catalog/criteria/c.md").write_text(OVERVIEW_DRAFT)
        (self.root / "catalog/criteria/d.md").write_text(OVERVIEW_CRITERION)

    def page(self, kind, language):
        return status.overview(status.collect(language), kind, language)

    def test_a_model_shows_its_summary_first_formula_settings_and_subdomains(self):
        page = self.page("models", "en")
        self.assertIn(
            "## [Example chain](m.md)\n\n`M` · Awaiting formalization\n\n"
            "Nearest-neighbor coupling in a field.\n\n"
            "$$\nH_N=\\sum_j\\bigl(JZ_jZ_{j+1}+hX_j\\bigr)\n$$\n\n"
            "| On-site degrees of freedom | Boundary |\n| --- | --- |\n| `spinHalf` | `periodic` |\n\n"
            "Subdomains: `all`, `gapped`\n",
            page,
        )
        self.assertNotIn("b_j", page)

    def test_the_chinese_page_quotes_the_chinese_specification(self):
        self.assertIn(
            "## [示例链](m.zh.md)\n\n`M` · 待形式化\n\n最近邻耦合加外场。\n\n"
            "$$\nH_N=\\sum_j\\bigl(JZ_jZ_{j+1}+hX_j\\bigr)\n$$\n\n"
            "| 单点自由度 | 边界 |\n| --- | --- |\n| `spinHalf` | `periodic` |\n\n"
            "子域：`all`、`gapped`\n",
            self.page("models", "zh"),
        )

    def test_each_page_reads_the_standard_forms_of_its_language(self):
        english = (
            "## Standard forms\n\nA reading aid.\n\n"
            "| Subdomain ID | Name | Standard form | Parameter values |\n| --- | --- | --- | --- |\n"
            "| `all` | Any chain | None | None |\n"
            "| ↳ `gapped` | Gapped chain | $H_N=\\sum_jJZ_jZ_{j+1}$ | $J>1$ |\n\n"
        )
        chinese = (
            "## 标准形\n\n只帮助阅读。\n\n"
            "| 子域 ID | 名称 | 标准形 | 参数取值 |\n| --- | --- | --- | --- |\n"
            "| `all` | 任意链 | 无 | 无 |\n"
            "| ↳ `gapped` | 有能隙的链 | $H_N=\\sum_jJZ_jZ_{j+1}$ | $J>1$ |\n\n"
        )
        (self.models / "m.md").write_text(OVERVIEW_MODEL.replace("## Test cases", english + "## Test cases"))
        # The definitions of the subdomains are read from their own table.
        [model] = status.collect("en")["models"]
        self.assertEqual(list(model["subdomains"]), ["all", "gapped"])
        # A subdomain without one familiar form gives its name alone.
        self.assertEqual(
            model["standard_forms"],
            {
                "all": ("Any chain", "", ""),
                "gapped": ("Gapped chain", "$H_N=\\sum_jJZ_jZ_{j+1}$", "$J>1$"),
            },
        )
        # A row marked ↳ belongs to the family of the unmarked row above it.
        self.assertEqual(model["families"], {"gapped": "all"})
        with self.assertRaisesRegex(ValueError, "standard-form IDs differ"):
            status.collect("zh")
        flat = chinese.replace("↳ ", "")
        (self.models / "m.zh.md").write_text(OVERVIEW_MODEL_ZH.replace("## 测试用例", flat + "## 测试用例"))
        with self.assertRaisesRegex(ValueError, "nest other subdomains"):
            status.collect("zh")
        (self.models / "m.zh.md").write_text(OVERVIEW_MODEL_ZH.replace("## 测试用例", chinese + "## 测试用例"))
        [model] = status.collect("zh")["models"]
        self.assertEqual(model["families"], {"gapped": "all"})
        self.assertEqual(model["standard_forms"]["all"], ("任意链", "", ""))
        self.assertEqual(model["standard_forms"]["gapped"][0], "有能隙的链")
        # The overview keeps listing subdomains by ID.
        self.assertIn("子域：`all`、`gapped`\n", self.page("models", "zh"))

    def test_a_formalized_entry_links_its_lean_declaration_from_the_directory(self):
        (self.models / "m.toml").write_text(
            f'id = "M"\nmodule = "{MODEL_MODULE}"\n[boundaries]\nperiodic = "M.model"\n'
        )
        write_model(self.root, "def model := 0\n", "")
        self.assertIn(
            "`M` · Lean declaration: `periodic` "
            "[`M.model`](../../Lean4QIntegrability/Models/M/Basic.lean)\n",
            self.page("models", "en"),
        )

    def test_criteria_are_grouped_by_label_and_a_draft_keeps_its_note(self):
        draft = self.root / "catalog/criteria/c.md"
        draft.write_text(OVERVIEW_DRAFT.replace(
            "A transfer matrix exists.",
            "A transfer matrix exists.\n\n| Setting | Example |\n| --- | --- |\n| Example only | 1 |",
        ))
        page = self.page("criteria", "en")
        self.assertNotIn("Example only", page)
        integrable, nonintegrable = page.split("## Labeled nonintegrable")
        self.assertIn(
            "### [Draft criterion](c.md)\n\n`C` · Needs a rigorous specification\n\n"
            "Some transfer matrix exists.\n\n"
            "Specification status: incomplete. Settle the scope.\n\n"
            "| Input | Boundary |\n| --- | --- |\n| `chainFamily` | Undetermined |\n",
            integrable,
        )
        self.assertIn(
            "### [Stated criterion](d.md)\n\n`D` · Awaiting formalization\n\n"
            "Every charge is trivial.\n\n"
            "$$\n\\forall Q:\\quad[H_N,Q]=0\\ \\Longrightarrow\\ Q=aI+bH_N\n$$\n",
            nonintegrable,
        )

    def test_a_label_without_criteria_says_so(self):
        (self.root / "catalog/criteria/d.md").unlink()
        self.assertTrue(self.page("criteria", "zh").endswith("## 标为不可积\n\n暂无。\n"))

    def test_the_literature_page_lists_each_work_and_who_cites_it(self):
        def page(language):
            return status.reference_overview(status.collect(language), language)

        self.assertTrue(page("en").endswith("\n\nNone.\n"))
        self.assertTrue(page("zh").endswith("\n\n暂无。\n"))
        fields = {
            "author": "Chiba, Yuuya and de Leeuw, Marius",
            "title": "Absence of charges in the {Ising} chain",
            "journal": "Physical Review B",
            "volume": "109",
            "pages": "035123",
            "year": "2024",
            "doi": "10.1103/PhysRevB.109.035123",
            "eprint": "2307.16703",
            "archiveprefix": "arXiv",
            "numbering": "arXiv v2",
        }
        folder = self.root / "catalog/references"
        folder.mkdir()
        (folder / "references.bib").write_text(
            references.render([references.Reference("article", "Chiba2024a", fields, 1)])
        )
        for name, text in (("m.md", OVERVIEW_MODEL), ("m.zh.md", OVERVIEW_MODEL_ZH)):
            (self.models / name).write_text(text + "\nFollows `Chiba2024a`, Eq. (1).\n")
        (self.root / "tasks/registry/m.toml").write_text(
            ENTRY.replace('"C"', '"D"')
            + 'reference = "Chiba2024a"\nlocator = "Eq. (3)"\n'
            + 'url = "https://arxiv.org/html/2307.16703#S3"\n'
        )
        self.assertTrue(
            page("en").endswith(
                "## Chiba & de Leeuw 2024a\n\n"
                "`Chiba2024a` · Yuuya Chiba and Marius de Leeuw. "
                "*Absence of charges in the Ising chain*. Physical Review B 109, 035123 (2024)."
                " · [doi:10.1103/PhysRevB.109.035123](https://doi.org/10.1103/PhysRevB.109.035123)"
                " · [arXiv:2307.16703](https://arxiv.org/abs/2307.16703)\n\n"
                "Formulas and theorems are numbered as in: arXiv v2.\n\n"
                "Cited by: [Example chain](../models/m.md)\n\n"
                "Expected results:\n"
                "- [`M` × `all` × `D` (`periodic`), Eq. (3)](https://arxiv.org/html/2307.16703#S3)\n"
            )
        )
        chinese = page("zh")
        self.assertIn("`Chiba2024a` · Yuuya Chiba、Marius de Leeuw. *Absence", chinese)
        self.assertIn("公式和定理的编号依据：arXiv v2。", chinese)
        self.assertIn("引用它的表述：[示例链](../models/m.zh.md)", chinese)
        self.assertIn("- [`M` × `all` × `D`（`periodic`），Eq. (3)]", chinese)

    def test_generated_pages_are_not_specifications(self):
        pages = status.pages()
        self.assertEqual(
            {path.relative_to(self.root).as_posix() for path in pages},
            {
                "STATUS.md",
                "STATUS.zh.md",
                "catalog/models/INDEX.md",
                "catalog/models/INDEX.zh.md",
                "catalog/criteria/INDEX.md",
                "catalog/criteria/INDEX.zh.md",
                "catalog/references/INDEX.md",
                "catalog/references/INDEX.zh.md",
            },
        )
        for path, body in pages.items():
            path.parent.mkdir(exist_ok=True)
            path.write_text(body)
        self.assertEqual(specs(self.models), [self.models / "m.md"])
        self.assertEqual(status.pages(), pages)
