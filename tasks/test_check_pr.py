"""One lane for each pull request, and a title that says what it does.

A proof that shares a pull request with a statement waits for the signature that the
statement needs, and a title like "Refute absence of higher local charges" leaves the
reader to work out which criterion was registered as what. These cases hold the rule
that sorts the changed files into lanes and the rule for the title, and compare both
with the workflow and the template that a contributor meets.
"""

import json
import re
import subprocess
import tempfile
import unittest
from pathlib import Path

import check_pr
from check_pr import (
    EXCEPTION,
    INFRASTRUCTURE,
    LIBRARY,
    RESULT,
    SECTIONS,
    STATEMENT,
    TITLE_LIMIT,
    body_problems,
    check,
    lane_of,
    lane_problems,
    lanes,
    read_facts,
    size_remarks,
    title_problems,
)

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ROOT / ".github/workflows/pr.yml"
TEMPLATE = ROOT / ".github/pull_request_template.md"
LEAN = "Lean4QIntegrability/"
# The files of a repository with one family of review objects and one criterion.
TREE = {
    "tasks/lean_review/targets/spin_half/xxz/target.py",
    "tasks/lean_review/targets/reshetikhin_condition/target.py",
}
FILLED = "## 贡献内容\n证明\n## 请审核者核对\n入口定理\n## 验证依据\nlake build"


def lane(path, status="M"):
    return lane_of(status, path, TREE.__contains__)


class LaneTests(unittest.TestCase):
    def test_a_statement_is_a_specification_its_lean_form_or_its_review_object(self):
        for path in (
            "catalog/models/xxz.md",
            "catalog/models/xxz.toml",
            "catalog/criteria/reshetikhin_condition.md",
            "catalog/boundaries.md",
            LEAN + "Models/XXZ/Conditions.lean",
            LEAN + "Criteria/ReshetikhinCondition/Basic.lean",
            "tasks/lean_review/targets/spin_half/xxz/boundaries/periodic/target.py",
            "tasks/lean_review/targets/reshetikhin_condition/hooks.py",
        ):
            with self.subTest(path=path):
                self.assertEqual(lane(path), STATEMENT)

    def test_a_result_is_a_registration_a_proof_or_its_record(self):
        for path in (
            "tasks/registry/xxz.toml",
            "tasks/registry/i18n/xxz.toml",
            "catalog/knowledge/a_implies_b.md",
            "catalog/knowledge/a_implies_b.toml",
            LEAN + "Results/XXZ/ReshetikhinCondition/XXX.lean",
            "verifier/targets/XXZ_ReshetikhinCondition_periodic_xxx.toml",
        ):
            with self.subTest(path=path):
                self.assertEqual(lane(path), RESULT)
        self.assertEqual(lane("catalog/results/T.json", "A"), RESULT)

    def test_the_shared_lean_library_is_a_lane_of_its_own(self):
        self.assertEqual(lane(LEAN + "Core/Catalog/Basic.lean"), LIBRARY)
        self.assertEqual(lane(LEAN + "Knowledge/Pauli/Window.lean"), LIBRARY)

    def test_tools_guides_and_anything_unlisted_are_infrastructure(self):
        for path in (
            "tasks/generate.py",
            "tasks/lean_review/review.py",
            "verifier/check.py",
            ".github/workflows/status.yml",
            "CONTRIBUTING.md",
            "catalog/models/README.md",
            "catalog/templates/model.md",
            LEAN + "Results/README.zh.md",
            "tasks/registry/README.md",
            "tasks/registry/specializations.md",
            "a/new/folder/file.txt",
        ):
            with self.subTest(path=path):
                self.assertEqual(lane(path), INFRASTRUCTURE)

    def test_a_file_shared_by_a_family_of_review_objects_is_a_tool(self):
        # CONTRIBUTING.md keeps a submission from changing the tools that review it.
        self.assertEqual(
            lane("tasks/lean_review/targets/spin_half/hooks.py"), INFRASTRUCTURE
        )
        self.assertEqual(
            lane("tasks/lean_review/targets/spin_half/xxz/hooks.py"), STATEMENT
        )

    def test_a_translation_and_the_record_of_a_pair_go_with_their_page(self):
        self.assertEqual(lane("catalog/models/xxz.zh.md"), STATEMENT)
        self.assertEqual(lane("catalog/models/xxz.i18n.toml"), STATEMENT)
        self.assertEqual(lane("catalog/knowledge/a_implies_b.zh.md"), RESULT)
        self.assertEqual(lane("CONTRIBUTING.i18n.toml"), INFRASTRUCTURE)
        self.assertEqual(
            lane("tasks/registry/specializations.i18n.toml"), INFRASTRUCTURE
        )

    def test_receipts_and_generated_files_follow_the_change(self):
        for path in (
            LEAN + "Tasks/XXZ/ReshetikhinCondition.lean",
            "Lean4QIntegrability.lean",
            "catalog/reviews/xxz.json",
            "catalog/lean_reviews/xxz/periodic/report.json",
            "catalog/relation_reviews/approvals.json",
            "catalog/references/references.bib",
            "catalog/models/INDEX.zh.md",
            "STATUS.md",
            "catalog/knowledge/README.zh.md",
            "catalog/knowledge/README.i18n.toml",
        ):
            with self.subTest(path=path):
                self.assertIsNone(lane(path))

    def test_a_record_issued_again_follows_and_a_new_one_is_a_result(self):
        self.assertIsNone(lane("catalog/results/T.json", "M"))
        self.assertEqual(lane("catalog/results/T.json", "A"), RESULT)
        self.assertEqual(lane("catalog/results/T.json", "D"), RESULT)

    def test_a_statement_may_issue_again_the_records_that_bind_it(self):
        changes = [
            ("M", LEAN + "Models/XXZ/Conditions.lean"),
            ("M", "catalog/lean_reviews/xxz/periodic/report.json"),
            ("M", "catalog/results/XXZ_ReshetikhinCondition_periodic_xxx.json"),
            ("M", LEAN + "Tasks/XXZ/ReshetikhinCondition.lean"),
        ]
        self.assertEqual(list(lanes(changes, TREE.__contains__)), [STATEMENT])

    def test_one_lane_passes_and_two_are_refused(self):
        one = {RESULT: ["tasks/registry/xxz.toml"]}
        self.assertEqual(lane_problems(one), (RESULT, []))
        two = dict(one, **{STATEMENT: ["catalog/models/xxz.md"]})
        found, notes = lane_problems(two)
        self.assertIsNone(found)
        self.assertEqual([level for level, _ in notes], ["error"])
        self.assertIn("catalog/models/xxz.md", notes[0][1])
        self.assertIn("tasks/registry/xxz.toml", notes[0][1])

    def test_core_does_not_share_a_pull_request_with_the_tools(self):
        found = lanes(
            [("M", LEAN + "Core/Catalog/Relation.lean"), ("M", "tasks/generate.py")],
            TREE.__contains__,
        )
        self.assertEqual([level for level, _ in lane_problems(found)[1]], ["error"])

    def test_a_maintainer_lets_an_inseparable_change_through_by_label(self):
        two = {
            RESULT: ["tasks/registry/xxz.toml"],
            INFRASTRUCTURE: ["tasks/generate.py"],
        }
        self.assertEqual(
            [level for level, _ in lane_problems(two, [EXCEPTION])[1]], ["warning"]
        )
        self.assertEqual(
            [level for level, _ in lane_problems(two, ["bug"])[1]], ["error"]
        )

    def test_only_receipts_make_no_lane(self):
        self.assertEqual(lane_problems({}), (None, []))


class TitleTests(unittest.TestCase):
    def test_each_lane_has_its_verbs_in_both_languages(self):
        for found, title in (
            (STATEMENT, "Specify SpinOneNearestNeighbor"),
            (STATEMENT, "Formalize XXZ (openFree)"),
            (STATEMENT, "修订 XXZ：新增子域 staggeredField"),
            (RESULT, "Register NoHigherLocalCharges on XXZ (periodic, zeroField)"),
            (
                RESULT,
                "证明 NoHigherLocalCharges 在 XXZ 上不成立（periodic，zeroField）",
            ),
            (RESULT, "Correct ReshetikhinCondition on XXZ (periodic, staggeredField)"),
        ):
            with self.subTest(title=title):
                self.assertEqual(title_problems(title, found), [])

    def test_a_verb_needs_a_space_after_it(self):
        (problem,) = title_problems("证明周期 XXZ 链满足 ReshetikhinCondition", RESULT)
        self.assertIn("Put a space after `证明`", problem)

    def test_a_title_without_a_verb_of_the_lane_is_refused(self):
        self.assertEqual(
            len(title_problems("Disprove ReshetikhinCondition on XXZ", RESULT)), 1
        )
        self.assertEqual(
            len(title_problems("prove ReshetikhinCondition on XXZ", RESULT)), 1
        )

    def test_a_verb_of_the_other_lane_is_refused(self):
        (problem,) = title_problems("Formalize XXZ (openFree)", RESULT)
        self.assertIn("Register / 登记", problem)

    def test_infrastructure_takes_any_title_but_a_reserved_verb(self):
        for title in (
            "Let the review of a subdomain read its Hamiltonian section",
            "把 Covers 加为第三种判据关系",
            # No space follows 登记, so this is a sentence about registration.
            "登记命题不再重放全部验收记录，并把重放改为并行",
        ):
            for found in (INFRASTRUCTURE, LIBRARY, None):
                with self.subTest(title=title, lane=found):
                    self.assertEqual(title_problems(title, found), [])
        (problem,) = title_problems(
            "Prove that the generator terminates", INFRASTRUCTURE
        )
        self.assertIn("Open the title with another word", problem)

    def test_the_form_of_a_title(self):
        long = "Prove " + "X" * TITLE_LIMIT
        for title in (
            long,
            "Prove ReshetikhinCondition holds on XXZ.",
            "证明 ReshetikhinCondition 在 XXZ 上成立。",
            "Prove ReshetikhinCondition holds on XXZ ",
            "Prove ReshetikhinCondition holds on XXZ (#12)",
        ):
            with self.subTest(title=title):
                self.assertEqual(len(title_problems(title, RESULT)), 1)
        for title in ("WIP: review tools", "[WIP] review tools", "Draft: review tools"):
            with self.subTest(title=title):
                self.assertEqual(len(title_problems(title, INFRASTRUCTURE)), 1)
        self.assertEqual(title_problems("  ", RESULT), ["The title is empty."])

    def test_the_longest_title_of_the_registered_names_fits(self):
        title = (
            "Prove ParametrizedReshetikhinCondition not applicable on "
            "SpinHalfNearestNeighbor (periodic, 7 subdomains)"
        )
        self.assertLessEqual(len(title), TITLE_LIMIT)

    def test_prove_is_for_a_proof_and_register_for_none(self):
        title = "Prove ReshetikhinCondition holds on XXZ (periodic, xxx)"
        self.assertEqual(title_problems(title, RESULT, {"proves": True}), [])
        self.assertEqual(len(title_problems(title, RESULT, {"proves": False})), 1)
        title = "Register ReshetikhinCondition on XXZ (periodic, xxx)"
        self.assertEqual(title_problems(title, RESULT, {"proves": False}), [])
        self.assertEqual(len(title_problems(title, RESULT, {"proves": True})), 1)
        # A correction may come with the proof that showed the registration wrong.
        title = "Correct ReshetikhinCondition on XXZ (periodic, xxx)"
        for proves in (True, False):
            self.assertEqual(title_problems(title, RESULT, {"proves": proves}), [])

    def test_specify_is_for_a_new_specification(self):
        title = "Specify SpinOneNearestNeighbor"
        self.assertEqual(title_problems(title, STATEMENT, {"specifies": True}), [])
        self.assertEqual(len(title_problems(title, STATEMENT, {"specifies": False})), 1)
        self.assertEqual(
            title_problems("Revise XXZ", STATEMENT, {"specifies": False}), []
        )

    def test_the_title_uses_a_registered_name_of_the_change(self):
        facts = {"names": {"XXZ", "xxz", "ReshetikhinCondition"}}
        for title in (
            "Register ReshetikhinCondition on the periodic XX chain",
            "登记 XXZ 的两条预期",
            # A name counts next to Chinese text without a space between them.
            "登记 xxz的两条预期",
        ):
            with self.subTest(title=title):
                self.assertEqual(title_problems(title, RESULT, facts), [])
        (problem,) = title_problems(
            "Register the Reshetikhin witness of the XX chain", RESULT, facts
        )
        self.assertIn("ReshetikhinCondition, XXZ, xxz", problem)

    def test_a_name_inside_a_longer_name_is_not_named(self):
        facts = {"names": {"ReshetikhinCondition"}}
        title = "Register GeneralizedReshetikhinCondition on the periodic chain"
        self.assertEqual(len(title_problems(title, RESULT, facts)), 1)

    def test_a_proof_states_the_registered_verdict(self):
        for verdict, words in (
            ("holds", ("holds", "成立")),
            ("fails", ("fails", "不成立")),
            ("not_applicable", ("not applicable", "不适用")),
        ):
            facts = {"proves": True, "verdicts": {verdict}}
            for word in words:
                with self.subTest(word=word):
                    title = f"Prove ReshetikhinCondition {word} on XXZ"
                    self.assertEqual(title_problems(title, RESULT, facts), [])
            title = "Prove ReshetikhinCondition on XXZ"
            self.assertEqual(len(title_problems(title, RESULT, facts)), 1)

    def test_the_word_for_fails_does_not_state_holds(self):
        facts = {"proves": True, "verdicts": {"holds"}}
        title = "证明 ReshetikhinCondition 在 XXZ 上不成立"
        self.assertEqual(len(title_problems(title, RESULT, facts)), 1)
        # Nor does a verdict of the other kind in English.
        title = "Prove ReshetikhinCondition fails on XXZ"
        self.assertEqual(len(title_problems(title, RESULT, facts)), 1)

    def test_each_verdict_among_the_proved_targets_is_stated(self):
        facts = {"proves": True, "verdicts": {"holds", "fails"}}
        title = "Prove NoHigherLocalCharges holds on XXZ"
        self.assertEqual(len(title_problems(title, RESULT, facts)), 1)

    def test_a_verdict_is_asked_of_a_proof_only(self):
        facts = {"proves": False, "verdicts": {"holds"}}
        title = "Register ReshetikhinCondition on XXZ"
        self.assertEqual(title_problems(title, RESULT, facts), [])


class BodyTests(unittest.TestCase):
    def test_the_three_headings_with_text(self):
        self.assertEqual(body_problems(FILLED), [])
        english = "## Contribution\na\n## For reviewers\nb\n## Verification\nc"
        self.assertEqual(body_problems(english), [])

    def test_the_template_as_it_opens_is_not_a_description(self):
        self.assertEqual(
            len(body_problems(TEMPLATE.read_text(encoding="utf-8"))), len(SECTIONS)
        )

    def test_a_missing_or_an_empty_heading_is_named(self):
        (problem,) = body_problems("## 贡献内容\na\n## 请审核者核对\n\n## 验证依据\nc")
        self.assertIn("请审核者核对", problem)
        (problem,) = body_problems("## 贡献内容\na\n## 验证依据\nc")
        self.assertIn("For reviewers", problem)
        self.assertEqual(len(body_problems(None)), len(SECTIONS))

    def test_the_template_offers_each_heading_in_both_languages(self):
        headings = re.findall(
            r"^## (.*)$", TEMPLATE.read_text(encoding="utf-8"), re.MULTILINE
        )
        self.assertEqual(len(headings), len(SECTIONS))
        for heading, words in zip(headings, SECTIONS, strict=True):
            for word in words:
                self.assertIn(word, heading)


class SizeTests(unittest.TestCase):
    def test_many_files_draw_a_remark(self):
        few = {RESULT: ["a"] * check_pr.FILE_LIMIT}
        self.assertEqual(size_remarks(few, {}), [])
        self.assertEqual(
            len(size_remarks({RESULT: ["a"] * (check_pr.FILE_LIMIT + 1)}, {})), 1
        )

    def test_proofs_for_two_criteria_draw_a_remark(self):
        facts = {"criteria": {"ReshetikhinCondition", "NoHigherLocalCharges"}}
        self.assertEqual(len(size_remarks({}, facts)), 1)
        self.assertEqual(size_remarks({}, {"criteria": {"ReshetikhinCondition"}}), [])

    def test_a_remark_does_not_refuse(self):
        changes = [
            ("A", f"{LEAN}Results/XXZ/ReshetikhinCondition/L{n}.lean")
            for n in range(40)
        ]
        _, notes = check(
            "Prove ReshetikhinCondition holds on XXZ",
            FILLED,
            [],
            changes,
            {},
            TREE.__contains__,
        )
        self.assertEqual([level for level, _ in notes], ["warning"])


class RepositoryTests(unittest.TestCase):
    """The facts of a change, read from a repository with two commits."""

    TARGET = "XXZ_ReshetikhinCondition_periodic_xxx"
    COROLLARY = "XXZ_ParametrizedReshetikhinCondition_periodic_xxx"

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.git("init", "-q", "-b", "main")
        self.write(
            "tasks/registry/xxz.toml",
            self.task("ReshetikhinCondition", "xxx")
            + self.task("NoHigherLocalCharges", "xx"),
        )
        self.write("catalog/models/xxz.toml", 'id = "XXZ"\n')
        self.write("catalog/models/xxz.md", "# XXZ\n")
        self.commit()

    def git(self, *arguments):
        identity = ("-c", "user.name=test", "-c", "user.email=test@example.invalid")
        subprocess.run(
            ["git", *identity, *arguments],
            cwd=self.root,
            check=True,
            capture_output=True,
        )

    def write(self, path, text):
        file = self.root / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text, encoding="utf-8")

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "change")

    @staticmethod
    def task(criterion, condition, expectation="holds"):
        return (
            f'[[task]]\nmodel = "XXZ"\ncriterion = "{criterion}"\ncondition = "{condition}"\n'
            f'boundary = "periodic"\nexpectation = "{expectation}"\n\n'
        )

    def record(self, target, criterion, expectation):
        self.write(
            f"catalog/results/{target}.json",
            json.dumps(
                {
                    "target": target,
                    "model": "XXZ",
                    "criterion": criterion,
                    "expectation": expectation,
                }
            ),
        )

    def facts(self):
        self.commit()
        changes = check_pr.changed("HEAD^1", self.root)
        return changes, read_facts(changes, "HEAD^1", self.root)

    def test_a_registration_names_the_entries_it_adds(self):
        text = (self.root / "tasks/registry/xxz.toml").read_text()
        self.write(
            "tasks/registry/xxz.toml",
            text + self.task("HokkyoNonintegrability", "xx", "fails"),
        )
        changes, facts = self.facts()
        self.assertEqual(changes, [("M", "tasks/registry/xxz.toml")])
        self.assertEqual(facts["names"], {"XXZ", "HokkyoNonintegrability"})
        self.assertFalse(facts["proves"])
        self.assertEqual(facts["verdicts"], set())

    def test_a_correction_names_the_entry_it_alters(self):
        text = self.task("ReshetikhinCondition", "xxx") + self.task(
            "NoHigherLocalCharges", "xx", "fails"
        )
        self.write("tasks/registry/xxz.toml", text)
        _, facts = self.facts()
        self.assertEqual(facts["names"], {"XXZ", "NoHigherLocalCharges"})

    def test_a_proof_gives_the_verdict_of_its_target_and_not_of_a_corollary(self):
        self.write(
            f"{LEAN}Results/XXZ/ReshetikhinCondition/XXX.lean",
            "theorem t : True := trivial\n",
        )
        self.write(f"verifier/targets/{self.TARGET}.toml", 'proof = "t"\n')
        self.record(self.TARGET, "ReshetikhinCondition", "holds")
        # A relation carries the conclusion to another criterion, with a generated proof.
        self.record(
            self.COROLLARY, "ParametrizedReshetikhinCondition", "not_applicable"
        )
        changes, facts = self.facts()
        self.assertTrue(facts["proves"])
        self.assertEqual(facts["verdicts"], {"holds"})
        self.assertEqual(facts["criteria"], {"ReshetikhinCondition"})
        self.assertEqual(
            facts["names"],
            {"XXZ", "ReshetikhinCondition", "ParametrizedReshetikhinCondition"},
        )
        is_file = lambda path: (self.root / path).is_file()
        good = "Prove ReshetikhinCondition holds on XXZ (periodic, xxx)"
        self.assertEqual(check(good, FILLED, [], changes, facts, is_file), (RESULT, []))
        _, notes = check(
            "Prove the periodic XXX Reshetikhin condition",
            FILLED,
            [],
            changes,
            facts,
            is_file,
        )
        self.assertEqual([level for level, _ in notes], ["error", "error"])

    def test_a_covering_is_named_by_its_criteria_and_its_model(self):
        self.write(
            "catalog/knowledge/a_and_b_cover_xxz.toml",
            'id = "AAndBCoverXXZ"\n[relation]\nkind = "covers"\ncriteria = ["A", "B"]\n'
            '[relation.domain]\nmodel = "XXZ"\ncondition = "all"\n',
        )
        self.write("catalog/knowledge/a_and_b_cover_xxz.md", "# A and B cover XXZ\n")
        changes, facts = self.facts()
        self.assertEqual(
            facts["names"], {"a_and_b_cover_xxz", "AAndBCoverXXZ", "A", "B", "XXZ"}
        )
        title = "Register A and B cover XXZ (periodic)"
        self.assertEqual(check(title, FILLED, [], changes, facts), (RESULT, []))

    def test_a_relation_is_named_by_its_two_ends(self):
        self.write(
            "catalog/knowledge/a_implies_b.toml",
            'id = "AImpliesB"\n[relation]\nkind = "implies"\nfrom = "A"\nto = "B"\n',
        )
        _, facts = self.facts()
        self.assertEqual(facts["names"], {"a_implies_b", "AImpliesB", "A", "B"})

    def test_a_statement_is_named_by_its_page_its_identifier_or_its_lean_folder(self):
        self.write("catalog/models/xxz.md", "# XXZ\n\nA new subdomain.\n")
        self.write(
            f"{LEAN}Models/XXZ/Conditions.lean", "def staggeredField : Prop := True\n"
        )
        self.write("catalog/criteria/new_criterion.md", "# New\n")
        self.write("catalog/criteria/new_criterion.zh.md", "# 新\n")
        _, facts = self.facts()
        self.assertEqual(facts["names"], {"xxz", "XXZ", "new_criterion"})
        self.assertTrue(facts["specifies"])

    def test_a_change_to_an_existing_specification_does_not_specify(self):
        self.write("catalog/models/xxz.md", "# XXZ\n\nA new subdomain.\n")
        _, facts = self.facts()
        self.assertFalse(facts["specifies"])

    def test_a_statement_and_a_registration_together_are_refused(self):
        self.write("catalog/models/xxz.md", "# XXZ\n\nA new subdomain.\n")
        text = (self.root / "tasks/registry/xxz.toml").read_text()
        self.write(
            "tasks/registry/xxz.toml", text + self.task("HokkyoNonintegrability", "xx")
        )
        changes, facts = self.facts()
        found, notes = check("Revise XXZ", FILLED, [], changes, facts)
        self.assertIsNone(found)
        self.assertEqual([level for level, _ in notes], ["error"])


class WorkflowTests(unittest.TestCase):
    def setUp(self):
        self.text = WORKFLOW.read_text(encoding="utf-8")

    def test_a_new_title_a_new_label_and_a_new_commit_each_start_the_check(self):
        listed = re.search(r"^    types: \[(.*)\]$", self.text, re.MULTILINE)
        types = {name.strip() for name in listed.group(1).split(",")}
        self.assertLessEqual(
            {"opened", "edited", "reopened", "synchronize", "labeled", "unlabeled"},
            types,
        )

    def test_what_the_author_wrote_reaches_the_shell_as_data(self):
        # A title placed in a command by `${{ }}` would be run as part of the command.
        commands = re.findall(r"^\s+run: (.*)$", self.text, re.MULTILINE)
        self.assertTrue(commands)
        for command in commands:
            self.assertNotIn("${{", command)
        self.assertNotIn("run: |", self.text)
        for name, source in (
            ("PR_TITLE", "github.event.pull_request.title"),
            ("PR_BODY", "github.event.pull_request.body"),
            ("PR_LABELS", "toJSON(github.event.pull_request.labels.*.name)"),
        ):
            self.assertRegex(self.text, rf"{name}: \$\{{\{{ {re.escape(source)} \}}\}}")

    def test_the_check_reads_the_commit_that_the_merge_was_built_on(self):
        self.assertIn("fetch-depth: 2", self.text)
        self.assertIn("run: python3 tasks/check_pr.py --base HEAD^1", self.text)

    def test_the_workflow_writes_nothing(self):
        self.assertIn("permissions:\n  contents: read\n", self.text)
        self.assertNotIn("pull_request_target", self.text)


if __name__ == "__main__":
    unittest.main()
