# Contributing to Lean4QIntegrability

English | [中文](CONTRIBUTING.zh.md)

Each kind of contribution has its own guide, kept in the directory it applies to. Find what you want to contribute in the table below. Start from the linked guide. It links the specifications, the glossary and the other pages that the contribution draws on. The guides in the table and the status page are available in English and Chinese. The review guides are in Chinese.

| I want to contribute | What to submit | Guide |
| --- | --- | --- |
| A model specification | A Markdown file in `catalog/models/` | [Submit a model specification](catalog/models/README.md) |
| A criterion specification | A Markdown file in `catalog/criteria/` | [Submit a criterion specification](catalog/criteria/README.md) |
| A Lean formalization of a model | Lean source and a TOML mapping alongside the model specification | [Formalize a model in Lean](Lean4QIntegrability/Models/README.md) |
| A Lean formalization of a criterion | Lean source and a TOML mapping alongside the criterion specification | [Formalize a criterion in Lean](Lean4QIntegrability/Criteria/README.md) |
| An expected result | A `[[task]]` entry in the task registry | [Submit an expected result](tasks/registry/README.md) |
| An exact specialization between models | A `[[specialization]]` entry in the task registry | [Submit a specialization between models](tasks/registry/specializations.md) |
| A relation between criteria (`implies`, `excludes`, `covers`) | A document in the knowledge base and a `[relation]` table in the TOML file beside it | [Relations between criteria](catalog/knowledge/README.md#relations-between-criteria) |
| A proof | Lean source that compiles and an entry in the verification targets | [Submit a proof](Lean4QIntegrability/Results/README.md) |

The witness or the argument behind an expected result is written in the `summary` of its entry. The [knowledge base](catalog/knowledge/README.md) collects theorems that stand on their own: lemmas, reusable witnesses and theorems outside these three kinds of relation. It gains an entry only when a maintainer decides to admit it, so propose one in an issue or in your PR.

The contributions form a pipeline, and a different person can take each step.

1. **Specify.** Each model and each criterion starts as a rigorous specification written in mathematical notation and prose.
2. **Formalize.** A contributor translates the specification into Lean.
3. **Register an expected result.** An expected result states that a model, under a given boundary condition and on a given parameter subdomain, satisfies a criterion or fails it. You can register it as a draft and finalize it once the model and the criterion both have complete specifications.
4. **Prove.** Once the result is final and the model, the subdomain and the criterion all have Lean formalizations, the [generator](tasks/generate.py) produces the Lean proposition. A contributor proves it and submits the proof for verification.

## Current status and next steps

The [status page](STATUS.md) is generated from the registries. It shows how far each model, criterion and expected result has progressed, and lists the work that is open at each step. Each list opens with a line that says what its items still need and links to the guide to follow. Each item shows how many expected results are waiting on it. To pick up a task, choose an item from one of the lists.

The status pages are committed so that they can be read on GitHub, but a contribution does not change them. After each merge into `main`, CI regenerates them and commits the result. An expected result carries its registry text in both languages, as the [bilingual documentation policy](docs/i18n/README.md#expected-result-fields) describes.

```sh
python3 tasks/status.py
python3 tasks/status.py --check
python3 tasks/status.py --json
```

Without a flag, or with `--check`, the script builds `STATUS.md`, `STATUS.zh.md` and the overview pages `INDEX.md` and `INDEX.zh.md` in `catalog/models/` and `catalog/criteria/` without writing them. It reports an error if they cannot be generated and lists the pages that the merge will update. `--diff` shows how they will change. With `--json`, it prints English status data. Use `--json --lang zh` for Chinese.

Leave these pages out of your change, so that two open pull requests never conflict over them. CI fails a change that touches them and prints the command that restores them. Only the CI run after the merge uses `--write`.

## General conventions

- When you draw on the literature, credit the original authors and cite the specific equation, theorem or section. Say which parts are original constructions, which are conjectures and which are results proved in the literature. List the authors in the “Sources and rationale” section of the model or criterion specification. Each cited work has one entry in the [literature library](catalog/references/README.md), and a citation names the entry by its key, such as `Chiba2024`. Add a new work to the library in the same PR that first cites it. Citing is recommended and not required.
- Write a contribution in either language. For Markdown pages in the bilingual scope, the same pull request (PR) supplies the other version. CI checks the pair and does not translate. Model and criterion specifications, their templates and guides, the theorem documents of the knowledge base, and this guide must exist in both languages before the PR is merged. Record each reviewed pair as the [bilingual documentation policy](docs/i18n/README.md) describes. An agent working in this repository follows [AGENTS.md](AGENTS.md).
- For a submission made through an issue form, a maintainer or volunteer can prepare the PR, linking the original issue and crediting the contributor.
- A new or revised complete model specification goes through a format check, two independent blind reconstructions and a check against its sources. In a blind reconstruction, a separate session that sees only the specification rebuilds the model as a program. The person running the review attaches a signed receipt to the PR, which records the inputs and the outcome of the review. The [model review guide](tasks/model_review/README.md) explains when a human decision is required. Reviewers leave subject-matter feedback on the same PR.
- A new or revised complete criterion specification goes through a format check, two independent blind reconstructions of its predicates and an unblinded review. The person running the review attaches a signed receipt to the PR. The review can pass automatically when the evidence is complete and consistent. The [criterion review guide](tasks/criterion_review/README.md) explains when a human decision is required.
- The `lean-review` CI check replays the signed review of every registered Lean formalization against its reviewed English specification: each registered boundary of each model and criterion, and each parameter subdomain that has a receipt. A pull request replays only the reviews whose files it changes, and every review is replayed again after the merge. A new Lean registration needs review coverage in the same PR: the directory of review settings and the signed receipts of every registered boundary. [Lean formalization review](tasks/lean_review/README.md)
- A PR that submits the Lean formalization of a model or a criterion leaves the shared review tools unchanged, including the files that a family of review targets shares. When a submission shows a defect in them, fix it in a separate PR with a regression test and merge that PR first, so that the receipts of the submission are issued by tools that its author did not change.

## Checks that need a signature

Some checks pass only once the PR holds a signed receipt or a signed approval. The private keys are held by the person running the review and by the domain reviewers, who are all maintainers at present. A contributor does not run the commands that issue a receipt or sign an approval.

| Contribution | Check that waits for a signature | Who signs |
| --- | --- | --- |
| An expected result, a draft of a model or criterion specification, a proof | None | No one |
| A specialization, a criterion relation without extra hypotheses | Usually none. `relations` waits when a proposition uses the definition of the relation, `Model.Specializes`, `Criterion.Implies`, `Criterion.Excludes` or `Criterion.Covers` (together with `Model.range`), for the first time | A maintainer approves the definition |
| A criterion relation with extra hypotheses | `relations` | A maintainer approves the hypothesis predicate |
| A complete model specification | `model-review` | The person running the review issues the receipt. A domain reviewer adds an approval when the review requires a human decision |
| A complete criterion specification | `criterion-review` | The same |
| The Lean formalization of a model or a criterion, with each boundary and each parameter subdomain | `lean-review` | The same |
| A declaration added to `Lean4QIntegrability/Knowledge/` | `knowledge` | A maintainer approves it |

To submit a contribution that needs a signature, open the PR as usual and say in its description which checks are waiting for one. Until then these checks and `merge-gate` fail, and the output of each check says what is missing. This is not an error in the submission. A maintainer runs the review and pushes the signed receipts and approvals to the branch of the PR, so keep the option “Allow edits by maintainers” on the PR page. A fork owned by an organization does not offer it. A maintainer then continues on a branch of the main repository, in a new PR that links the original one and credits the contributor.

On your first PR to this repository, CI starts after a maintainer approves the run.

Anyone can verify the existing signatures locally. The public keys that CI trusts are in [tasks/trusted_keys.toml](tasks/trusted_keys.toml), and `eval "$(python3 tasks/trusted_keys.py)"` loads them into the current shell. The commands in the review guides that check and replay receipts then run.

## Pull requests and merging

- Name the branch after the change, for example `register-xxz-zerofield-reshetikhin`. Write the title and the description of the PR in English or in Chinese, under the three headings of the [PR template](.github/pull_request_template.md), which is in Chinese: what the PR contributes, what reviewers should check, and the commands you ran with their results.
- CI runs on every PR. The `merge-gate` check passes once every other check has passed. A check that the change does not reach is skipped, and `merge-gate` counts it as passed.
- A maintainer merges the PR after `merge-gate` passes, with a merge commit. GitHub then deletes the branch, and CI regenerates the status pages.

## Lean code checks

Lean source must compile with zero warnings under `lake build --wfail`, the same command that CI runs. The rules live in [lakefile.toml](lakefile.toml): mathlib’s standard linters are enabled, with the file-header and 100-character line-length checks turned off for now. The same rules apply to code written by people and by agents.

- When fixing a warning, keep the theorem statement and its hypotheses unchanged. If a linter flags a redundant hypothesis, raise it in the PR so that reviewers can decide whether to change the statement.
- Don’t disable a linter rule to silence a warning. If an exception is necessary, use `set_option linter.<rule> false in` to limit it to a single declaration and give the reason on the line above.
- The files under `Lean4QIntegrability/Tasks/` are generated. Fix a warning there by changing the [generator](tasks/generate.py).
- Editing a verified proof, even without touching its statement, changes the `proof_sha256` in its receipt. Rerun the verifier and update the corresponding record in `catalog/results/`.

## Reviews and issue reports

| What you are reviewing or reporting | What to include |
| --- | --- |
| A specification | Identify the formula, parameter, boundary condition or quantifier that needs to change. Cite the passage in the source or give a counterexample. |
| Fidelity of a Lean formalization | Link the specification and the corresponding Lean declaration. Identify the condition that the formalization adds, omits or changes. |
| Implementation and verification | Give the commit, the target name, the shortest command that reproduces the issue, and the actual output. In the PR that fixes the issue, link the report and name the targets you re-verified. |
| A result that disagrees with the literature or with a registered expectation or relation | Link the registry entry and cite the passage in the source. Give the Lean statement you proved, or the smallest counterexample with its system size, boundary and parameters. If you can tell, say where the disagreement arises: the source, the specification, the Lean formalization or the registered scope. |

A disagreement of the last kind is a finding in its own right. It means that the source, the specification, the Lean formalization or the registered scope has a problem. Report it before you change the registry entry, so that the fix lands where the problem is. The PR that fixes it links the report.

To talk with other contributors or to share feedback on the project’s core workflow, join our [Discord server](https://discord.gg/MjvGh2Tsw) or email Yupeng Wang at `yupeng.wang [at] ista [dot] ac [dot] at`.
