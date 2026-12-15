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

The witness or the argument behind an expected result is written in the `summary` of its entry. The [knowledge base](catalog/knowledge/README.md) collects theorems that stand on their own: lemmas, reusable witnesses and theorems outside these four kinds of relation. It gains an entry only when a maintainer decides to admit it, so propose one in an issue or in your PR.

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

- A PR keeps to one lane. Its title opens with a verb of that lane and names what the change is about by its registered name. The two rules are in the subsections below, and the `pr-format` check of CI enforces them.
- Write the description in English or in Chinese. Keep the three headings of the [PR template](.github/pull_request_template.md) and write under each of them: what the PR contributes, what reviewers should check, and the commands you ran with their results.
- Name the branch after the change, in lowercase English with hyphens, for example `register-xxz-zerofield-reshetikhin`. The branch name is a convention that CI does not check.
- CI runs on every PR. `pr-format` runs on each commit and whenever the title, the description or a label changes. The `merge-gate` check passes once every other check has passed. A check that the change does not reach is skipped, and `merge-gate` counts it as passed.
- A maintainer merges the PR after `pr-format` and `merge-gate` pass, with a merge commit. GitHub then deletes the branch, and CI regenerates the status pages.

### One lane for each PR

A lane is defined by who has to accept the change. A PR that mixes lanes waits as a whole for the slowest of them, so a PR changes the files of one lane only. `pr-format` reads the lane from the changed paths.

| Lane | Changed files | Who accepts it |
| --- | --- | --- |
| Statement | The specifications in `catalog/models/` and `catalog/criteria/` with their Lean mappings, the on-site, boundary and terminology catalogs, `Lean4QIntegrability/Models/`, `Lean4QIntegrability/Criteria/`, and your own object directory in `tasks/lean_review/targets/` | A signed review |
| Result | The registrations in `tasks/registry/`, the relations in `catalog/knowledge/`, `Lean4QIntegrability/Results/`, `verifier/targets/`, and new verification records in `catalog/results/` | The Lean kernel and the verifier, with no signature |
| Infrastructure | Every other file: the programs in `tasks/` and `verifier/`, `.github/`, the guides and templates, and the files shared by a family of review objects | A maintainer reads the code |
| Shared Lean library | `Lean4QIntegrability/Core/` and `Lean4QIntegrability/Knowledge/` | A maintainer, in a PR of its own |

- **Files that follow the change have no lane.** These are the generated propositions under `Lean4QIntegrability/Tasks/`, the root module `Lean4QIntegrability.lean`, signed receipts and approvals, entries of the literature library, the list of theorems on the front page of the [knowledge base](catalog/knowledge/README.md), and existing verification records that are issued again.
- **Split a goal that spans two lanes into two PRs, one after the other.** For example, first add a subdomain to the model specification and to `Conditions.lean` (statement). After it is merged, register the expected results and submit the proofs (result). The same holds for a criterion relation with extra hypotheses: the hypothesis predicate lies in the directory of the criterion and is a statement.
- **A maintainer lets through a change that cannot be split.** An example is a new kind of relation, whose definition, tools and guides depend on one another. The maintainer sets the label `lane-exception` on the PR, and `pr-format` then reports the lanes as a remark.
- **Size within a lane.** A PR of results is about one criterion on one model, with any number of subdomains. A PR of statements is about one model or one criterion. When the targets with a hand-written proof in the PR belong to several criteria, or the PR changes more than 30 files, `pr-format` remarks on it and does not refuse the PR.

### Titles

```text
<Verb> <object> [<verdict>] on <Model> (<boundary>[, <subdomains>])
```

The parts are the verb, the object, the verdict, the model, the boundary and the subdomains. A Chinese title has the same parts in the order that is natural in Chinese.

| Lane | Verb | Used for |
| --- | --- | --- |
| Statement | `Specify` / `表述` | A new specification |
| Statement | `Formalize` / `形式化` | A new Lean formalization |
| Statement | `Revise` / `修订` | A change to an existing statement, including a new boundary or subdomain |
| Result | `Register` / `登记` | The registration of an expected result, a specialization or a relation, without a proof |
| Result | `Prove` / `证明` | A proof, with or without its registration |
| Result | `Correct` / `更正` | The correction of a registration that disagrees with the literature or with a proof |

- **A space follows the verb**, in a Chinese title too. A title for infrastructure or for the shared Lean library may open with any word, except one of these six verbs followed by a space.
- **Name the object as it is registered**: the ID of the model and of the criterion (such as `XXZ`, `NoHigherLocalCharges`), the boundary ID (such as `periodic`, `openFree`) and the subdomain ID (such as `zeroField`). Name up to two subdomains and give the number of more. Name both ends of a relation, with `implies`, `excludes`, `covers` or `specializes` between them. `pr-format` requires the title to contain at least one registered name that the change is about.
- **A proof states the registered verdict**: `holds` / `成立`, `fails` / `不成立`, `not applicable` / `不适用`. The verb is `Prove` whichever the verdict is. `pr-format` compares the title with the registration of the proved targets.
- **Form.** At most 110 characters, no full stop at the end, and no issue or PR number. Open unfinished work as a draft PR and do not put WIP in the title.

```text
Prove NoHigherLocalCharges fails on SpinHalfNearestNeighbor (openFree, 4 subdomains)
Register ReshetikhinCondition on XXZ (periodic, xx)
Revise SpinHalfNearestNeighbor: add subdomain xxzAxialField
证明 NoHigherLocalCharges 在 XXZ 上不成立（periodic，zeroField）
```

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
