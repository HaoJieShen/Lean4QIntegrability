# Submit a proof

English | [中文](README.zh.md)

The deliverable is a Lean proof of a generated proposition or of one of its lemmas, placed in `Lean4QIntegrability/Results/<Model>/<Criterion>/`. People and agents can both submit. Pick a target from “Propositions awaiting proof” on the [status page](../../STATUS.md).

## Claiming

A proposition can be merged before its proof. To claim it, state in the task issue the target name, the corresponding Git commit and the whole theorem or lemma you will take on. If there is no issue yet, use the **认领形式化或证明** (claim a formalization or proof) form. Registered proofs are listed in the [verification targets](../../verifier/targets/), and each verification record is a JSON file in `catalog/results/` named after its target.

## What to prove

The generator writes a `Claim` for `holds` and a `FailsClaim` for `fails`. Both share three obligations. [Public interface](../Core/Catalog/Basic.lean)

| Obligation | Meaning |
| --- | --- |
| `nonempty` | The parameter domain is nonempty |
| `applicable` | Every model in the parameter domain is in the scope of the criterion |
| `satisfies` | At each parameter, `holds` proves the condition of the criterion and `fails` proves its negation |

`not_applicable` generates a `NotApplicableClaim`, which has only two obligations: `nonempty`, and `outside`, which proves at each parameter that the model is outside the scope of the criterion. [Definition](../Core/Catalog/NotApplicable.lean)

When you prove `holds` or `fails`, finish `applicable` first. If it cannot be proved and its negation can, then at least one of the registry entry, the model specification, the scope of the criterion and the cited source is wrong. Do not go on to prove `satisfies`. First report it as described in the row “A result that disagrees with the literature or with a registered expectation or relation” under “Reviews and issue reports” in the [contributing guide](../../CONTRIBUTING.md#reviews-and-issue-reports), find the part that is wrong and correct it. Once you have confirmed that the criterion really does not apply, change the entry to `not_applicable` as described in the [expected-result guide](../../tasks/registry/README.md#the-criterion-does-not-apply).

You can prove the condition directly, or cite existing theorems in the knowledge base and existing proof tools in `Knowledge/`. Lemmas and tools that your proof uses go in this directory and are submitted with the proof. They do not go in `Core/` or in `Knowledge/`.

`Knowledge/` and the knowledge base grow only when someone decides to admit an entry. Scripts and agents do not add to them automatically. If you think a lemma is worth admitting, say so in the PR, and a maintainer decides. The `knowledge` job in CI blocks new declarations in `Knowledge/` that lack a maintainer’s approval. [Admission process](../Knowledge/README.md) · [Knowledge base](../../catalog/knowledge/README.md)

## Proofs of relations

A registered relation also has a generated proposition, listed in the “Relations” section of the [status page](../../STATUS.md#relations). Its proof is registered and verified like that of an expected result.

| Relation | Content of the proposition | Where the proof goes |
| --- | --- | --- |
| Specialization of models | `Model.Specializes`, with three obligations: the special subdomain is nonempty, the parameter map sends the special subdomain into the general subdomain, and the chain families at the two ends are equal on the special subdomain | `Lean4QIntegrability/Results/<Model>/Specializations.lean`, where the model is the one at the special end |
| Implication or exclusion of criteria | `Criterion.Implies` or `Criterion.Excludes`, one per boundary | `Lean4QIntegrability/Results/Relations/<id>/` |
| Cover of a subdomain of a model by criteria | `Criterion.Covers`, one per listed boundary, with two obligations: the subdomain is nonempty, and every chain family of the subdomain is in the scope of at least one of the criteria and satisfies it | `Lean4QIntegrability/Results/Relations/<id>/` |

A specialization whose two ends are the same model is proved with `Model.Specializes.of_subset` from the nonemptiness of the subdomain and the inclusion of subdomains.

For a conclusion that a relation derives from a final expected result and that needs nothing else, the generator writes both the proposition and the proof, so no proof is written by hand. Once both premises have registered proofs, it needs a verification record like a registered proof: “Proofs awaiting verification” on the status page gives the command, the PR that supplies the last premise includes the record, and without it the `core` job in CI fails. To use your own proof instead, register a `proof` for this target in `verifier/targets/`. It takes precedence over the generated one. [How relations carry conclusions](../../tasks/registry/relations/README.md)

## How to submit

- Submit Lean source that can be reviewed. A lemma that can be stated on its own can also have its own PR, and it also goes in this directory.
- Search scripts or certificate generators go in `solving/`, with instructions to reproduce them.
- The PR states the task, the entry theorem, the idea of the proof and how the work was divided among the participants. If you used an agent, you can note the part it was responsible for.
- `lake build` compiles every Lean file in this directory, so a new file needs no import in the root module `Lean4QIntegrability.lean`.
- For a complete registered task or relation, create `verifier/targets/<target>.toml`, named after the target, with the two lines `proof_module` and `proof` as below. Each target has its own file, so two submissions never edit the same file. The target proposition comes from the generator and is not restated here. The file holds these two lines and nothing else: `python3 tasks/generate.py --check` and the verifier both reject any other field. The same PR attaches the `catalog/results/<target>.json` written by the verifier. If a `proof` is registered without a verification record, the `core` job in CI fails. It also fails for a record with no registered proof behind it, and it replays every record that the PR adds or edits.

```toml
proof_module = "Lean4QIntegrability.Results.XXZ.ReshetikhinCondition.XXX"
proof = "Lean4QIntegrability.Results.XXZ.ReshetikhinCondition.periodicXXX"
```

## Checks before submitting

Replace `TARGET` with the actual name of the verification target. To set up the environment for the first time, see [local setup](../../docs/local_setup.md).

```sh
python3 tasks/generate.py --check
lake build --wfail
python3 verifier/check.py TARGET --self-test --receipt catalog/results/TARGET.json
python3 tasks/status.py
```

The verifier compares against an independently generated target proposition, checks the axioms and replays the proof in a separate process. It first confirms that the comparison target states the generated declaration itself, so that no imported module can change what the name refers to. With `--self-test` it also confirms that it rejects a placeholder proof, an unapproved axiom and a replaced proposition, and writes these three controls into the verification record. CI replays with the same option, and a record without the three controls must be generated again. [Verifier](../../verifier/check.py)

A contributor can also submit only an export of the Lean environment, without going through the repository source. Suppose `Submission.lean` contains a theorem named `submission` whose type is the generated declaration. The commands below compile it, export the theorem and the definitions it uses as NDJSON with `leanexport`, and hand the export to the same target.

```sh
work_dir=$(mktemp -d)
lake env lean -o "$work_dir/Submission.olean" Submission.lean
lake env lean --run verifier/Compare.lean targets > "$work_dir/constants"
LEAN_PATH="$work_dir" lake env xargs leanexport Submission -- \
  < "$work_dir/constants" > "$work_dir/submission.ndjson"
python3 verifier/check.py TARGET --submission-export "$work_dir/submission.ndjson" \
  --receipt "$work_dir/external.json"
```

## After the merge

A maintainer checks the target and the release version in the PR and replays the proof locally. To adjust the hypotheses or the content of a proposition, first have the affected specifications and propositions reviewed, then verify the new target. The JSON that passes verification goes in `catalog/results/`, and after the status page is regenerated the expected result is shown as verified.
