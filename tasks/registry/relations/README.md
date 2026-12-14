# How relations carry conclusions

English | [中文](README.zh.md)

This page is for reviewers. It explains how a registered relation carries an expected result to another subdomain or another criterion, and how to judge a derived conclusion that differs from an existing entry. The status page lists the derived conclusions by the rules of this page and marks the rows that differ from an existing entry. [Lean definitions](../../../Lean4QIntegrability/Core/Catalog/Relation.lean)

The two kinds of relation are registered separately. Each guide explains how to fill one in.

| Relation | Where it is registered | Guide |
| --- | --- | --- |
| Exact specialization of models | A `[[specialization]]` in `tasks/registry/<model>.toml`, the registry file of the model at the special end | [Submit a specialization between models](../specializations.md) |
| Implication (`implies`), exclusion (`excludes`) and cover (`covers`) of criteria | A document in the knowledge base, plus a `[relation]` table in the TOML file beside it | [Relations between criteria](../../../catalog/knowledge/README.md#relations-between-criteria) |

Other relations are written only as theorems in the [knowledge base](../../../catalog/knowledge/README.md), for example unitary equivalence, duality, $H\to aH+b$, comparisons across boundaries, and general statements with a set of conditions at each end. Whether a criterion is invariant under such a transformation has to be proved case by case and cannot be used as an unconditional rule for carrying conclusions.

## After registration

Registration only records that someone asserts the relation. Once the Lean declarations needed at both ends are in place, the generator writes a proposition for it: a specialization is a `Model.Specializes`, an implication or exclusion is a `Criterion.Implies` or `Criterion.Excludes` on each boundary, and a cover is a `Criterion.Covers` on each boundary it lists. A relation counts as “verified” only when this proposition has a proof and a matching verification record. Registering the proof, running the verifier and the replay in CI follow the same requirements as for an expected result. [Submit a proof](../../../Lean4QIntegrability/Results/README.md)

| Relation | Proposition | Verification target | Where the proof goes |
| --- | --- | --- | --- |
| Specialization | `Tasks.Specializations.<Model>.<boundary>.<condition>_to_<GeneralModel>_<generalCondition>` | `<Model>_<boundary>_<condition>_specializes_<GeneralModel>_<generalCondition>` | `Lean4QIntegrability/Results/<Model>/Specializations.lean` |
| Criterion relation | `Tasks.Relations.<id>.<boundary>` | `<id>_<boundary>` | `Lean4QIntegrability/Results/Relations/<id>/` |

A relation can be merged before its proof. The status page then lists it under “Propositions awaiting proof”.

A conclusion derived from a relation is a corollary and needs no `[[task]]` of its own. For example, if `holds` is registered on a general subdomain and a specialization is registered, the `holds` on the special subdomain can be read off from the table in the next section. For a conclusion whose “What else is needed” in that table is “Nothing”, the generator writes the proposition when no entry is registered for it. Once the starting point and the relation both have registered proofs, the generator writes its proof with the corresponding transfer theorem, and running the verifier verifies it. From then on the corollary needs a verification record like a registered proof: the PR that supplies the last premise includes it, and without it the `core` job in CI fails and prints the command. CI replays this record like the others. A conclusion that still needs extra hypotheses or the scope gets no proposition. To prove it, register an expected result first. When an entry has already been registered by hand for the same combination, the status page compares it with the derived conclusion as described under “Judging conflicting conclusions”.

## Approval of definitions and hypothesis predicates

The generator assembles the proposition of a relation. The models, criteria and parameter domains it refers to each have their own Lean review. Two pieces of Lean text do not, and a maintainer approves them. [Checking script](../../check_relations.py)

| What is approved | What is compared | When it is approved again |
| --- | --- | --- |
| The definition of the relation itself: `Model.Specializes`, `Criterion.Implies`, `Criterion.Excludes` or `Criterion.Covers`, and `Model.range`, which states the domain of a cover | It agrees item by item with “What a specialization asserts” in the [specialization guide](../specializations.md) or with “Meaning” in the [knowledge base](../../../catalog/knowledge/README.md#relations-between-criteria). The meaning of a cover is in the section [“Covers”](../../../catalog/knowledge/README.md#covers) | The first time a proposition uses it, and after its digest in the [interface snapshot](../../../Lean4QIntegrability/Core/interface.json) changes |
| The hypothesis predicate of a criterion relation | It agrees item by item with the numbered hypotheses in the “Hypotheses” section of the knowledge document | Once per relation, and after the source file of the predicate changes |

The `relations` job in CI runs `python3 tasks/check_relations.py --check`. It fails when a generated proposition uses a definition or predicate without an approval, and lists the items awaiting approval. Contributors and agents do not run the approval command.

```sh
eval "$(python3 tasks/trusted_keys.py)"
python3 tasks/check_relations.py --approve --reviewer "$reviewer" --reason "$reason" --key "$human_signing_key"
python3 tasks/check_relations.py --check
```

Approvals are appended to `catalog/relation_reviews/approvals.json` and submitted with the PR. An approval signed with a key that CI does not trust is rejected and leaves no record.

The parameter map `map_lean` of a specialization between two models needs no approval. `Model.Specializes` gives the same transfer theorem for every map. With a wrong map the `family` field cannot be proved. With a different map that can also be proved, the `map` in the entry does not match it, which affects only the prose.

A conclusion carried along a relation is an ordinary `Claim`, `FailsClaim` or `NotApplicableClaim`, whose definitions were reviewed with the Lean reviews of the models and criteria. The proof of a corollary is checked by the kernel, so even a wrong definition of a relation cannot let a false conclusion pass verification. The approval guarantees that the statement “the relation is verified” means what the documents say.

## How conclusions are carried

`holds` and `fails` both require a nonempty subdomain and a model that is in the scope of the criterion at every parameter. `holds` asserts that the condition of the criterion holds on the whole domain, and `fails` asserts that it fails on the whole domain. `not_applicable` asserts that the model is outside the scope at every parameter, and it is carried only along specializations. To be carried as a proved conclusion, the relation, the starting point and the required hypotheses all need Lean proofs and the corresponding verification evidence.

| Existing conclusion | Relation | Derived conclusion | What else is needed |
| --- | --- | --- | --- |
| Any value on the general subdomain | Specialization | The same value on the special subdomain, for any criterion | Nothing |
| $A$ is `holds` | `A implies B` | $B$ is `holds` | Every parameter of the subdomain satisfies the extra hypotheses |
| $B$ is `fails` | `A implies B` | $A$ is `fails` | As above, and the model is in the scope of $A$ |
| $A$ is `holds` | `A excludes B` ($A,B$ can be swapped) | $B$ is `fails` | Every parameter of the subdomain satisfies the extra hypotheses and is in the scope of $B$ |

A specialization carries conclusions only from the general subdomain to the special subdomain. `covers` carries no conclusion yet. While the applicability of a criterion is still being checked, a conflict between expectations can be discussed as described in the next section.

## Judging conflicting conclusions

First align the two conclusions to the same model, boundary, nonempty subdomain and criterion. A conclusion on a larger subdomain can be narrowed to a smaller one along an exact specialization. Then check the required hypotheses and the scope against the table above, and finally compare the values and the evidence.

| Situation | Review verdict |
| --- | --- |
| There is no evidence that the subdomain is nonempty, or it is still unknown whether the required extra hypotheses or the scope cover the whole subdomain | **Hypotheses to be checked**. List the specific conditions that lack evidence. |
| A condition is known to hold only at some parameters, or to fail on the whole subdomain | This rule gives no conclusion on the whole domain. If all conditions hold on a smaller subdomain that is known to be nonempty, compare again on that subdomain. |
| Every required condition has supporting evidence, the derived value differs from the existing conclusion, and at least one piece of evidence has not yet passed Lean verification | **Conflict of expectations**. List the relation used, the conclusions at both ends, the evidence for the hypotheses and the links that still await verification. The evidence type of the expected result and the rationale written in the relation document both stay as they are. |
| The values contradict each other, and the relation, the starting point and the opposing conclusion, the required hypotheses and the nonemptiness of the subdomain are all covered by Lean verification evidence for the current proposition | **Proved contradiction**. List the chain of derivation and the verification records. First check whether the records really refer to the same version of the definitions, the boundary and the subdomain. |

For example, suppose $A$ and $B$ are both registered as `holds`. The two entries already assert that each criterion applies. If `A excludes B` also requires $h(H)$, look for evidence that $h$ holds on the subdomain. Without it, record “hypotheses to be checked”. With evidence on the whole domain but an exclusion that is only a conjecture, record “conflict of expectations”. With no extra hypotheses, check the evidence for the exclusion and for both `holds` entries directly.

## Lean correspondence

The table below shows the shape of the proposition for each of the four relations and the existing transfer theorems. [Definitions and transfer theorems](../../../Lean4QIntegrability/Core/Catalog/Relation.lean)

| Relation | Corresponding Lean proposition | Transfer theorem |
| --- | --- | --- |
| Specialization | `Model.Specializes M₁ M₂ D₁ D₂ φ` | `Claim.specialize` |
| `implies` | `Criterion.Implies A B hyp` | `Claim.imply` carries satisfaction forward, `FailsClaim.of_implies` carries failure backward |
| `excludes` | `Criterion.Excludes A B hyp` | `Claim.excludeOn` gives the `FailsClaim` on the target subdomain |
| `covers` | `Criterion.Covers [C₁, …, Cₙ] (Model.range M D)` | None yet |

A person only writes two kinds of Lean object, and then adds the declaration names to the entry:

| Field | When it is needed | Content |
| --- | --- | --- |
| `map_lean` | A specialization between two different models | The declaration of the parameter map, of type `M₁.Param → M₂.Param`, written as `{ module = "...", declaration = "..." }` |
| `[relation.hypotheses]` | A criterion relation with extra hypotheses | One predicate that combines all extra hypotheses, of type `System → Prop`, one line per boundary |

When formalizing, look up the Lean mapping of the model and boundary at each end. If one end has no declaration on this boundary yet, that end still awaits formalization. When both ends correspond to the same Lean model declaration, the identity map and `Model.Specializes.of_subset` give the specialization from the nonemptiness of the subdomain and the inclusion of subdomains. A criterion relation without extra hypotheses uses the always-true predicate.

`holds` generates a `Claim` and `fails` generates a `FailsClaim`. The latter keeps the scope and proves the negation of the condition at each parameter. Both can be restricted to the special case with `Claim.specialize`, and the derived proposition is verified by the same process. `not_applicable` generates a `NotApplicableClaim`, which is restricted to the special case with `NotApplicableClaim.specialize`.

## How far the scripts go

- **In place.** `python3 tasks/prepare.py` checks the fields of each `[[specialization]]` and the models, subdomains and boundaries it refers to. CI runs the same checks.
- **In place.** `python3 tasks/check_criteria.py` checks the TOML files beside the knowledge documents: the `id` matches the document, both endpoints of `[relation]` are in the criterion catalog, the table says whether there are extra hypotheses, and no relation is duplicated. For `covers` it checks the list of criteria and the model, subdomain and boundaries it refers to. CI runs the same command.
- **In place.** Once the declarations needed at both ends are in place (including boundaries, parameter maps or hypothesis predicates), `python3 tasks/generate.py` writes the relation proposition, and the “Relations” section of the status page lists the progress of each relation and the missing declarations. The proof of a relation is registered in the [directory of verification targets](../../../verifier/targets/), one file per target, and verified by the [verifier](../../../verifier/check.py), and the `core` job in CI replays the verification records.
- **In place.** “Conclusions derived from relations” on the status page computes the conclusions that each relation derives from final expected results, and reports “hypotheses to be checked” and “conflict of expectations”. For a conclusion that needs nothing else, the generator writes the proposition and the proof, which go through the same verification process.
- **In place.** `python3 tasks/check_relations.py --check` requires a maintainer approval for the relation definitions and hypothesis predicates that the propositions use.
- **Not in place.** Deriving conclusions along `covers`: when every other criterion fails or does not apply on a subdomain, the remaining one holds.
- **Not in place.** “Hypotheses to be checked” is judged from the entries alone. The status page does not check whether the extra hypotheses or the scope already have Lean proofs. A “proved contradiction” is established by a person who checks the verification records against the table above.
