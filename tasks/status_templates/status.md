# Current status

English | [中文](STATUS.zh.md)

**To read the results that the repository holds, open the [results site](https://rainshed.github.io/Lean4QIntegrability/).** It has one table per model and shows the Hamiltonian and the parameter values of each subdomain and the condition of each criterion. This page tracks progress and lists the work that is open.

After each merge, CI runs `python3 tasks/status.py --write` to generate this page from `catalog/`, `tasks/registry/`, `verifier/targets/` and `catalog/results/`. The [contributing guide](CONTRIBUTING.md) explains the stages.

## Overview

{overview}

An expected result has a complete statement once its registration is final, its model and criterion have full specifications, its boundary and subdomain are defined, and its evidence is recorded. It is formalized once the model and the criterion have Lean declarations for its boundary, the subdomain has a Lean predicate, and the proposition has been generated.

Models and criteria are formalized one boundary at a time. A model counts as formalized once at least one of its boundaries has a Lean declaration. The column “Lean declaration by boundary” in the model and criterion tables shows the progress on each boundary. Boundaries still missing a declaration on an entry that already has a Lean formalization are listed under “Boundaries awaiting formalization”.

## Open work

{nothing_open}### Models needing a rigorous specification

These models have a name, an outline or a draft specification. Complete the mathematical statement so that a reader can check it before formalization. [Model guide](catalog/models/README.md)

{named_models}

### Criteria needing a rigorous specification

These criteria have a name, an outline or a draft specification. Complete the mathematical statement so that a reader can check it before formalization. [Criterion guide](catalog/criteria/README.md)

{named_criteria}

### Models ready for formalization

These models have complete specifications and await Lean declarations. [Submit a Lean model](Lean4QIntegrability/Models/README.md)

{proposed_models}

### Criteria ready for formalization

These criteria have complete specifications and await Lean declarations. [Submit a Lean criterion](Lean4QIntegrability/Criteria/README.md)

{proposed_criteria}

### Draft expected results

Complete the listed items, then remove `draft = true` from the registration. [Expected-result guide](tasks/registry/README.md)

{drafts}

### Parameter subdomains awaiting formalization

The model has a Lean declaration, but the parameter subdomain still needs a Lean predicate. Register the predicate under `[conditions]` in the model TOML so the proposition can be generated once its other requirements are met. [Submit a Lean model](Lean4QIntegrability/Models/README.md)

{domains}

### Boundaries awaiting formalization

The model or criterion has a Lean formalization that covers only some of its boundaries. Write a Lean declaration for a listed boundary and register it under `[boundaries]` in the TOML so the propositions on that boundary can be generated. Adding a boundary leaves the declarations, propositions and receipts of the other boundaries unchanged. [Submit a Lean model](Lean4QIntegrability/Models/README.md) · [Submit a Lean criterion](Lean4QIntegrability/Criteria/README.md)

{boundaries}

### Propositions awaiting proof

These Lean propositions have been generated and await proofs. They include the propositions of relations and of corollaries. [Submit a proof](Lean4QIntegrability/Results/README.md)

{statements}

### Proofs awaiting verification

These proofs are registered. Run the listed command to generate a verification receipt. [Submit a proof](Lean4QIntegrability/Results/README.md)

{proofs}

{problems}## Models

{models}

## Criteria

A criterion specifies its scope and condition. Its label records whether the literature calls a model satisfying it integrable or nonintegrable. The label is for readers. Calling a model integrable (or nonintegrable) in the sense of a criterion means that it lies in the scope, satisfies the condition and the criterion carries that label.

### Labeled integrable

{integrable}

### Labeled nonintegrable

{nonintegrable}

## Expected results

<a id="预期结果"></a>

Every expectation requires a nonempty parameter domain. `holds` and `fails` also require the criterion to be applicable throughout: for every parameter choice, `holds` asserts that the condition holds and `fails` asserts that it fails. `not_applicable` asserts that the criterion is applicable at no parameter choice, so its condition is neither claimed nor refuted. Only verified rows can be reused as proved conclusions.

Registration records whether the statement is final, independently of proof progress. A final entry has complete model and criterion specifications and draws its boundary and subdomain from the model. A draft lists outstanding items under Progress. A proposed subdomain still needs to be added to the model. Conjectures can also have final registrations.

The [results site](https://rainshed.github.io/Lean4QIntegrability/) shows these rows as one table per model, with the Hamiltonian of each subdomain and the condition of each criterion.

{claims}

## Relations

Each registered relation has a Lean proposition of its own, proved and verified like an expected result. A specialization of models states `Model.Specializes`. An implication or exclusion of criteria states one `Criterion.Implies` or `Criterion.Excludes` per boundary. A cover of a subdomain by criteria states one `Criterion.Covers` on each boundary it lists. [Model specialization guide](tasks/registry/specializations.md) · [Criterion relations](catalog/knowledge/README.md#relations-between-criteria)

### Model specializations

{specializations}

### Criterion relations

{criterion_relations}

### Conclusions carried by relations

Each row is a conclusion that a registered relation carries from a final expected result. A conclusion that needs nothing else is a corollary: when no expected result is registered for the same proposition, the proposition is generated, and once both premises have registered proofs the generator writes its proof, which needs a verification receipt like a registered proof. A conclusion that needs something else states no proposition. [How relations carry conclusions](tasks/registry/relations/README.md)

{derived}

## Auxiliary theorems

These proof steps can be verified independently. The [knowledge catalog](catalog/knowledge/README.md) records lemma scopes, individual witnesses and model applications.

{lemmas}
