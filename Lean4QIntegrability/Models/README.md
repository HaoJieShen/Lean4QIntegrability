# Submitting a Lean formalization of a model

English | [中文](README.zh.md)

Contribute a Lean formalization of one model. It consists of Lean definitions that express the model specification and a TOML mapping alongside that specification. Claim an item under “Models ready for formalization”, “Parameter subdomains awaiting formalization” or “Boundaries awaiting formalization” on the [status page](../../STATUS.md).

## What to write

**Model.** Under `Lean4QIntegrability/Models/<Model>/`, define the parameter type and the whole family of sizes, and bundle them as a `Model`. `Model System` has two fields: the parameter type `Param`, and `family : Param → System`, which maps each choice of parameters to the whole system. A chain with boundary `b` uses the system type `ChainFamily b`. It carries the on-site dimension `dim`, the set `sizes` of allowed positive chain lengths, and at each allowed $N$ a complex matrix on the $N$-site chain. A model and the criterion it is paired with must use the same `System` type. `Core/` holds the definitions that statements refer to and is maintained by the core developers. A model uses these definitions and does not add its own files there. [Shared interface](../Core/Catalog/Basic.lean) · [Chain family](../Core/Lattice/Family.lean)

**Files.** A model has two required files under `Lean4QIntegrability/Models/<Model>/`. `Basic.lean` holds the parameter type, the Hamiltonian, the family and the `Model` declaration of every boundary. `Conditions.lean` imports `Basic.lean` and holds every predicate registered under `[conditions]`, together with the relations between them, such as the inclusion of one subdomain in another. Submit both files even when no subdomain has a predicate yet. A PR that adds a subdomain then changes only `Conditions.lean` and the TOML, and its diff shows that the Hamiltonian is unchanged. Name the other files in the directory freely, for example the checks against the test cases. `python3 tasks/status.py` checks this layout and reports a registered declaration that sits in the wrong file.

**Root module.** `lake build` compiles only the modules that the root module `Lean4QIntegrability.lean` imports, directly or through other modules. A file that nothing imports is never compiled, and the build passes all the same. Add the line `public import Lean4QIntegrability.Models.<Model>.Conditions` to the root module, and one line for each other file of the directory that this module does not import. `python3 tasks/check_models.py` checks that the `module` of the TOML can be reached from the root module along `import` lines. It does not check the other files of the directory.

**Operators.** An operator on $N$ sites with on-site basis `B` has type `Op B (Fin N)`, and a `ChainFamily` takes `B = Fin dim`. `Op.site A j` places the on-site matrix `A` at site `j`, and `Op.embed` places an operator on several sites. `Chain.productSum b N w` sums a local term written as a product of on-site matrices over the positions that the boundary `b` allows, and is defined at every size. `Chain.translationSum` sums an operator on $m$ distinct sites and requires $m\le N$. For spin $1/2$, take the on-site matrices from `Pauli.matrix`. For spin $s$, the `Spin` namespace gives them on `Spin.Level q` with $q=2s$. [Operators](../Core/Lattice/Operator.lean) · [Chains and boundaries](../Core/Lattice/Chain.lean) · [Local spaces](../Core/Lattice/Locality.lean) · [Spin matrices](../Core/Spin/Basic.lean)

**Boundaries.** A model is formalized one boundary at a time, and each boundary has its own `Model` declaration. You can submit a formalization that covers only some of the boundaries. The others are listed under “Boundaries awaiting formalization” on the status page and can be claimed separately later. When the model specification gains a boundary, or when you add a boundary to an existing model, write a new declaration and add a row to the TOML. Do not modify the declarations of the existing boundaries or the definitions they depend on. The existing propositions, proofs and receipts then stay unchanged. So do the Lean reviews of the existing boundaries, provided the specification gains the new boundary only in the places that belong to it, as the [model guide](../../catalog/models/README.md) describes under “Text for one boundary”. The report of a boundary reads what the specification writes for that boundary and nothing written for another one alone. The shared text is read by the report of every boundary. The specification therefore puts the text, the derivations and the Lean correspondence that hold on one boundary into the subsection of that boundary from its first version, even when the model has a single boundary, and writes in the shared text only what holds on every boundary the model could be given. A boundary added later then adds only what belongs to it, and the existing reports read what they read before. The declarations of all boundaries share one parameter type, and the predicates under `[conditions]` apply to every boundary. The `System` type must match the boundary. A periodic chain uses `ChainFamily .periodic`, and a criterion on it defines locality through contiguous intervals that may wrap around the end of the chain. An open chain with free ends has different contiguous intervals and uses `ChainFamily .openFree`. The model declaration of an open chain therefore cannot be paired with the criterion declaration of a periodic chain, because the types differ.

**The boundary as a parameter.** When the formula is the same on every boundary, write the Hamiltonian and the family with the boundary as a parameter from the first submission, even when you register only one boundary. `Chain.productSum b` exists for this purpose. It places the local term at the positions that the boundary `b` allows. Each registered boundary then has its own named declaration of type `Model (ChainFamily .<boundary>)`, such as `periodic` below. Adding a boundary later adds one such declaration and changes no existing definition, so no existing report expires.

```lean
noncomputable def hamiltonian (b : Boundary) (p : Parameters) (N : ℕ) : Op (Fin 2) (Fin N) :=
  (-(p.J : ℂ)) • Chain.productSum b N ![Pauli.matrix .Z, Pauli.matrix .Z]

noncomputable def family (b : Boundary) (p : Parameters) : ChainFamily b where
  dim := 2
  sizes := {N | 1 ≤ N}
  positive := fun _ h => h
  hamiltonian := fun N _ => hamiltonian b p N

noncomputable def periodic : Model (ChainFamily .periodic) where
  Param := Parameters
  family := family .periodic
```

When an existing definition fixes its boundary, for example a `hamiltonian` that writes `.periodic`, a boundary added later gets definitions of its own. Rewriting the existing definition with the boundary as a parameter to merge the two is a change to the existing boundary, and its report must be issued again. When the allowed sizes or the formula differ between boundaries, each boundary has its own family or Hamiltonian. Indent every line of the body of a definition, as Lean style already does. The review confines a mutation to one definition, which ends at the next non-blank line that starts in the first column.

**Parameter subdomains.** Write each named subdomain used by an expected result as a predicate `Param → Prop` in `Conditions.lean`. Its name matches the subdomain ID in the model specification and the `condition` of the expected result. You can also submit a single subdomain on its own.

**Subdomains that restrict the chain length.** A predicate has the type `Param → Prop` and restricts the parameters alone. When the row of a subdomain also restricts the chain length, for example to even $N$, the predicate cannot express this. Write the predicate as usual, with the sizes it speaks of as hypotheses inside it. Then add to `Conditions.lean` a size set of type `Set ℕ` that contains exactly the chain lengths the row admits. It need not repeat that a chain length is positive or that the model allows it.

```lean
def evenField (p : Parameters) : Prop :=
  ∃ a : ℝ, a ≠ 0 ∧ ∀ N, 0 < N → Even N → ∀ j : Fin N, p.h N j = (-1) ^ j.val * a

def evenFieldSizes : Set ℕ :=
  {N | Even N}
```

Register the predicate under `[conditions]` and the size set under `[sizes]` with the same subdomain ID. Expected results and specializations on this subdomain are then stated on `Model.restrictSizes M S`, where `M` is the registered declaration of the boundary and `S` is this size set: the chain family of each boundary keeps the sizes that lie in the set, with the same Hamiltonian. Do not write a `Model` declaration of its own for such a subdomain. One size set serves every boundary of the model. In the specification, state the restriction in the “Exact condition” cell of the subdomain row, and describe the size set under `### Parameter subdomains` in a paragraph that names the subdomain. The paragraph says what the set is and which chain lengths the propositions on the subdomain cover, and not how they are stated. The session that reviews the subdomain sees the predicate, the size set and their dependencies alone, so a sentence about `Model.restrictSizes` or the restricted family cannot be confirmed there and goes to a domain reviewer. The receipt of the subdomain reviews the size set, see “参数域用例” in the [Lean formalization review](../../tasks/lean_review/README.md).

**Subdomains stated on the operators.** The row of a subdomain is a condition on the parameters. The session that reviews its predicate reads the row and the “Parameters and subdomains” section alone, and writes the row as a Lean term from the fields of `Parameters`, logic and arithmetic. A row that is stated with what the “Hamiltonian” section defines cannot be written from that material, for example a row that asks for a projector commuting with the single-site potential. For such a subdomain, add a `[sections]` table to the mapping, with the subdomain ID as the key.

```toml
[conditions]
commonProjector = "DemoChain.commonProjector"

[sections]
commonProjector = ["Hamiltonian"]
```

The review of this subdomain then also reads the text of the “Hamiltonian” section that every boundary shares, and the catalog entries this text cites. The boundary subsections and the settings rows “Boundary” and “Allowed sizes” are left out. The session may use the `Core/` declarations behind the predicate and the matrix algebra of Mathlib. It does not see the declarations of the model and writes each operator out from the specification, so the predicate may use any helper definition of the model. The receipt binds what the session read. A change to the shared text of the “Hamiltonian” section therefore expires it, and a change within a boundary subsection does not. Register the section only for a row that needs it. `"Hamiltonian"` is the only section that can be registered. See “借算符陈述的子域” in the [Lean formalization review](../../tasks/lean_review/README.md).

**Common lemmas.** The scope of a criterion usually places requirements on self-adjointness and on the interaction range. Prove these as theorems about the model, so that every later expected result can cite them directly. Keep the lemmas that these proofs need beside the model. A lemma that several models share can be proposed for `Knowledge/`. Say so in the PR. The `knowledge` CI check fails until a maintainer signs an approval of the new declarations. [Adding to Knowledge](../Knowledge/README.md)

**Check against the specification.** Use the “Test cases” of the model specification to check the signs, normalization and boundary counting of the Lean formalization.

## Registration

Add a TOML file with the same name beside the model specification, for example `catalog/models/mixed_field_ising.toml`.

```toml
id = "MixedFieldIsing"
module = "Lean4QIntegrability.Models.MixedFieldIsing.Conditions"
description = "Spin-1/2 chain with ZZ coupling J, transverse field g and longitudinal field h."

[boundaries]
periodic = "MixedFieldIsing.periodic"
openFree = "MixedFieldIsing.openFree"

[conditions]
nonzeroCouplings = "MixedFieldIsing.nonzeroCouplings"
```

`module` is always `Lean4QIntegrability.Models.<Model>.Conditions`. Importing it makes the model declaration of every boundary and all subdomain predicates visible. `[boundaries]` maps each boundary ID in the model’s settings table to the Lean declaration that formalizes this boundary. Each formalized boundary takes one row, and a boundary without a row counts as awaiting formalization. For an expected result registered on a boundary, the proposition is generated only once the model and the criterion have both registered a declaration for this boundary. `[conditions]` maps subdomain names to Lean predicates. `[sizes]` is only for subdomains that restrict the chain length. It maps the subdomain name to its size set, and each of its keys has to appear in `[conditions]`.

Then add a “Lean correspondence” section at the end of the model specification. Link the Lean files and explain the key notation. Begin the section with what holds on every boundary, such as the parameter type and a `hamiltonian b p N` that takes the boundary as a parameter. Put what holds on one boundary into the subsection of that boundary within this section, such as `` ### Boundary `periodic` ``. The sentence that names the registered declaration of a boundary goes into its subsection as well, for example “The boundary `periodic` is formalized by the declaration `MixedFieldIsing.periodic`.” Before any reviewing session starts, the Lean review checks the shared text and fails when it contains a boundary ID or a registered declaration in code format. The [model guide](../../catalog/models/README.md) gives the rule and its exceptions under “Text for one boundary”. Before a report is issued you can run `python3 tasks/review_lean.py sections --base origin/main`, which applies the same check and lists the newly registered boundaries. The registered `sizes` are the model's allowed sizes and must equal “Allowed sizes” in the settings table of the specification. A helper definition may be defined for every natural number, for example `hamiltonian p N` gives the zero operator on the empty chain. Such values are outside the registered model and need no note here.

Put everything this section says about subdomain predicates at its end, under the heading `### Parameter subdomains`, which the Chinese version writes as `### 参数子域`. Give each subdomain its own paragraph or table row and name the subdomain there by its ID in code formatting. A statement that relates two subdomains, such as an inclusion, names both. The review of a subdomain reads the row of this subdomain in the subdomain table together with the statements that name it. The review of a boundary reads the rest of the specification. A PR that adds or changes one subdomain therefore needs the review of this subdomain alone, and the reviews of the boundaries stay valid.

## Checks before submission

```sh
lake build --wfail
python3 tasks/check_models.py
python3 tasks/generate.py
python3 tasks/status.py
python3 tasks/review_lean.py check --base origin/main
```

Commit the Lean source, the TOML and the files under `Lean4QIntegrability/Tasks/` that the generator updates together. Leave out the status pages, which CI regenerates after the merge. To set up the environment for the first time, see [local setup](../../docs/local_setup.md).

## Review before the merge

The last command replays the Lean formalization review. CI runs it as the `lean-review` check, and the PR is merged only when it passes. The [Lean formalization review](../../tasks/lean_review/README.md) shows how to set the public keys that it needs. The command passes when the PR contains the following for each boundary in `[boundaries]`.

- A directory of review settings for the model under `tasks/lean_review/targets/`. The `target.py` at its top holds the tables that every boundary shares. Each boundary, including the first, has its own check file `Checks.lean`, `proof_plan.json` and `target.py` in `boundaries/<boundary>/`. When the boundaries share one Hamiltonian definition, its mutations are written once, in the shared `target.py`. Each report binds the shared `target.py` and the directory of its own boundary, and no directory of another boundary. Adding a boundary, or issuing the report of one boundary again, therefore leaves the reports of the other boundaries valid. A change to the shared `target.py` expires the report of every boundary, so leave it unchanged when you add a boundary and write the mutations of the new boundary in the `target.py` of its directory. The section “对象目录” of the Lean formalization review describes each table.
- Signed receipts under `catalog/lean_reviews/<target>/<boundary>/` that replay, where `<target>` is the name of the directory of review settings. The person running the review issues them with `python3 tasks/review_lean.py run`.
- The signed approval of a domain reviewer, when the verdict of the report requires one.
- A receipt of its own for each registered subdomain predicate, issued with `--condition`.

The directory of review settings holds data and proofs. It contains no text addressed to a reviewing session, and it cannot settle a finding of the review. A submission also leaves the shared review tools unchanged, including the files that a family of targets shares. When the review of a new model shows a defect in them, fix it in a separate PR with a regression test and merge that PR first.

When a model already has receipts, a PR issues them again if it changes the registered declaration, a definition that the declaration depends on, or a section of the specification that triggers the Lean review.

## After the merge

Once the model, the subdomain and the criterion that a final expected result needs all have Lean formalizations, the generator writes its proposition and the status page lists it under “Propositions awaiting proof”. [Submit a proof](../Results/README.md)
