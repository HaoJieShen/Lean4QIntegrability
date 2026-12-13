module

public import Lean4QIntegrability.Core.Catalog.Basic
public import Lean4QIntegrability.Core.Catalog.NotApplicable

@[expose] public section

namespace Lean4QIntegrability

variable {S : Type}

/-- Exact specialization of models. On the region `P`, the system of `M` at `θ`
is the system of `M'` at `φ θ`, and `φ` sends `P` into `P'`. Like `Claim`, it
includes non-vacuity of the special region. -/
structure Model.Specializes (M M' : Model S) (P : M.Param → Prop)
    (P' : M'.Param → Prop) (φ : M.Param → M'.Param) : Prop where
  nonempty : ∃ θ, P θ
  maps : ∀ θ, P θ → P' (φ θ)
  family : ∀ θ, P θ → M.family θ = M'.family (φ θ)

/-- Inside one model, a nonempty smaller region specializes a larger one. -/
theorem Model.Specializes.of_subset {M : Model S} {P R : M.Param → Prop}
    (inhabitedRegion : ∃ θ, R θ) (subset : ∀ θ, R θ → P θ) :
    M.Specializes M R P id :=
  ⟨inhabitedRegion, subset, fun _ _ => rfl⟩

/-- A result on the general side holds on the special side, for every criterion. -/
theorem Claim.specialize {M M' : Model S} {C : Criterion S} {P P' φ}
    (result : Claim M' C P') (relation : M.Specializes M' P P' φ) : Claim M C P where
  nonempty := relation.nonempty
  applicable θ h := by
    rw [relation.family θ h]
    exact result.applicable _ (relation.maps θ h)
  satisfies θ h := by
    rw [relation.family θ h]
    exact result.satisfies _ (relation.maps θ h)

/-- A criterion that applies nowhere on the general side applies nowhere on the special side. -/
theorem NotApplicableClaim.specialize {M M' : Model S} {C : Criterion S} {P P' φ}
    (result : NotApplicableClaim M' C P') (relation : M.Specializes M' P P' φ) :
    NotApplicableClaim M C P where
  nonempty := relation.nonempty
  outside θ h := by
    rw [relation.family θ h]
    exact result.outside _ (relation.maps θ h)

/-- Under the extra hypotheses `hyp`, a system in the scope of `A` that satisfies
`A` is in the scope of `B` and satisfies `B`. -/
def Criterion.Implies (A B : Criterion S) (hyp : S → Prop) : Prop :=
  ∀ H, hyp H → A.applicable H → A.property H → B.applicable H ∧ B.property H

/-- Under the extra hypotheses `hyp`, no system in the scope of both criteria
satisfies both. -/
def Criterion.Excludes (A B : Criterion S) (hyp : S → Prop) : Prop :=
  ∀ H, hyp H → A.applicable H → B.applicable H → A.property H → ¬ B.property H

/-- The systems of a model on the region `P` of its parameters. -/
def Model.range (M : Model S) (P : M.Param → Prop) : S → Prop :=
  fun H => ∃ θ, P θ ∧ M.family θ = H

/-- Every system of `domain` is in the scope of at least one of the criteria and
satisfies it. A criterion whose scope does not contain the system does not count.
Like `Claim`, it includes non-vacuity of the domain. -/
structure Criterion.Covers (criteria : List (Criterion S)) (domain : S → Prop) : Prop where
  nonempty : ∃ H, domain H
  covered : ∀ H, domain H → ∃ C ∈ criteria, C.applicable H ∧ C.property H

theorem Criterion.Excludes.symm {A B : Criterion S} {hyp}
    (relation : A.Excludes B hyp) : B.Excludes A hyp :=
  fun H h hB hA pB pA => relation H h hA hB pA pB

/-- A result for `A` gives the result for `B` once the extra hypotheses hold on
the whole region. -/
theorem Claim.imply {M : Model S} {A B : Criterion S} {P hyp}
    (result : Claim M A P) (relation : A.Implies B hyp)
    (holds : ∀ θ, P θ → hyp (M.family θ)) : Claim M B P where
  nonempty := result.nonempty
  applicable θ h :=
    (relation _ (holds θ h) (result.applicable θ h) (result.satisfies θ h)).1
  satisfies θ h :=
    (relation _ (holds θ h) (result.applicable θ h) (result.satisfies θ h)).2

/-- A result for `A` refutes the condition of `B` at every parameter of the
region where `B` applies. -/
theorem Claim.exclude {M : Model S} {A B : Criterion S} {P hyp}
    (result : Claim M A P) (relation : A.Excludes B hyp)
    (holds : ∀ θ, P θ → hyp (M.family θ)) {θ} (h : P θ)
    (scope : B.applicable (M.family θ)) : ¬ B.property (M.family θ) :=
  relation _ (holds θ h) (result.applicable θ h) scope (result.satisfies θ h)

/-- Exclusion yields a failure claim when the second criterion applies on the whole region. -/
theorem Claim.excludeOn {M : Model S} {A B : Criterion S} {P hyp}
    (result : Claim M A P) (relation : A.Excludes B hyp)
    (holds : ∀ θ, P θ → hyp (M.family θ))
    (scope : ∀ θ, P θ → B.applicable (M.family θ)) : FailsClaim M B P :=
  ⟨result.nonempty, scope, fun θ h => result.exclude relation holds h (scope θ h)⟩

/-- If the consequent fails, the antecedent fails wherever its scope and the hypotheses hold. -/
theorem FailsClaim.of_implies {M : Model S} {A B : Criterion S} {P hyp}
    (result : FailsClaim M B P) (relation : A.Implies B hyp)
    (holds : ∀ θ, P θ → hyp (M.family θ))
    (scope : ∀ θ, P θ → A.applicable (M.family θ)) : FailsClaim M A P :=
  ⟨result.nonempty, scope, fun θ h hA =>
    result.satisfies θ h (relation _ (holds θ h) (scope θ h) hA).2⟩

end Lean4QIntegrability
