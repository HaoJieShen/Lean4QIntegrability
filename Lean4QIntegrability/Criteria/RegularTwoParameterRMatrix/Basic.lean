module

public import Lean4QIntegrability.Criteria.GeneralizedReshetikhinCondition.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

namespace Lean4QIntegrability.RegularTwoParameterRMatrix

open ReshetikhinCondition (leftBond rightBond IsBondDensity)
open GeneralizedReshetikhinCondition (strictPart)
open scoped Matrix.Norms.Operator

variable {d : ℕ}

/-- The witness is stored in braid form C = P R, with the output sites exchanged. -/
abbrev Checked (d : ℕ) := ℂ × ℂ → Op (Fin d) (Fin 2)

/-- Remove the common reversal of the three output sites from the Yang–Baxter equation. -/
def Braid (C : Checked d) (u v w : ℂ) : Prop :=
  rightBond (C (u, v)) * leftBond (C (u, w)) * rightBond (C (v, w)) =
    leftBond (C (v, w)) * rightBond (C (u, w)) * leftBond (C (u, v))

/-- Differentiate in the first complex coordinate with the second held fixed. -/
noncomputable def density (C : Checked d) (t : ℝ) : Op (Fin d) (Fin 2) :=
  (-Complex.I) • deriv (fun u : ℂ => C (u, t)) (t : ℂ)

def Applicable (H : ChainFamily .periodic) : Prop :=
  ReshetikhinCondition.Applicable H ∧ ∀ h : 1 ∈ H.sizes, (H.hamiltonian 1 h).IsHermitian

def Satisfies (H : ChainFamily .periodic) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : Checked H.dim,
    AnalyticOnNhd ℂ C (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ) ∧
    (∀ z ∈ Metric.ball 0 ρ, C (z, z) = 1) ∧
    (∀ u ∈ Metric.ball 0 ρ, ∀ v ∈ Metric.ball 0 ρ, ∀ w ∈ Metric.ball 0 ρ, Braid C u v w) ∧
    (∀ t ∈ Set.Ioo (-ρ) ρ, (density C t).IsHermitian) ∧
    IsBondDensity H (density C 0) ∧ strictPart (density C 0) ≠ 0

def criterion : Criterion (ChainFamily .periodic) where
  applicable := Applicable
  property := Satisfies

end Lean4QIntegrability.RegularTwoParameterRMatrix
