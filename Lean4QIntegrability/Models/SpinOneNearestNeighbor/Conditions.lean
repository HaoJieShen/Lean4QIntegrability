module

public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Basic

@[expose] public section

namespace Lean4QIntegrability.SpinOneNearestNeighbor

/-- A symmetric bilinear coupling of rank zero vanishes on every pair of generators. -/
def freeSpins (p : Parameters) : Prop := p.K = 0

/-- The axis has three dipole coordinates, extended by zero on the quadrupoles. -/
noncomputable def axis (n : Fin 8 → ℝ) : Spin.Mat 2 :=
  ∑ a, (n a : ℂ) • generator a

/-- A signed rank-one exchange with a nontrivial orthogonal projector preserved by
both its spin component and the one-site potential. -/
def rankOneCommonProjector (p : Parameters) : Prop :=
  ∃ (c : ℝ) (n : Fin 8 → ℝ), c ≠ 0 ∧ (∀ a, 3 ≤ a.val → n a = 0) ∧
    (∑ a, n a ^ 2) = 1 ∧ (∀ a b, p.K a b = c * n a * n b) ∧
    ∃ P : Spin.Mat 2, P.IsHermitian ∧ P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      Commute P (axis n) ∧ Commute P (potential p)

end Lean4QIntegrability.SpinOneNearestNeighbor
