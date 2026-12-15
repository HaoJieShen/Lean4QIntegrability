module

public import Lean4QIntegrability.Criteria.RegularTwoParameterRMatrix.Basic
public import Lean4QIntegrability.Criteria.ParametrizedReshetikhinCondition.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition

open ReshetikhinCondition (leftBond rightBond)
open ParametrizedReshetikhinCondition (LocalIdentity)

abbrev Two (d : ℕ) := Op (Fin d) (Fin 2)
abbrev Three (d : ℕ) := Op (Fin d) (Fin 3)

variable {d : ℕ}

private theorem scalar (i : Fin d) (C : Two d) (h : leftBond C = rightBond C) :
    ∃ c : ℂ, C = c • 1 := by
  have entry (a b x y : Fin d) : C ![a, b] ![x, y] =
      if a = x then C ![b, i] ![y, i] else 0 := by
    have e := congrArg (fun M : Three d => M ![a, b, i] ![x, y, i]) h
    have l : ∀ j : Fin 3, (∀ k : Fin 2, Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3) k ≠ j) →
        ![a, b, i] j = ![x, y, i] j := by
      intro j hj
      fin_cases j
      · exact absurd rfl (hj 0)
      · exact absurd rfl (hj 1)
      · rfl
    have r : (∀ j : Fin 3, (∀ k : Fin 2, Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3) k ≠ j) →
        ![a, b, i] j = ![x, y, i] j) ↔ a = x := by
      refine ⟨fun h => h 0 (by decide), fun h j hj => ?_⟩
      fin_cases j
      · exact h
      · exact absurd rfl (hj 0)
      · exact absurd rfl (hj 1)
    have co (u v w : Fin d) :
        ![u, v, w] ∘ Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3) = ![u, v] ∧
        ![u, v, w] ∘ Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3) = ![v, w] := by
      constructor <;> funext k <;> fin_cases k <;> rfl
    simp only [leftBond, rightBond, Op.embed_apply, r, (co _ _ _).1, (co _ _ _).2] at e
    rwa [ite_eq_left l] at e
  refine ⟨C ![i, i] ![i, i], ?_⟩
  ext s t
  have coord (x : Fin 2 → Fin d) : x = ![x 0, x 1] := by funext j; fin_cases j <;> rfl
  rw [Matrix.smul_apply, Matrix.one_apply, coord s, coord t, entry, entry (s 1)]
  simp [funext_iff, Fin.forall_fin_succ, smul_eq_mul, ite_and]

private theorem algebra {M : Type} [Ring M]
    (x y a b m n U V W Z c : M)
    (hu : U = a + x * x + c) (hv : V = b + y * y + c) (hy : Commute y c)
    (e : n + (b * (x + y) + b * (x + y)) + y * (U + (x * y + x * y) + V) +
        (W + (U * y + U * y) + x * V) =
        U * y + (x * V + x * V) + Z + ((U + (x * y + x * y) + V) * x +
          ((x + y) * a + (x + y) * a) + m)) :
    ⁅x + y, ⁅x, y⁆⁆ - (⁅x, a⁆ + ⁅x, b⁆ + ⁅y, a⁆) =
      (Z - n - (b * y + b * y) - y * b - y * y * y - (c * y + c * y) - y * c) -
      (W - m - (a * x + a * x) - x * a - x * x * x - (c * x + c * x) - x * c) := by
  subst U V
  rw [Ring.lie_def, Ring.lie_def, Ring.lie_def, Ring.lie_def, Ring.lie_def]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hy.eq] at e ⊢
  rw [← sub_eq_zero] at e ⊢
  refine Eq.trans ?_ e
  abel

/-- First and second derivatives of the Sutherland identity on the diagonal. -/
def Jets {M : Type} [Ring M] (x y a b m n U V W Z : M) : Prop :=
  b + y * (x + y) + (U + x * y) = x * y + V + ((x + y) * x + a) ∧
  n + (b * (x + y) + b * (x + y)) + y * (U + (x * y + x * y) + V) +
    (W + (U * y + U * y) + x * V) =
    U * y + (x * V + x * V) + Z + ((U + (x * y + x * y) + V) * x + ((x + y) * a + (x + y) * a) + m)

theorem identity_of_jets (i : Fin d) (A D E B T : Two d)
    (h : Jets (leftBond A) (rightBond A) (leftBond D) (rightBond D)
      (leftBond E) (rightBond E) (leftBond B) (rightBond B) (leftBond T) (rightBond T)) :
    ∃ K, LocalIdentity ((-Complex.I) • A) ((-Complex.I) • D) K := by
  let C := B - D - A * A
  have shared : leftBond C = rightBond C := by
    have e := h.1
    simp only [mul_add, add_mul] at e
    simp only [C, leftBond, rightBond, Op.embed_sub, Op.embed_mul]
    unfold leftBond rightBond at e
    rw [← sub_eq_zero] at e ⊢
    refine Eq.trans ?_ e
    abel
  obtain ⟨c, hc⟩ := scalar i C shared
  have hu : leftBond B = leftBond D + leftBond A * leftBond A + leftBond C := by
    simp only [C, leftBond, Op.embed_sub, Op.embed_mul]
    abel
  have hv : rightBond B = rightBond D + rightBond A * rightBond A + leftBond C := by
    rw [shared]
    simp only [C, rightBond, Op.embed_sub, Op.embed_mul]
    abel
  have hy : Commute (rightBond A) (leftBond C) := by
    rw [hc, leftBond, Op.embed_smul, Op.embed_one]
    exact (Commute.one_right _).smul_right _
  have eq := algebra _ _ _ _ _ _ _ _ _ _ _ hu hv hy h.2
  refine ⟨Complex.I • (T - E - (D * A + D * A) - A * D - A * A * A - (C * A + C * A) - A * C), ?_⟩
  rw [shared] at eq
  have hx : rightBond C * leftBond A = leftBond C * leftBond A := by rw [shared]
  have hx' : leftBond A * rightBond C = leftBond A * leftBond C := by rw [shared]
  rw [hx, hx'] at eq
  have scale (x y : Three d) (s t : ℂ) : ⁅s • x, t • y⁆ = (s * t) • ⁅x, y⁆ := by
    simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, mul_comm s t]
  unfold LocalIdentity
  simp only [leftBond, rightBond, Op.embed_smul, Op.embed_sub, Op.embed_add, Op.embed_mul,
    ← smul_sub, ← smul_add, scale, smul_smul, neg_mul, mul_neg,
    Complex.I_mul_I, neg_neg, mul_one]
  unfold leftBond rightBond at eq
  rw [← eq]
  module

end Lean4QIntegrability.Results.Relations.RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition
