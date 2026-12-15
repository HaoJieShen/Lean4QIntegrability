module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition
import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Uniaxial
import Lean4QIntegrability.Results.Relations.ReshetikhinConditionImpliesParametrizedReshetikhinCondition.Periodic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial.Bonds
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial.Torque
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.Field
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField.Field
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily.Common
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Proof of `ParametrizedReshetikhinCondition` on the three periodic axial full-rank
`SpinHalfNearestNeighbor` subdomains (`xxx`, `xxzAxialField`, and `chiralFullRankAxial`).

Whenever the zero-field exchange density `u` satisfies the static Reshetikhin identity with
two-site witness `K₀` and the uniform field `F = b · σ` commutes with both `u` and `K₀` via
`F ⊗ I + I ⊗ F`, the smooth Hermitian gauge-twisted curve
`h(t) = (W(t) ⊗ I) u (W(-t) ⊗ I) + F ⊗ I` with `W(t) = exp(i t F)` satisfies the parametrized
Reshetikhin identity for all `t ∈ ℝ` with witness `K(t) = (W(t) ⊗ I) K₀ (W(-t) ⊗ I)`. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity LocalIdentity leftBond rightBond)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily
  (axisMatrix axisMatrix_isHermitian fieldBondDensity fieldBondDensity_isBondDensity
    leftBond_tensor rightBond_tensor)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField
  (exchange couplings bondDensity_eq cross exchange_localIdentity couplings_isSymm)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField
  (zeeman fieldVector firstSite secondSite torque commute_zeeman_exchange)
open Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField
  (commute_embed_of_disjoint embed_lie)
open scoped ContDiff Matrix.Norms.Elementwise

/-! ### Smoothness and derivative of the real-coefficient trigonometric curve -/

section CurveCalculus

private noncomputable def realCurve {E : Type*} [AddCommGroup E] [Module ℝ E]
    (r : ℝ) (A B C D : E) (t : ℝ) : E :=
  (Real.cos (t * r) ^ 2) • A +
  (Real.cos (t * r) * Real.sin (t * r) / r) • B +
  ((Real.sin (t * r) / r) ^ 2) • C + D

private theorem realCurve_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (A B C D : E) :
    ContDiffOn ℝ ∞ (realCurve r A B C D) (Set.Ioo (-1) 1) := by
  have hc : ContDiff ℝ ∞ (fun t : ℝ => Real.cos (t * r)) :=
    Real.contDiff_cos.comp (contDiff_id.mul contDiff_const)
  have hs : ContDiff ℝ ∞ (fun t : ℝ => Real.sin (t * r)) :=
    Real.contDiff_sin.comp (contDiff_id.mul contDiff_const)
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => (Real.cos (t * r) ^ 2) • A) :=
    (hc.pow 2).smul contDiff_const
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => (Real.cos (t * r) * Real.sin (t * r) / r) • B) :=
    ((hc.mul hs).div_const r).smul contDiff_const
  have h3 : ContDiff ℝ ∞ (fun t : ℝ => ((Real.sin (t * r) / r) ^ 2) • C) :=
    ((hs.div_const r).pow 2).smul contDiff_const
  exact (((h1.add h2).add h3).add contDiff_const).contDiffOn

private theorem realCurve_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : r ≠ 0) (A B C D : E) (t : ℝ) :
    deriv (realCurve r A B C D) t =
      (-2 * r * Real.cos (t * r) * Real.sin (t * r)) • A +
      (Real.cos (t * r) ^ 2 - Real.sin (t * r) ^ 2) • B +
      (2 * Real.sin (t * r) * Real.cos (t * r) / r) • C := by
  have htr : HasDerivAt (fun x : ℝ => x * r) r t := by
    simpa using (hasDerivAt_id t).mul_const r
  have hcos : HasDerivAt (fun x : ℝ => Real.cos (x * r)) (-Real.sin (t * r) * r) t := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cos (t * r)).comp t htr
  have hsin : HasDerivAt (fun x : ℝ => Real.sin (x * r)) (Real.cos (t * r) * r) t := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (t * r)).comp t htr
  have h1 : HasDerivAt (fun x : ℝ => (Real.cos (x * r) ^ 2) • A)
      ((-2 * r * Real.cos (t * r) * Real.sin (t * r)) • A) t := by
    have hd : HasDerivAt (fun x : ℝ => Real.cos (x * r) ^ 2)
        (-2 * r * Real.cos (t * r) * Real.sin (t * r)) t := by
      convert hcos.pow 2 using 1
      ring
    exact hd.smul_const A
  have h2 : HasDerivAt (fun x : ℝ => (Real.cos (x * r) * Real.sin (x * r) / r) • B)
      ((Real.cos (t * r) ^ 2 - Real.sin (t * r) ^ 2) • B) t := by
    have hd : HasDerivAt (fun x : ℝ => Real.cos (x * r) * Real.sin (x * r) / r)
        (Real.cos (t * r) ^ 2 - Real.sin (t * r) ^ 2) t := by
      convert (hcos.mul hsin).div_const r using 1
      field_simp [hr]
      ring
    exact hd.smul_const B
  have h3 : HasDerivAt (fun x : ℝ => ((Real.sin (x * r) / r) ^ 2) • C)
      ((2 * Real.sin (t * r) * Real.cos (t * r) / r) • C) t := by
    have hd : HasDerivAt (fun x : ℝ => (Real.sin (x * r) / r) ^ 2)
        (2 * Real.sin (t * r) * Real.cos (t * r) / r) t := by
      have hsd : HasDerivAt (fun x : ℝ => Real.sin (x * r) / r) (Real.cos (t * r)) t := by
        convert hsin.div_const r using 1
        exact (mul_div_cancel_right₀ _ hr).symm
      convert hsd.pow 2 using 1
      ring
    exact hd.smul_const C
  have htot : HasDerivAt (realCurve r A B C D)
      ((-2 * r * Real.cos (t * r) * Real.sin (t * r)) • A +
        (Real.cos (t * r) ^ 2 - Real.sin (t * r) ^ 2) • B +
        (2 * Real.sin (t * r) * Real.cos (t * r) / r) • C + 0) t :=
    ((h1.add h2).add h3).add (hasDerivAt_const t D)
  simpa only [add_zero] using htot.deriv

end CurveCalculus

/-! ### Torque and skew-symmetric matrix commutation -/

section Algebra

attribute [local instance] LieRing.ofAssociativeRing

private def skew (β : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, -β 2, β 1; β 2, 0, -β 0; -β 1, β 0, 0]

private theorem skew_transpose (β : Fin 3 → ℂ) : (skew β).transpose = -skew β := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew]

private theorem torque_zero_iff_commute_skew (β : Fin 3 → ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    (∀ d g, torque β A d g = 0) ↔ Commute (skew β) A := by
  rw [commute_iff_eq]
  constructor
  · intro h
    ext d g
    have hdg := h d g
    fin_cases d <;> fin_cases g <;>
      simp [skew, torque, cross, Matrix.mul_apply, Fin.sum_univ_three] at hdg ⊢ <;>
      linear_combination hdg
  · intro h d g
    have hdg := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M d g) h
    fin_cases d <;> fin_cases g <;>
      simp [skew, torque, cross, Matrix.mul_apply, Fin.sum_univ_three] at hdg ⊢ <;>
      linear_combination hdg

private theorem commute_skew_transpose {β : Fin 3 → ℂ} {A : Matrix (Fin 3) (Fin 3) ℂ}
    (h : Commute (skew β) A) : Commute (skew β) A.transpose := by
  rw [commute_iff_eq] at h ⊢
  have ht := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, Matrix.transpose_mul, skew_transpose] at ht
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_inj] at ht
  exact ht.symm

private theorem site_zero_eq_firstSite_zeeman (p : Parameters) :
    Op.site (axisMatrix p.b) (0 : Fin 2) = firstSite (zeeman (fieldVector p)) := by
  rw [XXZAxialField.firstSite_zeeman]
  have hlin : Op.site (axisMatrix p.b) (0 : Fin 2) =
      ∑ α : Fin 3, (p.b α : ℂ) • Op.site (axis α).matrix (0 : Fin 2) := by
    ext s t
    simp only [Op.site, Op.tensor_apply, axisMatrix, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), Finset.sum_mul, mul_assoc]
  rw [hlin]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [XXX.site_zero, fieldVector, XXZAxialField.pair]

private theorem site_one_eq_secondSite_zeeman (p : Parameters) :
    Op.site (axisMatrix p.b) (1 : Fin 2) = secondSite (zeeman (fieldVector p)) := by
  rw [XXZAxialField.secondSite_zeeman]
  have hlin : Op.site (axisMatrix p.b) (1 : Fin 2) =
      ∑ α : Fin 3, (p.b α : ℂ) • Op.site (axis α).matrix (1 : Fin 2) := by
    ext s t
    simp only [Op.site, Op.tensor_apply, axisMatrix, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Finset.mul_sum, mul_left_comm]
  rw [hlin]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [XXX.site_one, fieldVector, XXZAxialField.pair]

private theorem commute_siteSum_exchange_of_commute_skew (p : Parameters)
    {A : Matrix (Fin 3) (Fin 3) ℂ} (h : Commute (skew (fieldVector p)) A) :
    Commute (Op.site (axisMatrix p.b) (0 : Fin 2) + Op.site (axisMatrix p.b) (1 : Fin 2))
      (exchange A) := by
  rw [site_zero_eq_firstSite_zeeman, site_one_eq_secondSite_zeeman]
  exact commute_zeeman_exchange ((torque_zero_iff_commute_skew _ _).mpr h)

/-! ### Basic tensor, site, and three-site conjugation helpers -/

private theorem site_zero_tensor (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.site M (0 : Fin 2) = Op.tensor ![M, 1] := by
  rw [Op.site]; congr 1; funext i; fin_cases i <;> rfl

private theorem site_one_tensor (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.site M (1 : Fin 2) = Op.tensor ![1, M] := by
  rw [Op.site]; congr 1; funext i; fin_cases i <;> rfl

private theorem tensor2_mul (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.tensor ![A, B] * Op.tensor ![C, D] = Op.tensor ![A * C, B * D] := by
  rw [Op.tensor_mul]; congr 1; funext i; fin_cases i <;> rfl

private theorem tensor2_one :
    Op.tensor ![(1 : Matrix (Fin 2) (Fin 2) ℂ), 1] = (1 : Op (Fin 2) (Fin 2)) := by
  ext s t
  simp only [Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply]
  by_cases h : s = t
  · subst h; simp
  · have hne : ¬ (s 0 = t 0 ∧ s 1 = t 1) := fun ⟨h0, h1⟩ => h (funext fun i => by
      fin_cases i
      · exact h0
      · exact h1)
    by_cases h0 : s 0 = t 0
    · have h1 : s 1 ≠ t 1 := fun h1 => hne ⟨h0, h1⟩
      simp [h, h0, h1]
    · simp [h, h0]

private theorem tensor3_mul (A B C D E F : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.tensor ![A, B, C] * Op.tensor ![D, E, F] = Op.tensor ![A * D, B * E, C * F] := by
  rw [Op.tensor_mul]; congr 1; funext i; fin_cases i <;> rfl

private theorem tensor3_one :
    Op.tensor ![(1 : Matrix (Fin 2) (Fin 2) ℂ), 1, 1] = (1 : Op (Fin 2) (Fin 3)) := by
  ext s t
  simp only [Op.tensor_apply, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.one_apply]
  by_cases h : s = t
  · subst h; simp
  · have hne : ¬ (s 0 = t 0 ∧ s 1 = t 1 ∧ s 2 = t 2) := fun ⟨h0, h1, h2⟩ => h (funext fun i => by
      fin_cases i
      · exact h0
      · exact h1
      · exact h2)
    by_cases h0 : s 0 = t 0
    · by_cases h1 : s 1 = t 1
      · have h2 : s 2 ≠ t 2 := fun h2 => hne ⟨h0, h1, h2⟩
        simp [h, h0, h1, h2]
      · simp [h, h0, h1]
    · simp [h, h0]

private theorem leftBond_site_zero_eq_embed (M : Matrix (Fin 2) (Fin 2) ℂ) :
    leftBond (Op.site M (0 : Fin 2)) =
      Op.embed (Chain.shift (0 : Fin 3) (by decide : 1 ≤ 3))
        (Matrix.of fun s t : Fin 1 → Fin 2 => M (s 0) (t 0)) := by
  rw [site_zero_tensor, leftBond_tensor]
  ext s t
  have hsh : Chain.shift (0 : Fin 3) (by decide : 1 ≤ 3) 0 = 0 := by decide
  simp only [Op.tensor_apply, Op.embed_apply, Matrix.of_apply, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Function.comp_apply, hsh]
  by_cases h12 : s 1 = t 1 ∧ s 2 = t 2
  · have hc : ∀ i : Fin 3, (∀ a : Fin 1, Chain.shift (0 : Fin 3) (by decide : 1 ≤ 3) a ≠ i) →
        s i = t i := by
      intro i hi
      fin_cases i
      · exact absurd hsh (hi 0)
      · exact h12.1
      · exact h12.2
    rw [ite_eq_left hc, h12.1, h12.2, Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, mul_one]
  · have hnc : ¬ ∀ i : Fin 3, (∀ a : Fin 1, Chain.shift (0 : Fin 3) (by decide : 1 ≤ 3) a ≠ i) →
        s i = t i := fun hc => h12 ⟨hc 1 (by intro a; fin_cases a; decide),
          hc 2 (by intro a; fin_cases a; decide)⟩
    rw [ite_eq_right hnc]
    by_cases h1 : s 1 = t 1
    · have h2 : s 2 ≠ t 2 := fun h2 => h12 ⟨h1, h2⟩
      rw [Matrix.one_apply_ne h2, mul_zero]
    · rw [Matrix.one_apply_ne h1, mul_zero, zero_mul]

private theorem rightBond_site_one_eq_embed (M : Matrix (Fin 2) (Fin 2) ℂ) :
    rightBond (Op.site M (1 : Fin 2)) =
      Op.embed (Chain.shift (2 : Fin 3) (by decide : 1 ≤ 3))
        (Matrix.of fun s t : Fin 1 → Fin 2 => M (s 0) (t 0)) := by
  rw [site_one_tensor, rightBond_tensor]
  ext s t
  have hsh : Chain.shift (2 : Fin 3) (by decide : 1 ≤ 3) 0 = 2 := by decide
  simp only [Op.tensor_apply, Op.embed_apply, Matrix.of_apply, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Function.comp_apply, hsh]
  by_cases h01 : s 0 = t 0 ∧ s 1 = t 1
  · have hc : ∀ i : Fin 3, (∀ a : Fin 1, Chain.shift (2 : Fin 3) (by decide : 1 ≤ 3) a ≠ i) →
        s i = t i := by
      intro i hi
      fin_cases i
      · exact h01.1
      · exact h01.2
      · exact absurd hsh (hi 0)
    rw [ite_eq_left hc, h01.1, h01.2, Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul, one_mul]
  · have hnc : ¬ ∀ i : Fin 3, (∀ a : Fin 1, Chain.shift (2 : Fin 3) (by decide : 1 ≤ 3) a ≠ i) →
        s i = t i := fun hc => h01 ⟨hc 0 (by intro a; fin_cases a; decide),
          hc 1 (by intro a; fin_cases a; decide)⟩
    rw [ite_eq_right hnc]
    by_cases h0 : s 0 = t 0
    · have h1 : s 1 ≠ t 1 := fun h1 => h01 ⟨h0, h1⟩
      rw [Matrix.one_apply_ne h1, mul_zero, zero_mul]
    · rw [Matrix.one_apply_ne h0, zero_mul, zero_mul]

private theorem commute_leftBond_site_zero_rightBond (M : Matrix (Fin 2) (Fin 2) ℂ)
    (X : Op (Fin 2) (Fin 2)) :
    Commute (leftBond (Op.site M (0 : Fin 2))) (rightBond X) := by
  rw [leftBond_site_zero_eq_embed, rightBond]
  exact commute_embed_of_disjoint _ _ (fun a c => by fin_cases a; fin_cases c <;> decide) _ _

private theorem commute_leftBond_rightBond_site_one (X : Op (Fin 2) (Fin 2))
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (leftBond X) (rightBond (Op.site M (1 : Fin 2))) := by
  rw [leftBond, rightBond_site_one_eq_embed]
  exact commute_embed_of_disjoint _ _ (fun a c => by fin_cases a <;> fin_cases c <;> decide) _ _

private theorem leftBond_site_one_eq_rightBond_site_zero (M : Matrix (Fin 2) (Fin 2) ℂ) :
    leftBond (Op.site M (1 : Fin 2)) = rightBond (Op.site M (0 : Fin 2)) := by
  rw [site_one_tensor, site_zero_tensor, leftBond_tensor, rightBond_tensor]

private theorem conj_leftBond (W Winv : Matrix (Fin 2) (Fin 2) ℂ) (hinv : Winv * W = 1)
    (A : Op (Fin 2) (Fin 2)) :
    Op.tensor ![W, 1, Winv] * leftBond A * Op.tensor ![Winv, 1, W] =
      leftBond (Op.tensor ![W, 1] * A * Op.tensor ![Winv, 1]) := by
  have hV : Op.tensor ![W, 1, Winv] =
      leftBond (Op.tensor ![W, 1]) * rightBond (Op.site Winv (1 : Fin 2)) := by
    rw [site_one_tensor, leftBond_tensor, rightBond_tensor, tensor3_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
  have hVi : Op.tensor ![Winv, 1, W] =
      rightBond (Op.site W (1 : Fin 2)) * leftBond (Op.tensor ![Winv, 1]) := by
    rw [site_one_tensor, leftBond_tensor, rightBond_tensor, tensor3_mul,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have hcA : rightBond (Op.site Winv (1 : Fin 2)) * leftBond A =
      leftBond A * rightBond (Op.site Winv (1 : Fin 2)) :=
    (commute_leftBond_rightBond_site_one A Winv).eq.symm
  have hprod : rightBond (Op.site Winv (1 : Fin 2)) * rightBond (Op.site W (1 : Fin 2)) = 1 := by
    rw [site_one_tensor, site_one_tensor, rightBond_tensor, rightBond_tensor, tensor3_mul,
      Matrix.one_mul, hinv, tensor3_one]
  calc
    Op.tensor ![W, 1, Winv] * leftBond A * Op.tensor ![Winv, 1, W]
        = leftBond (Op.tensor ![W, 1]) * (rightBond (Op.site Winv (1 : Fin 2)) * leftBond A) *
            (rightBond (Op.site W (1 : Fin 2)) * leftBond (Op.tensor ![Winv, 1])) := by
          rw [hV, hVi]; simp only [Matrix.mul_assoc]
    _ = leftBond (Op.tensor ![W, 1]) * leftBond A *
          (rightBond (Op.site Winv (1 : Fin 2)) * rightBond (Op.site W (1 : Fin 2))) *
          leftBond (Op.tensor ![Winv, 1]) := by
          rw [hcA]; simp only [Matrix.mul_assoc]
    _ = leftBond (Op.tensor ![W, 1]) * leftBond A * leftBond (Op.tensor ![Winv, 1]) := by
          rw [hprod, Matrix.mul_one]
    _ = leftBond (Op.tensor ![W, 1] * A * Op.tensor ![Winv, 1]) := by
          simp only [leftBond, Op.embed_mul]

private theorem conj_rightBond (W Winv : Matrix (Fin 2) (Fin 2) ℂ) (hinv : W * Winv = 1)
    (A : Op (Fin 2) (Fin 2)) :
    Op.tensor ![W, 1, Winv] * rightBond A * Op.tensor ![Winv, 1, W] =
      rightBond (Op.tensor ![1, Winv] * A * Op.tensor ![1, W]) := by
  have hV : Op.tensor ![W, 1, Winv] =
      rightBond (Op.tensor ![1, Winv]) * leftBond (Op.site W (0 : Fin 2)) := by
    rw [site_zero_tensor, leftBond_tensor, rightBond_tensor, tensor3_mul,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have hVi : Op.tensor ![Winv, 1, W] =
      leftBond (Op.site Winv (0 : Fin 2)) * rightBond (Op.tensor ![1, W]) := by
    rw [site_zero_tensor, leftBond_tensor, rightBond_tensor, tensor3_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
  have hcA : leftBond (Op.site W (0 : Fin 2)) * rightBond A =
      rightBond A * leftBond (Op.site W (0 : Fin 2)) :=
    (commute_leftBond_site_zero_rightBond W A).eq
  have hprod : leftBond (Op.site W (0 : Fin 2)) * leftBond (Op.site Winv (0 : Fin 2)) = 1 := by
    rw [site_zero_tensor, site_zero_tensor, leftBond_tensor, leftBond_tensor, tensor3_mul,
      hinv, Matrix.one_mul, tensor3_one]
  calc
    Op.tensor ![W, 1, Winv] * rightBond A * Op.tensor ![Winv, 1, W]
        = rightBond (Op.tensor ![1, Winv]) * (leftBond (Op.site W (0 : Fin 2)) * rightBond A) *
            (leftBond (Op.site Winv (0 : Fin 2)) * rightBond (Op.tensor ![1, W])) := by
          rw [hV, hVi]; simp only [Matrix.mul_assoc]
    _ = rightBond (Op.tensor ![1, Winv]) * rightBond A *
          (leftBond (Op.site W (0 : Fin 2)) * leftBond (Op.site Winv (0 : Fin 2))) *
          rightBond (Op.tensor ![1, W]) := by
          rw [hcA]; simp only [Matrix.mul_assoc]
    _ = rightBond (Op.tensor ![1, Winv]) * rightBond A * rightBond (Op.tensor ![1, W]) := by
          rw [hprod, Matrix.mul_one]
    _ = rightBond (Op.tensor ![1, Winv] * A * Op.tensor ![1, W]) := by
          simp only [rightBond, Op.embed_mul]

private theorem conj_localIdentity {W Winv : Matrix (Fin 2) (Fin 2) ℂ}
    (hWWi : W * Winv = 1) (hWiW : Winv * W = 1)
    {u K₀ : Op (Fin 2) (Fin 2)}
    (hstat : LocalIdentity u K₀)
    (hu : Op.tensor ![1, Winv] * u * Op.tensor ![1, W] =
      Op.tensor ![W, 1] * u * Op.tensor ![Winv, 1])
    (hK : Op.tensor ![1, Winv] * K₀ * Op.tensor ![1, W] =
      Op.tensor ![W, 1] * K₀ * Op.tensor ![Winv, 1]) :
    LocalIdentity (Op.tensor ![W, 1] * u * Op.tensor ![Winv, 1])
      (Op.tensor ![W, 1] * K₀ * Op.tensor ![Winv, 1]) := by
  let V : Op (Fin 2) (Fin 3) := Op.tensor ![W, 1, Winv]
  let Vi : Op (Fin 2) (Fin 3) := Op.tensor ![Winv, 1, W]
  have hViV : Vi * V = 1 := by
    rw [tensor3_mul, hWiW, Matrix.one_mul, hWWi, tensor3_one]
  have hconj_mul (X Y : Op (Fin 2) (Fin 3)) :
      V * (X * Y) * Vi = (V * X * Vi) * (V * Y * Vi) := by
    calc
      V * (X * Y) * Vi = V * X * (1 * Y) * Vi := by simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = V * X * (Vi * V * Y) * Vi := by rw [hViV]
      _ = (V * X * Vi) * (V * Y * Vi) := by simp only [Matrix.mul_assoc]
  have hconj_lie (X Y : Op (Fin 2) (Fin 3)) :
      V * ⁅X, Y⁆ * Vi = ⁅V * X * Vi, V * Y * Vi⁆ := by
    simp only [Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul, hconj_mul]
  have hconj_add (X Y : Op (Fin 2) (Fin 3)) :
      V * (X + Y) * Vi = V * X * Vi + V * Y * Vi := by
    simp only [Matrix.mul_add, Matrix.add_mul]
  have hconj_sub (X Y : Op (Fin 2) (Fin 3)) :
      V * (X - Y) * Vi = V * X * Vi - V * Y * Vi := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  have h := congrArg (fun X => V * X * Vi) hstat
  rw [hconj_lie, hconj_add, hconj_lie, hconj_sub,
    conj_leftBond W Winv hWiW u, conj_rightBond W Winv hWWi u,
    conj_leftBond W Winv hWiW K₀, conj_rightBond W Winv hWWi K₀,
    hu, hK] at h
  exact h

private theorem axisMatrix_mul_self (v : Fin 3 → ℝ) :
    axisMatrix v * axisMatrix v = ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 : ℝ) : ℂ) • 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [axisMatrix, axis, Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  · linear_combination -((v 1 : ℂ) ^ 2) * Complex.I_sq
  · ring
  · ring
  · linear_combination -((v 1 : ℂ) ^ 2) * Complex.I_sq

/-! ### Master gauge-twisted curve theorem -/

private theorem lie_smul_right {n : ℕ} (c : ℂ) (A B : Op (Fin 2) (Fin n)) :
    ⁅A, c • B⁆ = c • ⁅A, B⁆ := by
  rw [Ring.lie_def, Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private theorem real_smul_eq_complex_smul {n : ℕ} (a : ℝ) (M : Op (Fin 2) (Fin n)) :
    a • M = (a : ℂ) • M := by
  ext s t
  simp [Complex.real_smul]

private theorem parametrized_of_static_and_commute (p : Parameters) {K₀ : Op (Fin 2) (Fin 2)}
    (hstat : LocalIdentity (bondDensity p) K₀)
    (huComm : Commute (Op.site (axisMatrix p.b) (0 : Fin 2) + Op.site (axisMatrix p.b) (1 : Fin 2))
      (bondDensity p))
    (hKComm : Commute (Op.site (axisMatrix p.b) (0 : Fin 2) + Op.site (axisMatrix p.b) (1 : Fin 2))
      K₀) :
    ParametrizedReshetikhinCondition.Satisfies (periodic.family p) := by
  let b2 : ℝ := p.b 0 ^ 2 + p.b 1 ^ 2 + p.b 2 ^ 2
  by_cases hb0 : b2 = 0
  · have hb : p.b = 0 := by
      have h0 : p.b 0 = 0 := by nlinarith [sq_nonneg (p.b 0), sq_nonneg (p.b 1), sq_nonneg (p.b 2)]
      have h1 : p.b 1 = 0 := by nlinarith [sq_nonneg (p.b 0), sq_nonneg (p.b 1), sq_nonneg (p.b 2)]
      have h2 : p.b 2 = 0 := by nlinarith [sq_nonneg (p.b 0), sq_nonneg (p.b 1), sq_nonneg (p.b 2)]
      funext i; fin_cases i <;> assumption
    have hF0 : axisMatrix p.b = 0 := by simp [axisMatrix, hb]
    have hdens : IsBondDensity (periodic.family p) (bondDensity p) := by
      have hfb := fieldBondDensity_isBondDensity p
      have hsite0 : Op.site (axisMatrix p.b) (0 : Fin 2) = 0 := by
        rw [hF0]; ext s t; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
      have heq : fieldBondDensity p = bondDensity p := by
        simp [fieldBondDensity, hsite0]
      exact heq ▸ hfb
    have hresh : ReshetikhinCondition.Satisfies (periodic.family p) := ⟨bondDensity p, hdens, K₀, hstat⟩
    have happ : ReshetikhinCondition.Applicable (periodic.family p) :=
      ⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩, bondDensity p, hdens⟩
    exact (Relations.ReshetikhinConditionImpliesParametrizedReshetikhinCondition.periodic
      (periodic.family p) trivial happ hresh).2
  · have hb2_pos : 0 < b2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hb0)
    let r : ℝ := Real.sqrt b2
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hb2_pos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_ne_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
    have hr_sq : r ^ 2 = b2 := Real.sq_sqrt hb2_pos.le
    let F : Matrix (Fin 2) (Fin 2) ℂ := axisMatrix p.b
    let F₀ : Op (Fin 2) (Fin 2) := Op.site F (0 : Fin 2)
    let F₁ : Op (Fin 2) (Fin 2) := Op.site F (1 : Fin 2)
    let u : Op (Fin 2) (Fin 2) := bondDensity p
    have hFF : F * F = ((r ^ 2 : ℝ) : ℂ) • 1 := by
      rw [hr_sq]; exact axisMatrix_mul_self p.b
    have hF₀_sq : F₀ * F₀ = ((r ^ 2 : ℝ) : ℂ) • 1 := by
      dsimp only [F₀]
      rw [site_zero_tensor, tensor2_mul, hFF, Matrix.one_mul]
      ext s t
      simp only [Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.smul_apply, smul_eq_mul]
      have := congrFun₂ tensor2_one s t
      simp only [Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [mul_assoc, this]
    have hF₁_sq : F₁ * F₁ = ((r ^ 2 : ℝ) : ℂ) • 1 := by
      dsimp only [F₁]
      rw [site_one_tensor, tensor2_mul, Matrix.one_mul, hFF]
      ext s t
      simp only [Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.smul_apply, smul_eq_mul]
      have := congrFun₂ tensor2_one s t
      simp only [Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [mul_left_comm, this]
    have hF₀F₁_comm : Commute F₀ F₁ := by
      dsimp only [F₀, F₁]
      rw [Commute, SemiconjBy, site_zero_tensor, site_one_tensor, tensor2_mul, tensor2_mul,
        Matrix.mul_one, Matrix.one_mul]
    have hF₀F₁_expr : F₀ * F₁ =
        (2⁻¹ : ℂ) • ((F₀ + F₁) * (F₀ + F₁) - (2 * ((r ^ 2 : ℝ) : ℂ)) • 1) := by
      have hexp : (F₀ + F₁) * (F₀ + F₁) =
          (2 * ((r ^ 2 : ℝ) : ℂ)) • 1 + (2 : ℂ) • (F₀ * F₁) := by
        rw [mul_add, add_mul, add_mul, hF₀_sq, hF₁_sq, hF₀F₁_comm.eq.symm]
        module
      rw [hexp, add_sub_cancel_left, smul_smul]
      norm_num
    let cc : ℝ → ℂ := fun t => ((Real.cos (t * r) : ℝ) : ℂ)
    let ss : ℝ → ℂ := fun t => Complex.I * ((Real.sin (t * r) / r : ℝ) : ℂ)
    let W : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t => cc t • 1 + ss t • F
    let U : ℝ → Op (Fin 2) (Fin 2) := fun t => Op.tensor ![W t, 1]
    have hcc_neg (t : ℝ) : cc (-t) = cc t := by
      simp [cc, neg_mul]
    have hss_neg (t : ℝ) : ss (-t) = -ss t := by
      simp [ss, neg_mul, neg_div]
    have hW0 : W 0 = 1 := by simp [W, cc, ss]
    have hW_neg (t : ℝ) : W (-t) = cc t • 1 - ss t • F := by
      simp only [W, hcc_neg, hss_neg, neg_smul, sub_eq_add_neg]
    have hW_ct (t : ℝ) : (W t).conjTranspose = W (-t) := by
      rw [hW_neg]
      dsimp only [W, cc, ss]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, (axisMatrix_isHermitian p.b).eq]
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
        sub_eq_add_neg, neg_mul, neg_smul]
      rfl
    have hWW (t : ℝ) : W t * W (-t) = 1 := by
      rw [hW_neg]
      dsimp only [W]
      simp only [add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hFF, smul_smul]
      have hcoef : cc t * cc t - ss t * ss t * ((r ^ 2 : ℝ) : ℂ) = 1 := by
        dsimp only [cc, ss]
        have hsc : (Real.cos (t * r) : ℂ) ^ 2 + (Real.sin (t * r) : ℂ) ^ 2 = 1 := by
          exact_mod_cast Real.cos_sq_add_sin_sq (t * r)
        simp only [Complex.ofReal_div, Complex.ofReal_pow]
        field_simp [hr_ne_c]
        linear_combination hsc - ((Real.sin (t * r) : ℂ) ^ 2) * Complex.I_sq
      have hcancel : (cc t * cc t) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (cc t * ss t) • F -
          ((ss t * cc t) • F + (ss t * (ss t * ((r ^ 2 : ℝ) : ℂ))) • 1) =
          (cc t * cc t - ss t * ss t * ((r ^ 2 : ℝ) : ℂ)) • 1 := by
        module
      rw [hcancel, hcoef, one_smul]
    have hWnegW (t : ℝ) : W (-t) * W t = 1 := by
      simpa using hWW (-t)
    have hU_expr (t : ℝ) : U t = cc t • 1 + ss t • F₀ := by
      dsimp only [U, W, F₀]
      rw [site_zero_tensor]
      ext s t'
      have hone := congrFun₂ tensor2_one s t'
      simp only [Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hone
      simp only [Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← hone]
      ring
    have hU_neg_expr (t : ℝ) : U (-t) = cc t • 1 - ss t • F₀ := by
      rw [hU_expr (-t), hcc_neg, hss_neg, neg_smul, sub_eq_add_neg]
    have hU_ct (t : ℝ) : (U t).conjTranspose = U (-t) := by
      dsimp only [U]
      rw [Op.tensor_conjTranspose]
      congr 1; funext i; fin_cases i
      · exact hW_ct t
      · simp
    have hWW_tensor (t : ℝ) :
        Op.tensor ![W t, W t] =
          (cc t * cc t) • 1 + (cc t * ss t) • (F₀ + F₁) + (ss t * ss t) • (F₀ * F₁) := by
      have hmul : Op.tensor ![W t, W t] = Op.tensor ![W t, 1] * Op.tensor ![1, W t] := by
        rw [tensor2_mul, Matrix.mul_one, Matrix.one_mul]
      have h1W : Op.tensor ![1, W t] = cc t • 1 + ss t • F₁ := by
        dsimp only [W, F₁]
        rw [site_one_tensor]
        ext s t'
        have hone := congrFun₂ tensor2_one s t'
        simp only [Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hone
        simp only [Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← hone]
        ring
      rw [hmul, show Op.tensor ![W t, 1] = U t from rfl, hU_expr, h1W]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      module
    have hcomm_WW (X : Op (Fin 2) (Fin 2)) (hX : Commute (F₀ + F₁) X) (t : ℝ) :
        Commute (Op.tensor ![W t, W t]) X := by
      rw [hWW_tensor]
      have hsq : Commute ((F₀ + F₁) * (F₀ + F₁)) X := hX.mul_left hX
      have hprod : Commute (F₀ * F₁) X := by
        rw [hF₀F₁_expr]
        exact (hsq.sub_left ((Commute.one_left X).smul_left _)).smul_left _
      exact (((Commute.one_left X).smul_left _).add_left (hX.smul_left _)).add_left
        (hprod.smul_left _)
    have htwist_eq (X : Op (Fin 2) (Fin 2)) (hX : Commute (F₀ + F₁) X) (t : ℝ) :
        Op.tensor ![1, W (-t)] * X * Op.tensor ![1, W t] =
          Op.tensor ![W t, 1] * X * Op.tensor ![W (-t), 1] := by
      have h1 : Op.tensor ![W t, W t] * X = X * Op.tensor ![W t, W t] := (hcomm_WW X hX t).eq
      have h2 := congrArg (fun M => Op.tensor ![1, W (-t)] * M * Op.tensor ![W (-t), 1]) h1
      have hl : Op.tensor ![1, W (-t)] * Op.tensor ![W t, W t] = Op.tensor ![W t, 1] := by
        rw [tensor2_mul, Matrix.one_mul, hWnegW]
      have hr : Op.tensor ![W t, W t] * Op.tensor ![W (-t), 1] = Op.tensor ![1, W t] := by
        rw [tensor2_mul, hWW, Matrix.mul_one]
      have hmid : Op.tensor ![1, W (-t)] * (Op.tensor ![W t, W t] * X) * Op.tensor ![W (-t), 1] =
          Op.tensor ![W t, 1] * X * Op.tensor ![W (-t), 1] := by
        rw [← Matrix.mul_assoc, hl]
      have hmid' : Op.tensor ![1, W (-t)] * (X * Op.tensor ![W t, W t]) * Op.tensor ![W (-t), 1] =
          Op.tensor ![1, W (-t)] * X * Op.tensor ![1, W t] := by
        rw [Matrix.mul_assoc (Op.tensor ![1, W (-t)]), Matrix.mul_assoc, hr, ← Matrix.mul_assoc]
      rw [hmid, hmid'] at h2
      exact h2.symm
    let uCurve : ℝ → Op (Fin 2) (Fin 2) := fun t => U t * u * U (-t)
    let hCurve : ℝ → Op (Fin 2) (Fin 2) := fun t => uCurve t + F₀
    let KCurve : ℝ → Op (Fin 2) (Fin 2) := fun t => U t * K₀ * U (-t)
    have huCurve_real (t : ℝ) :
        uCurve t =
          (Real.cos (t * r) ^ 2) • u +
          (Real.cos (t * r) * Real.sin (t * r) / r) • (Complex.I • ⁅F₀, u⁆) +
          ((Real.sin (t * r) / r) ^ 2) • (F₀ * u * F₀) := by
      have hpoly :
          uCurve t = (cc t ^ 2) • u + (cc t * ss t) • ⁅F₀, u⁆ - (ss t ^ 2) • (F₀ * u * F₀) := by
        dsimp only [uCurve]
        rw [hU_expr, hU_neg_expr, Ring.lie_def]
        simp only [add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, smul_smul, sq]
        module
      rw [hpoly, real_smul_eq_complex_smul, real_smul_eq_complex_smul, real_smul_eq_complex_smul,
        smul_smul]
      have e1 : cc t ^ 2 = ((Real.cos (t * r) ^ 2 : ℝ) : ℂ) := by
        dsimp only [cc]; simp [Complex.ofReal_pow]
      have e2 : cc t * ss t = ((Real.cos (t * r) * Real.sin (t * r) / r : ℝ) : ℂ) * Complex.I := by
        dsimp only [cc, ss]; simp only [Complex.ofReal_mul, Complex.ofReal_div]; ring
      have e3 : -(ss t ^ 2) = (((Real.sin (t * r) / r) ^ 2 : ℝ) : ℂ) := by
        dsimp only [ss]
        simp only [Complex.ofReal_pow, Complex.ofReal_div]
        ring_nf
        simp only [Complex.I_sq]
        ring
      rw [e1, e2, sub_eq_add_neg, ← neg_smul, e3]
    have hhCurve_eq :
        hCurve = realCurve r u (Complex.I • ⁅F₀, u⁆) (F₀ * u * F₀) F₀ := by
      funext t
      exact congrArg (· + F₀) (huCurve_real t)
    have hh_smooth : ContDiffOn ℝ ∞ hCurve (Set.Ioo (-1) 1) := by
      rw [hhCurve_eq]
      exact realCurve_contDiffOn r u (Complex.I • ⁅F₀, u⁆) (F₀ * u * F₀) F₀
    have hh_herm (t : ℝ) : (hCurve t).IsHermitian := by
      have hu_herm : (uCurve t).IsHermitian := by
        rw [Matrix.IsHermitian]
        dsimp only [uCurve]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hU_ct, hU_ct, neg_neg,
          (bondDensity_isHermitian p).eq, Matrix.mul_assoc]
      have hF₀_herm : F₀.IsHermitian := by
        rw [Matrix.IsHermitian]
        dsimp only [F₀]
        rw [site_zero_tensor, Op.tensor_conjTranspose]
        congr 1; funext i; fin_cases i
        · exact (axisMatrix_isHermitian p.b).eq
        · simp
      exact hu_herm.add hF₀_herm
    have hh_zero : hCurve 0 = fieldBondDensity p := by
      dsimp only [hCurve, uCurve, U, u, F₀, F, fieldBondDensity]
      rw [neg_zero, hW0, tensor2_one, Matrix.one_mul, Matrix.mul_one]
    have hderiv_eq (t : ℝ) : deriv hCurve t = Complex.I • ⁅F₀, uCurve t⁆ := by
      rw [hhCurve_eq]
      refine (realCurve_deriv hr_ne u (Complex.I • ⁅F₀, u⁆) (F₀ * u * F₀) F₀ t).trans ?_
      rw [real_smul_eq_complex_smul, real_smul_eq_complex_smul, real_smul_eq_complex_smul,
        smul_smul]
      have hlie2 : ⁅F₀, ⁅F₀, u⁆⁆ = (2 * ((r ^ 2 : ℝ) : ℂ)) • u - (2 : ℂ) • (F₀ * u * F₀) := by
        simp only [Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hF₀_sq,
          Matrix.smul_mul, Matrix.one_mul]
        have hright : u * F₀ * F₀ = ((r ^ 2 : ℝ) : ℂ) • u := by
          rw [Matrix.mul_assoc, hF₀_sq, Matrix.mul_smul, Matrix.mul_one]
        rw [hright]
        module
      have hlie3 : ⁅F₀, F₀ * u * F₀⁆ = -(((r ^ 2 : ℝ) : ℂ) • ⁅F₀, u⁆) := by
        rw [Ring.lie_def, Ring.lie_def]
        have hl : F₀ * (F₀ * u * F₀) = ((r ^ 2 : ℝ) : ℂ) • (u * F₀) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hF₀_sq, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
        have hr : F₀ * u * F₀ * F₀ = ((r ^ 2 : ℝ) : ℂ) • (F₀ * u) := by
          rw [Matrix.mul_assoc (F₀ * u), hF₀_sq, Matrix.mul_smul, Matrix.mul_one]
        rw [hl, hr]
        module
      rw [huCurve_real, real_smul_eq_complex_smul, real_smul_eq_complex_smul,
        real_smul_eq_complex_smul, smul_smul, lie_add, lie_add, lie_smul_right, lie_smul_right,
        lie_smul_right, hlie2, hlie3]
      have hc1 : ((-2 * r * Real.cos (t * r) * Real.sin (t * r) : ℝ) : ℂ) =
          Complex.I * ((((Real.cos (t * r) * Real.sin (t * r) / r : ℝ) : ℂ) * Complex.I) *
            (2 * ((r ^ 2 : ℝ) : ℂ))) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_ofNat]
        field_simp [hr_ne_c]
        ring_nf
        simp only [Complex.I_sq]
        ring
      have hc2 : ((Real.cos (t * r) ^ 2 - Real.sin (t * r) ^ 2 : ℝ) : ℂ) * Complex.I =
          Complex.I * (((Real.cos (t * r) ^ 2 : ℝ) : ℂ) -
            (((Real.sin (t * r) / r) ^ 2 : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ)) := by
        simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_div]
        field_simp [hr_ne_c]
      have hc3 : ((2 * Real.sin (t * r) * Real.cos (t * r) / r : ℝ) : ℂ) =
          Complex.I * ((((Real.cos (t * r) * Real.sin (t * r) / r : ℝ) : ℂ) * Complex.I) * (-2)) := by
        simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
        field_simp [hr_ne_c]
        ring_nf
        simp only [Complex.I_sq]
        ring
      rw [hc1, hc2, hc3]
      module
    refine ⟨1, zero_lt_one, hCurve, hh_smooth, fun t _ => hh_herm t,
      hh_zero.symm ▸ fieldBondDensity_isBondDensity p, fun t _ => ⟨KCurve t, ?_⟩⟩
    change ParametrizedReshetikhinCondition.LocalIdentity (hCurve t) (deriv hCurve t) (KCurve t)
    rw [hderiv_eq t]
    have hstat_t : LocalIdentity (uCurve t) (KCurve t) :=
      conj_localIdentity (hWW t) (hWnegW t) hstat (htwist_eq u huComm t) (htwist_eq K₀ hKComm t)
    have hcomm_U : Commute (F₀ + F₁) (U t) := by
      rw [hU_expr]
      have hc0 : Commute (F₀ + F₁) F₀ := (Commute.refl F₀).add_left hF₀F₁_comm.symm
      exact ((Commute.one_right _).smul_right _).add_right (hc0.smul_right _)
    have hcomm_Ui : Commute (F₀ + F₁) (U (-t)) := by
      rw [hU_neg_expr]
      have hc0 : Commute (F₀ + F₁) F₀ := (Commute.refl F₀).add_left hF₀F₁_comm.symm
      exact ((Commute.one_right _).smul_right _).sub_right (hc0.smul_right _)
    have hcomm_ut : Commute (F₀ + F₁) (uCurve t) := (hcomm_U.mul_right huComm).mul_right hcomm_Ui
    have hF1_ut : ⁅F₁, uCurve t⁆ = -⁅F₀, uCurve t⁆ := by
      have h0 : ⁅F₀, uCurve t⁆ + ⁅F₁, uCurve t⁆ = 0 := by
        rw [← add_lie, hcomm_ut.lie_eq]
      exact eq_neg_of_add_eq_zero_right h0
    let uL := leftBond (uCurve t)
    let uR := rightBond (uCurve t)
    let f0 := leftBond F₀
    let f1 := rightBond F₀
    let dh := Complex.I • ⁅F₀, uCurve t⁆
    let dhL := leftBond dh
    let dhR := rightBond dh
    have hf1_eq : f1 = leftBond F₁ := (leftBond_site_one_eq_rightBond_site_zero F).symm
    have hL : leftBond (hCurve t) = uL + f0 := Op.embed_add _ _ _
    have hR : rightBond (hCurve t) = uR + f1 := Op.embed_add _ _ _
    have hf0_uR : ⁅f0, uR⁆ = 0 := (commute_leftBond_site_zero_rightBond F (uCurve t)).lie_eq
    have hf0_f1 : ⁅f0, f1⁆ = 0 := (commute_leftBond_site_zero_rightBond F F₀).lie_eq
    have hf0_dhR : ⁅f0, dhR⁆ = 0 := (commute_leftBond_site_zero_rightBond F dh).lie_eq
    have hf01_uL : ⁅f0 + f1, uL⁆ = 0 := by
      rw [hf1_eq]
      change ⁅Op.embed _ F₀ + Op.embed _ F₁, Op.embed _ (uCurve t)⁆ = 0
      rw [← Op.embed_add, ← embed_lie, hcomm_ut.lie_eq, Op.embed_zero]
    have huL_f1 : ⁅uL, f1⁆ = -(Complex.I • dhL) := by
      rw [hf1_eq]
      change ⁅Op.embed _ (uCurve t), Op.embed _ F₁⁆ = -(Complex.I • Op.embed _ (Complex.I • ⁅F₀, uCurve t⁆))
      rw [← embed_lie, Op.embed_smul, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg,
        ← lie_skew, hF1_ut, neg_neg]
    have hf1_uR : ⁅f1, uR⁆ = -(Complex.I • dhR) := by
      change ⁅Op.embed _ F₀, Op.embed _ (uCurve t)⁆ = -(Complex.I • Op.embed _ (Complex.I • ⁅F₀, uCurve t⁆))
      rw [← embed_lie, Op.embed_smul, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    have hLR : ⁅leftBond (hCurve t), rightBond (hCurve t)⁆ = ⁅uL, uR⁆ - Complex.I • dhL := by
      rw [hL, hR, add_lie, lie_add, lie_add, hf0_uR, hf0_f1, huL_f1]
      abel
    have hjac : ⁅f0 + f1, ⁅uL, uR⁆⁆ = -(Complex.I • ⁅uL, dhR⁆) := by
      rw [leibniz_lie, hf01_uL, zero_lie, zero_add, add_lie, hf0_uR, zero_add, hf1_uR,
        lie_neg, lie_smul_right]
    change ⁅leftBond (hCurve t) + rightBond (hCurve t),
        ⁅leftBond (hCurve t), rightBond (hCurve t)⁆⁆ +
      Complex.I • (⁅leftBond (hCurve t), dhL⁆ + ⁅leftBond (hCurve t), dhR⁆ +
        ⁅rightBond (hCurve t), dhL⁆) = rightBond (KCurve t) - leftBond (KCurve t)
    rw [hLR, lie_sub, lie_smul_right]
    have hsplit : leftBond (hCurve t) + rightBond (hCurve t) = (uL + uR) + (f0 + f1) := by
      rw [hL, hR]; abel
    have h1 : ⁅leftBond (hCurve t) + rightBond (hCurve t), ⁅uL, uR⁆⁆ =
        ⁅uL + uR, ⁅uL, uR⁆⁆ - Complex.I • ⁅uL, dhR⁆ := by
      rw [hsplit, add_lie, hjac, sub_eq_add_neg]
    have h2 : ⁅leftBond (hCurve t) + rightBond (hCurve t), dhL⁆ =
        ⁅leftBond (hCurve t), dhL⁆ + ⁅rightBond (hCurve t), dhL⁆ := add_lie _ _ _
    have h3 : ⁅leftBond (hCurve t), dhR⁆ = ⁅uL, dhR⁆ := by
      rw [hL, add_lie, hf0_dhR, add_zero]
    rw [h1, h2, h3, hstat_t]
    module

end Algebra

/-! ### Three verified subdomain theorems -/

public theorem periodicXXXParametrized :
    Tasks.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition.periodic.xxx where
  nonempty := ⟨⟨1, 0⟩, (full_rank_scalar_iff ⟨1, 0⟩).mpr ⟨1, one_ne_zero, (one_smul ℝ _).symm⟩⟩
  applicable p _ :=
    ⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      fieldBondDensity p, fieldBondDensity_isBondDensity p⟩
  satisfies p hp := by
    obtain ⟨a, _, scalar⟩ := (full_rank_scalar_iff p).mp hp
    have hA : couplings p = (a : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := XXX.couplings_scalar scalar
    have hskew : Commute (skew (fieldVector p)) (couplings p) := by
      rw [hA]; exact (Commute.one_right _).smul_right _
    have hKskew : Commute (skew (fieldVector p))
        ((4 : ℂ) • ((couplings p * couplings p).trace • couplings p -
          couplings p * couplings p * couplings p)) :=
      ((hskew.smul_right _).sub_right ((hskew.mul_right hskew).mul_right hskew)).smul_right _
    exact parametrized_of_static_and_commute p
      (bondDensity_eq p ▸ exchange_localIdentity (couplings_isSymm hp.1))
      (bondDensity_eq p ▸ commute_siteSum_exchange_of_commute_skew p hskew)
      (commute_siteSum_exchange_of_commute_skew p hKskew)

public theorem periodicXXZAxialFieldParametrized :
    Tasks.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition.periodic.xxzAxialField where
  nonempty := by
    refine ⟨⟨axialMatrix 1 2 (Pi.single 2 1), Pi.single 2 1⟩, ?_⟩
    have unit : dotProduct (Pi.single 2 1 : Fin 3 → ℝ) (Pi.single 2 1) = 1 := by simp
    have ne : (1 : ℝ) ≠ 2 := by norm_num
    obtain ⟨symm, rank, count⟩ :=
      (uniaxial_iff ⟨axialMatrix 1 2 (Pi.single 2 1), Pi.single 2 1⟩).mpr
        ⟨1, 2, _, one_ne_zero, two_ne_zero, ne, unit, rfl⟩
    exact ⟨symm, rank, count,
      (fieldOnSimpleAxis_iff_multiple ⟨axialMatrix 1 2 (Pi.single 2 1), Pi.single 2 1⟩
        unit ne rfl).mpr ⟨1, fun i => by simp⟩⟩
  applicable p _ :=
    ⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      fieldBondDensity p, fieldBondDensity_isBondDensity p⟩
  satisfies p hp := by
    have hskew : Commute (skew (fieldVector p)) (couplings p) :=
      (torque_zero_iff_commute_skew _ _).mp (XXZAxialField.torque_eq_zero hp)
    have hKskew : Commute (skew (fieldVector p))
        ((4 : ℂ) • ((couplings p * couplings p).trace • couplings p -
          couplings p * couplings p * couplings p)) :=
      ((hskew.smul_right _).sub_right ((hskew.mul_right hskew).mul_right hskew)).smul_right _
    exact parametrized_of_static_and_commute p
      (bondDensity_eq p ▸ exchange_localIdentity (couplings_isSymm hp.1))
      (bondDensity_eq p ▸ commute_siteSum_exchange_of_commute_skew p hskew)
      (commute_siteSum_exchange_of_commute_skew p hKskew)

public theorem periodicChiralFullRankAxialParametrized :
    Tasks.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition.periodic.chiralFullRankAxial where
  nonempty := by
    refine ⟨⟨!![0, -1, 0; 1, 0, 0; 0, 0, 1], ![0, 0, 1]⟩, ?_, ?_, ?_, ?_⟩
    · intro h
      have e := h.apply 0 1
      norm_num at e
    · norm_num [Matrix.det_fin_three]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · funext i
      fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  applicable p _ :=
    ⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      fieldBondDensity p, fieldBondDensity_isBondDensity p⟩
  satisfies p hp := by
    have hnormal : Commute (couplings p) (couplings p).transpose := by
      ext i j
      have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hp.2.2.1
      simpa [couplings, Matrix.mul_apply, Fin.sum_univ_three] using congrArg Complex.ofReal h
    have hskew : Commute (skew (fieldVector p)) (couplings p) :=
      (torque_zero_iff_commute_skew _ _).mp (ChiralFullRankAxial.torque_eq_zero hp)
    have hskewT : Commute (skew (fieldVector p)) (couplings p).transpose :=
      commute_skew_transpose hskew
    have hKskew : Commute (skew (fieldVector p))
        ((4 : ℂ) • (((couplings p).transpose * couplings p).trace • couplings p -
          (couplings p).transpose * couplings p * couplings p)) :=
      ((hskew.smul_right _).sub_right ((hskewT.mul_right hskew).mul_right hskew)).smul_right _
    exact parametrized_of_static_and_commute p
      (bondDensity_eq p ▸ ChiralFullRankAxial.normal_localIdentity hnormal)
      (bondDensity_eq p ▸ commute_siteSum_exchange_of_commute_skew p hskew)
      (commute_siteSum_exchange_of_commute_skew p hKskew)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition
