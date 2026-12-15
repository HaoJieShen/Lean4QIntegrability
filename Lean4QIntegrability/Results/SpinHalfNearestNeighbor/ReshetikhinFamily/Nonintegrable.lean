module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition
public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition
import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Lean4QIntegrability.Results.Relations.ReshetikhinConditionImpliesParametrizedReshetikhinCondition.Periodic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable.StrictPart
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily.Common
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity.Periodic
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Failure of both `ParametrizedReshetikhinCondition` and `ReshetikhinCondition` on all seven
periodic nonintegrable `SpinHalfNearestNeighbor` subdomains where the exchange matrix `J` is not
symmetric of rank at most one.

For any smooth Hermitian bond-density curve `h(t)` satisfying `ParametrizedReshetikhinCondition`
around `t = 0`, the derivative `dh = h'(0)` is Hermitian and the operator
`Q_N = i ∑_j [h(0)_j, h(0)_{j+1}] - ∑_j dh_j` is Hermitian, has range at most three, and commutes
with `H_N` on every ring `N ≥ 4`. Modulo range-two operators, `Q_N` equals the strict exchange
commutator sum `i ∑_j [u_j, u_{j+1}]`, which has a nonzero three-site Pauli coefficient whenever
`¬ (J.IsSymm ∧ J.rank ≤ 1)`, contradicting the verified periodic `ThreeLocalConservedQuantity`
exclusions. Failure of ordinary `ReshetikhinCondition` then follows directly via the implication
`ReshetikhinCondition → ParametrizedReshetikhinCondition`. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity leftBond rightBond)
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField
  (couplings triple cross chargeDensity bondDensity_eq charge_not_mem_range_two
    translationSum_chargeDensity)
open Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField
  (commute_embed_of_disjoint embed_leftBond embed_rightBond embed_lie next next_apply
    lie_translationSum_lie_bonds)
open scoped ContDiff Matrix.Norms.Elementwise

attribute [local instance] LieRing.ofAssociativeRing

/-! ### Hermitian derivative at the origin -/

private theorem hermitian_deriv_zero {ε : ℝ} (hε : 0 < ε)
    {h : ℝ → Op (Fin 2) (Fin 2)}
    (hcont : ContDiffOn ℝ ∞ h (Set.Ioo (-ε) ε))
    (hherm : ∀ t ∈ Set.Ioo (-ε) ε, (h t).IsHermitian) :
    (deriv h 0).IsHermitian := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
  have hnhds : Set.Ioo (-ε) ε ∈ nhds (0 : ℝ) := isOpen_Ioo.mem_nhds h0
  have hdiff : DifferentiableAt ℝ h 0 :=
    (hcont.differentiableOn (by simp) 0 h0).differentiableAt hnhds
  have hd : HasDerivAt h (deriv h 0) 0 := hdiff.hasDerivAt
  let ct : Op (Fin 2) (Fin 2) →L[ℝ] Op (Fin 2) (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.conjTranspose
        map_add' := fun A B => Matrix.conjTranspose_add A B
        map_smul' := fun r A => by
          ext s t
          simp [Matrix.conjTranspose_apply, Complex.real_smul] }
  have hct : HasDerivAt (fun x => ct (h x)) (ct (deriv h 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (ct.hasFDerivAt (x := h 0)) hd
  have heq : (fun x => ct (h x)) =ᶠ[nhds (0 : ℝ)] h :=
    Filter.eventuallyEq_of_mem hnhds fun x hx => (hherm x hx).eq
  exact hct.unique (hd.congr_of_eventuallyEq heq)

/-! ### Periodic commutator of two two-site sums -/

private theorem lie_translationSum_bonds {N : ℕ} (hN : 4 ≤ N) (h dh : Op (Fin 2) (Fin 2)) :
    ⁅Chain.translationSum .periodic (by omega : 2 ≤ N) h,
      Chain.translationSum .periodic (by omega : 2 ≤ N) dh⁆ =
      Chain.translationSum .periodic (by omega : 3 ≤ N)
        (⁅leftBond h, leftBond dh⁆ + ⁅leftBond h, rightBond dh⁆ +
          ⁅rightBond h, leftBond dh⁆) := by
  have h₂ : 2 ≤ N := by omega
  have h₃ : 3 ≤ N := by omega
  let H : Fin N → Op (Fin 2) (Fin N) := fun j => Op.embed (Chain.shift j h₂) h
  let D : Fin N → Op (Fin 2) (Fin N) := fun j => Op.embed (Chain.shift j h₂) dh
  let σ : Equiv.Perm (Fin N) := next N
  have distinct (j : Fin N) {a : ℕ} (ha : a < N) (pos : a ≠ 0) : Chain.offset j a ≠ j := by
    intro e
    have e' : Chain.offset j a = Chain.offset j 0 := by rw [e, Chain.offset_zero]
    exact pos ((offset_injective j ha (by omega)).mp e')
  have h1 (j : Fin N) : σ j ≠ j := distinct j (by omega) one_ne_zero
  have h2 (j : Fin N) : σ (σ j) ≠ j := by
    simp only [σ, next_apply, offset_add]
    exact distinct j (by omega) (by decide)
  have hdisj (j l : Fin N) (hne : l ≠ j) (hprev : σ l ≠ j) (hnext : l ≠ σ j) :
      ⁅H l, D j⁆ = 0 := by
    refine (commute_embed_of_disjoint _ _ (fun a c => ?_) h dh).lie_eq
    fin_cases a <;> fin_cases c
    · simpa using hne
    · simpa [σ, next_apply] using hnext
    · simpa [σ, next_apply] using hprev
    · simpa using fun e => hne ((offset_start_injective 1 l j).mp e)
  have hrow (j : Fin N) :
      ⁅∑ l : Fin N, H l, D j⁆ = ⁅H (σ.symm j), D j⁆ + ⁅H j, D j⁆ + ⁅H (σ j), D j⁆ := by
    rw [sum_lie]
    have hs1 : σ.symm j ≠ j := fun e => h1 (σ.symm j) (by rw [σ.apply_symm_apply, e])
    have hs2 : σ.symm j ≠ σ j := fun e => h2 (σ.symm j) (by rw [σ.apply_symm_apply, e])
    have hs3 : j ≠ σ j := (h1 j).symm
    have hsplit : ∑ l : Fin N, ⁅H l, D j⁆ =
        ⁅H (σ.symm j), D j⁆ + ∑ l ∈ Finset.univ.erase (σ.symm j), ⁅H l, D j⁆ :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
    rw [hsplit]
    have hmemj : j ∈ Finset.univ.erase (σ.symm j) := Finset.mem_erase.mpr ⟨hs1.symm, Finset.mem_univ _⟩
    have hmemσ : σ j ∈ (Finset.univ.erase (σ.symm j)).erase j :=
      Finset.mem_erase.mpr ⟨hs3.symm, Finset.mem_erase.mpr ⟨hs2.symm, Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ hmemj, ← Finset.add_sum_erase _ _ hmemσ]
    have hrest : ∑ l ∈ ((Finset.univ.erase (σ.symm j)).erase j).erase (σ j), ⁅H l, D j⁆ = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
      refine hdisj j l hl.2.1 ?_ hl.1
      intro e
      exact hl.2.2 (by rw [← e, σ.symm_apply_apply])
    rw [hrest, add_zero, add_assoc]
  have hprev_sum : (∑ j : Fin N, ⁅H (σ.symm j), D j⁆) = ∑ j : Fin N, ⁅H j, D (σ j)⁆ := by
    rw [← Equiv.sum_comp σ (fun j => ⁅H (σ.symm j), D j⁆)]
    refine Finset.sum_congr rfl fun j _ => by rw [σ.symm_apply_apply]
  change ⁅∑ l : Fin N, H l, ∑ j : Fin N, D j⁆ = _
  rw [lie_sum, Finset.sum_congr rfl fun j _ => hrow j, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hprev_sum]
  simp only [Chain.translationSum, Boundary.starts, Op.embed_add, embed_lie,
    embed_leftBond h₂ h₃, embed_rightBond h₂ h₃, Finset.sum_add_distrib]
  change (∑ j : Fin N, ⁅H j, D (σ j)⁆) + (∑ j : Fin N, ⁅H j, D j⁆) +
      (∑ j : Fin N, ⁅H (σ j), D j⁆) =
    (∑ j : Fin N, ⁅H j, D j⁆) + (∑ j : Fin N, ⁅H j, D (σ j)⁆) +
      (∑ j : Fin N, ⁅H (σ j), D j⁆)
  abel

private theorem lie_smul_right {n : ℕ} (c : ℂ) (A B : Op (Fin 2) (Fin n)) :
    ⁅A, c • B⁆ = c • ⁅A, B⁆ := by
  rw [Ring.lie_def, Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private theorem commute_parametrized_charge {N : ℕ} (hN : 4 ≤ N) {h dh K : Op (Fin 2) (Fin 2)}
    (hid : ParametrizedReshetikhinCondition.LocalIdentity h dh K) :
    Commute (Chain.translationSum .periodic (by omega : 2 ≤ N) h)
      (Complex.I • Chain.translationSum .periodic (by omega : 3 ≤ N) ⁅leftBond h, rightBond h⁆ -
        Chain.translationSum .periodic (by omega : 2 ≤ N) dh) := by
  have h₂ : 2 ≤ N := by omega
  have h₃ : 3 ≤ N := by omega
  rw [commute_iff_lie_eq, lie_sub, lie_smul_right, lie_translationSum_lie_bonds hN,
    lie_translationSum_bonds hN]
  have hfactor :
      Complex.I • Chain.translationSum .periodic h₃ ⁅leftBond h + rightBond h, ⁅leftBond h, rightBond h⁆⁆ -
        Chain.translationSum .periodic h₃
          (⁅leftBond h, leftBond dh⁆ + ⁅leftBond h, rightBond dh⁆ + ⁅rightBond h, leftBond dh⁆) =
      Complex.I • Chain.translationSum .periodic h₃
        (⁅leftBond h + rightBond h, ⁅leftBond h, rightBond h⁆⁆ +
          Complex.I • (⁅leftBond h, leftBond dh⁆ + ⁅leftBond h, rightBond dh⁆ +
            ⁅rightBond h, leftBond dh⁆)) := by
    simp only [Chain.translationSum, Boundary.starts, Op.embed_add, Op.embed_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_smul, Complex.I_mul_I,
      neg_one_smul, sub_eq_add_neg]
    abel
  rw [hfactor, hid]
  simp only [Chain.translationSum, Boundary.starts, Op.embed_sub, embed_leftBond h₂ h₃,
    embed_rightBond h₂ h₃, Finset.sum_sub_distrib, ← next_apply]
  rw [Equiv.sum_comp (next N) (fun j => Op.embed (Chain.shift j h₂) K), sub_self, smul_zero]

private theorem parametrized_charge_isHermitian {N : ℕ} (h₃ : 3 ≤ N) {h dh : Op (Fin 2) (Fin 2)}
    (hh : h.IsHermitian) (hdh : dh.IsHermitian) :
    (Complex.I • Chain.translationSum .periodic h₃ ⁅leftBond h, rightBond h⁆ -
      Chain.translationSum .periodic ((by decide : 2 ≤ 3).trans h₃) dh).IsHermitian := by
  have hcomm : (Complex.I • ⁅leftBond h, rightBond h⁆).IsHermitian := by
    have hl : (leftBond h).conjTranspose = leftBond h := by
      rw [leftBond, Op.embed_conjTranspose, hh.eq]
    have hr : (rightBond h).conjTranspose = rightBond h := by
      rw [rightBond, Op.embed_conjTranspose, hh.eq]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Ring.lie_def, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hl, hr]
    simp [sub_eq_add_neg, add_comm]
  have h1 := Chain.translationSum_isHermitian .periodic h₃ hcomm
  simp only [Chain.translationSum, Op.embed_smul, ← Finset.smul_sum] at h1
  have h2 := Chain.translationSum_isHermitian .periodic ((by decide : 2 ≤ 3).trans h₃) hdh
  exact h1.sub h2

/-! ### Removing the range-one residual from `h(0)` -/

private theorem site_smul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    c • Op.site M i = Op.site (c • M) i := by
  ext s t
  fin_cases i <;>
    simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, mul_assoc, mul_left_comm]

private theorem site_zero_tensor (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.site M (0 : Fin 2) = Op.tensor ![M, 1] := by
  rw [Op.site]; congr 1; funext i; fin_cases i <;> rfl

private theorem site_one_tensor (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.site M (1 : Fin 2) = Op.tensor ![1, M] := by
  rw [Op.site]; congr 1; funext i; fin_cases i <;> rfl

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

private theorem leftBond_one : leftBond (1 : Op (Fin 2) (Fin 2)) = 1 := by
  ext s t
  simp only [ReshetikhinCondition.leftBond_apply, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst; simp
  · by_cases h2 : s 2 = t 2
    · have h01 : (![s 0, s 1] : Fin 2 → Fin 2) ≠ ![t 0, t 1] := fun e => hst (funext fun i => by
        fin_cases i
        · exact congrFun e 0
        · exact congrFun e 1
        · exact h2)
      simp [hst, h2, h01]
    · simp [hst, h2]

private theorem rightBond_one : rightBond (1 : Op (Fin 2) (Fin 2)) = 1 := by
  ext s t
  simp only [ReshetikhinCondition.rightBond_apply, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst; simp
  · by_cases h0 : s 0 = t 0
    · have h12 : (![s 1, s 2] : Fin 2 → Fin 2) ≠ ![t 1, t 2] := fun e => hst (funext fun i => by
        fin_cases i
        · exact h0
        · exact congrFun e 0
        · exact congrFun e 1)
      simp [hst, h0, h12]
    · simp [hst, h0]

private theorem lie_bonds_sub_strictPart (h : Op (Fin 2) (Fin 2)) :
    ∃ A B : Op (Fin 2) (Fin 2),
      ⁅leftBond h, rightBond h⁆ - ⁅leftBond (strictPart h), rightBond (strictPart h)⁆ =
        leftBond A + rightBond B := by
  let tr₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun x y => ∑ z, h ![x, z] ![y, z]
  let tr₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun x y => ∑ z, h ![z, x] ![z, y]
  let M₀ : Matrix (Fin 2) (Fin 2) ℂ := ((2 : ℂ)⁻¹) • tr₂
  let M₁ : Matrix (Fin 2) (Fin 2) ℂ := ((2 : ℂ)⁻¹) • tr₁
  let c : ℂ := -(h.trace / (2 : ℂ) ^ 2)
  let u : Op (Fin 2) (Fin 2) := strictPart h
  have hh : h = u + Op.site M₀ (0 : Fin 2) + Op.site M₁ (1 : Fin 2) +
      c • (1 : Op (Fin 2) (Fin 2)) := by
    have hs : u = h - Op.site M₀ (0 : Fin 2) - Op.site M₁ (1 : Fin 2) -
        c • (1 : Op (Fin 2) (Fin 2)) := by
      simp only [u, strictPart, tr₂, tr₁, M₀, M₁, c, site_smul, Nat.cast_ofNat, neg_smul,
        sub_neg_eq_add]
    rw [hs]; abel
  refine ⟨⁅u, Op.site M₀ (1 : Fin 2)⁆ + ⁅Op.site M₁ (1 : Fin 2), Op.site M₀ (1 : Fin 2)⁆,
    ⁅Op.site M₁ (0 : Fin 2), u⁆, ?_⟩
  have hL : leftBond h =
      leftBond u + leftBond (Op.site M₀ (0 : Fin 2)) + leftBond (Op.site M₁ (1 : Fin 2)) +
        c • (1 : Op (Fin 2) (Fin 3)) := by
    rw [hh]
    simp only [leftBond, Op.embed_add, Op.embed_smul]
    change leftBond u + leftBond (Op.site M₀ (0 : Fin 2)) +
      leftBond (Op.site M₁ (1 : Fin 2)) + c • leftBond 1 = _
    rw [leftBond_one]; rfl
  have hR : rightBond h =
      rightBond u + rightBond (Op.site M₀ (0 : Fin 2)) + rightBond (Op.site M₁ (1 : Fin 2)) +
        c • (1 : Op (Fin 2) (Fin 3)) := by
    rw [hh]
    simp only [rightBond, Op.embed_add, Op.embed_smul]
    change rightBond u + rightBond (Op.site M₀ (0 : Fin 2)) +
      rightBond (Op.site M₁ (1 : Fin 2)) + c • rightBond 1 = _
    rw [rightBond_one]; rfl
  have hL1 (X : Op (Fin 2) (Fin 3)) : ⁅c • (1 : Op (Fin 2) (Fin 3)), X⁆ = 0 :=
    ((Commute.one_left X).smul_left c).lie_eq
  have hR1 (X : Op (Fin 2) (Fin 3)) : ⁅X, c • (1 : Op (Fin 2) (Fin 3))⁆ = 0 :=
    ((Commute.one_right X).smul_right c).lie_eq
  have hL0 (X : Op (Fin 2) (Fin 2)) : ⁅leftBond (Op.site M₀ (0 : Fin 2)), rightBond X⁆ = 0 :=
    (commute_leftBond_site_zero_rightBond M₀ X).lie_eq
  have hR1s (X : Op (Fin 2) (Fin 2)) : ⁅leftBond X, rightBond (Op.site M₁ (1 : Fin 2))⁆ = 0 :=
    (commute_leftBond_rightBond_site_one X M₁).lie_eq
  rw [hL, hR]
  simp only [add_lie, lie_add, hL1, hR1, hL0, hR1s, add_zero]
  have e1 : ⁅leftBond u, rightBond (Op.site M₀ (0 : Fin 2))⁆ =
      leftBond ⁅u, Op.site M₀ (1 : Fin 2)⁆ := by
    rw [← leftBond_site_one_eq_rightBond_site_zero]; simp only [leftBond, embed_lie]
  have e2 : ⁅leftBond (Op.site M₁ (1 : Fin 2)), rightBond u⁆ =
      rightBond ⁅Op.site M₁ (0 : Fin 2), u⁆ := by
    rw [leftBond_site_one_eq_rightBond_site_zero]; simp only [rightBond, embed_lie]
  have e3 : ⁅leftBond (Op.site M₁ (1 : Fin 2)), rightBond (Op.site M₀ (0 : Fin 2))⁆ =
      leftBond ⁅Op.site M₁ (1 : Fin 2), Op.site M₀ (1 : Fin 2)⁆ := by
    rw [← leftBond_site_one_eq_rightBond_site_zero]; simp only [leftBond, embed_lie]
  rw [e1, e2, e3]
  simp only [leftBond, Op.embed_add]
  abel

private theorem translationSum_leftBond_add_rightBond {N : ℕ} (h₃ : 3 ≤ N)
    (A B : Op (Fin 2) (Fin 2)) :
    Chain.translationSum .periodic h₃ (leftBond A + rightBond B) ∈
      Chain.rangeLE (Fin 2) .periodic N 2 := by
  have h₂ : 2 ≤ N := by omega
  have heq : Chain.translationSum .periodic h₃ (leftBond A + rightBond B) =
      Chain.translationSum .periodic h₂ A + Chain.translationSum .periodic h₂ B := by
    simp only [Chain.translationSum, Boundary.starts, Op.embed_add, Finset.sum_add_distrib,
      embed_leftBond h₂ h₃, embed_rightBond h₂ h₃, ← next_apply]
    rw [Equiv.sum_comp (next N) (fun j => Op.embed (Chain.shift j h₂) B)]
  rw [heq]
  exact Submodule.add_mem _ (Chain.translationSum_mem_rangeLE h₂ le_rfl A)
    (Chain.translationSum_mem_rangeLE h₂ le_rfl B)

/-! ### Universal nonvanishing of the three-site exchange triple -/

private theorem exists_triple_ne_zero_of_not_symm_rank_le_one {p : Parameters}
    (hnot : ¬ (p.J.IsSymm ∧ p.J.rank ≤ 1)) :
    ∃ a e d : Fin 3, triple (couplings p) (couplings p) a e d ≠ 0 := by
  by_contra hall
  push Not at hall
  have hreal : ∀ a b c d : Fin 3, p.J a b * p.J c d = p.J a c * p.J b d := by
    intro a b c d
    have h0 : p.J a 1 * p.J 2 d = p.J a 2 * p.J 1 d := by
      have hz := hall a 0 d
      simp only [triple, cross, couplings, Matrix.map_apply, Matrix.cons_val_zero] at hz
      exact sub_eq_zero.mp (by exact_mod_cast hz)
    have h1 : p.J a 2 * p.J 0 d = p.J a 0 * p.J 2 d := by
      have hz := hall a 1 d
      simp only [triple, cross, couplings, Matrix.map_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at hz
      exact sub_eq_zero.mp (by exact_mod_cast hz)
    have h2 : p.J a 0 * p.J 1 d = p.J a 1 * p.J 0 d := by
      have hz := hall a 2 d
      simp only [triple, cross, couplings, Matrix.map_apply, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hz
      exact sub_eq_zero.mp (by exact_mod_cast hz)
    fin_cases b <;> fin_cases c
    · rfl
    · exact h2
    · exact h1.symm
    · exact h2.symm
    · rfl
    · exact h0
    · exact h1
    · exact h0.symm
    · rfl
  apply hnot
  by_cases hzero : ∀ r s : Fin 3, p.J r s = 0
  · have hJ0 : p.J = 0 := Matrix.ext hzero
    refine ⟨?_, ?_⟩
    · rw [hJ0]; exact Matrix.isSymm_zero
    · simp [hJ0]
  · push Not at hzero
    obtain ⟨r, s, hrs⟩ := hzero
    have hrr : p.J r r ≠ 0 := by
      intro hz
      have e := hreal r s r s
      rw [hz, zero_mul] at e
      exact hrs (mul_self_eq_zero.mp e)
    have hsymm : p.J.IsSymm := by
      rw [symmetric_iff_entries]
      intro i j
      apply mul_left_cancel₀ hrr
      calc
        p.J r r * p.J i j = p.J r i * p.J r j := hreal r r i j
        _ = p.J r j * p.J r i := mul_comm _ _
        _ = p.J r r * p.J j i := (hreal r r j i).symm
    have hrank : p.J.rank ≤ 1 := by
      rw [rank_le_one_iff_minors]
      intro i j k l
      apply mul_left_cancel₀ (mul_ne_zero hrr hrr)
      have e1 : p.J r r * p.J i k = p.J r i * p.J r k := hreal r r i k
      have e2 : p.J r r * p.J j l = p.J r j * p.J r l := hreal r r j l
      have e3 : p.J r r * p.J i l = p.J r i * p.J r l := hreal r r i l
      have e4 : p.J r r * p.J j k = p.J r j * p.J r k := hreal r r j k
      calc
        p.J r r * p.J r r * (p.J i k * p.J j l)
            = (p.J r r * p.J i k) * (p.J r r * p.J j l) := by ring
        _ = (p.J r i * p.J r k) * (p.J r j * p.J r l) := by rw [e1, e2]
        _ = (p.J r i * p.J r l) * (p.J r j * p.J r k) := by ring
        _ = (p.J r r * p.J i l) * (p.J r r * p.J j k) := by rw [e3, e4]
        _ = p.J r r * p.J r r * (p.J i l * p.J j k) := by ring
    exact ⟨hsymm, hrank⟩

/-! ### Master exclusion transfer theorems -/

private theorem excludeParam {P : Parameters → Prop}
    (absent : FailsClaim periodic ThreeLocalConservedQuantity.criterion P)
    (hnot : ∀ p, P p → ¬ (p.J.IsSymm ∧ p.J.rank ≤ 1)) :
    FailsClaim periodic ParametrizedReshetikhinCondition.criterion P where
  nonempty := absent.nonempty
  applicable p _ :=
    ⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      fieldBondDensity p, fieldBondDensity_isBondDensity p⟩
  satisfies p hp hsat := by
    obtain ⟨ε, hε, h, hcont, hherm, hdens, hloc⟩ := hsat
    change ℝ → Op (Fin 2) (Fin 2) at h
    have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
    obtain ⟨K, hid⟩ := hloc 0 h0
    have hdh : (deriv h 0).IsHermitian := hermitian_deriv_zero hε hcont hherm
    obtain ⟨a, e, d, htriple⟩ := exists_triple_ne_zero_of_not_symm_rank_le_one (hnot p hp)
    obtain ⟨A, B, hdiff⟩ := lie_bonds_sub_strictPart (h 0)
    have hstrict : strictPart (h 0) = bondDensity p := NotApplicable.strictPart_eq_bondDensity p hdens
    apply absent.satisfies p hp
    refine ⟨6, le_rfl, fun N hN h6 => ?_⟩
    have h4 : 4 ≤ N := by omega
    have h₃ : 3 ≤ N := by omega
    have h₂ : 2 ≤ N := by omega
    let Q : Op (Fin 2) (Fin N) :=
      Complex.I • Chain.translationSum .periodic h₃ ⁅leftBond (h 0), rightBond (h 0)⁆ -
        Chain.translationSum .periodic h₂ (deriv h 0)
    refine ⟨Q, parametrized_charge_isHermitian h₃ hdens.1 hdh, ⟨?_, ?_⟩, ?_⟩
    · exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Chain.translationSum_mem_rangeLE h₃ le_rfl _))
        (Chain.rangeLE_mono (by omega : 2 ≤ 3) (Chain.translationSum_mem_rangeLE h₂ le_rfl _))
    · rw [← hdens.2 N hN h₂]
      exact commute_parametrized_charge h4 hid
    · intro hmem
      have hres :
          Q - Chain.translationSum .periodic h₃ (chargeDensity (couplings p)) ∈
            Chain.rangeLE (Fin 2) .periodic N 2 := by
        have hsub :
            Q - Chain.translationSum .periodic h₃ (chargeDensity (couplings p)) =
              Complex.I • Chain.translationSum .periodic h₃ (leftBond A + rightBond B) -
                Chain.translationSum .periodic h₂ (deriv h 0) := by
          dsimp only [Q]
          rw [translationSum_chargeDensity, ← bondDensity_eq p, ← hstrict]
          have hts :
              Chain.translationSum .periodic h₃ ⁅leftBond (h 0), rightBond (h 0)⁆ -
                Chain.translationSum .periodic h₃ ⁅leftBond (strictPart (h 0)), rightBond (strictPart (h 0))⁆ =
              Chain.translationSum .periodic h₃ (leftBond A + rightBond B) := by
            rw [← hdiff]
            simp only [Chain.translationSum, Boundary.starts, Op.embed_sub, Finset.sum_sub_distrib]
          rw [← hts, smul_sub]
          abel
        rw [hsub]
        exact Submodule.sub_mem _
          (Submodule.smul_mem _ _ (translationSum_leftBond_add_rightBond h₃ A B))
          (Chain.translationSum_mem_rangeLE h₂ le_rfl _)
      have hcharge :
          Chain.translationSum .periodic h₃ (chargeDensity (couplings p)) ∈
            Chain.rangeLE (Fin 2) .periodic N 2 := by
        have hrew :
            Chain.translationSum .periodic h₃ (chargeDensity (couplings p)) =
              Q - (Q - Chain.translationSum .periodic h₃ (chargeDensity (couplings p))) := by
          abel
        rw [hrew]
        exact Submodule.sub_mem _ hmem hres
      exact charge_not_mem_range_two htriple h4 hcharge

private theorem excludeReshetikhin {P : Parameters → Prop}
    (param : FailsClaim periodic ParametrizedReshetikhinCondition.criterion P) :
    FailsClaim periodic ReshetikhinCondition.criterion P :=
  FailsClaim.of_implies param
    Relations.ReshetikhinConditionImpliesParametrizedReshetikhinCondition.periodic
    (fun _ _ => trivial)
    (fun p hp => param.applicable p hp)

/-! ### Fourteen verified exclusion theorems (7 parametrized + 7 ordinary) -/

public theorem periodicXYInPlaneComponentParametrized :
    Tasks.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition.periodic.xyInPlaneComponent :=
  excludeParam ThreeLocalConservedQuantity.periodicXYInPlaneComponent fun _ hp ⟨_, hr⟩ => by
    have := hp.2.1; omega

public theorem periodicXXZOffAxisFieldParametrized :
    Tasks.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition.periodic.xxzOffAxisField :=
  excludeParam ThreeLocalConservedQuantity.periodicXXZOffAxisField fun _ hp ⟨_, hr⟩ => by
    have := hp.2.1; omega

public theorem periodicXYZNonzeroFieldParametrized :
    Tasks.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition.periodic.xyzNonzeroField :=
  excludeParam ThreeLocalConservedQuantity.periodicXYZNonzeroField fun _ hp ⟨_, hr⟩ => by
    have := hp.2.1; omega

public theorem periodicChiralRankOneInPlaneFieldParametrized :
    Tasks.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition.periodic.chiralRankOneInPlaneField :=
  excludeParam ThreeLocalConservedQuantity.periodicChiralRankOneInPlaneField fun _ hp ⟨hs, _⟩ =>
    hp.1 hs

public theorem periodicRankTwoDifferentKernelsParametrized :
    Tasks.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition.periodic.rankTwoDifferentKernels :=
  excludeParam ThreeLocalConservedQuantity.periodicRankTwoDifferentKernels fun _ hp ⟨_, hr⟩ => by
    have := hp.1; omega

public theorem periodicChiralRankTwoInPlaneFieldParametrized :
    Tasks.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition.periodic.chiralRankTwoInPlaneField :=
  excludeParam ThreeLocalConservedQuantity.periodicChiralRankTwoInPlaneField fun _ hp ⟨hs, _⟩ =>
    hp.1 hs

public theorem periodicChiralFullRankNonaxialParametrized :
    Tasks.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition.periodic.chiralFullRankNonaxial :=
  excludeParam ThreeLocalConservedQuantity.periodicChiralFullRankNonaxial fun _ hp ⟨hs, _⟩ =>
    hp.1 hs

public theorem periodicXYInPlaneComponentReshetikhin :
    Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition.periodic.xyInPlaneComponent :=
  excludeReshetikhin periodicXYInPlaneComponentParametrized

public theorem periodicXXZOffAxisFieldReshetikhin :
    Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition.periodic.xxzOffAxisField :=
  excludeReshetikhin periodicXXZOffAxisFieldParametrized

public theorem periodicXYZNonzeroFieldReshetikhin :
    Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition.periodic.xyzNonzeroField :=
  excludeReshetikhin periodicXYZNonzeroFieldParametrized

public theorem periodicChiralRankOneInPlaneFieldReshetikhin :
    Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition.periodic.chiralRankOneInPlaneField :=
  excludeReshetikhin periodicChiralRankOneInPlaneFieldParametrized

public theorem periodicRankTwoDifferentKernelsReshetikhin :
    Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition.periodic.rankTwoDifferentKernels :=
  excludeReshetikhin periodicRankTwoDifferentKernelsParametrized

public theorem periodicChiralRankTwoInPlaneFieldReshetikhin :
    Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition.periodic.chiralRankTwoInPlaneField :=
  excludeReshetikhin periodicChiralRankTwoInPlaneFieldParametrized

public theorem periodicChiralFullRankNonaxialReshetikhin :
    Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition.periodic.chiralFullRankNonaxial :=
  excludeReshetikhin periodicChiralFullRankNonaxialParametrized

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily
