module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily.Common
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Proof of `ReshetikhinCondition` on the periodic transverse-field Ising subdomain
`isingTransverse` (`J = c u uᵀ` with `u · b = 0`, `b ≠ 0`) using the symmetric bond density
`h = c (S ⊗ S) + (1/2) (F ⊗ 1 + 1 ⊗ F)` and the two-site witness
`K = c (SF ⊗ SF + 2 ‖b‖² (S ⊗ S))`. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity LocalIdentity leftBond rightBond)
open Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField (next next_apply)

private noncomputable def symFieldBondDensity (p : Parameters) : Op (Fin 2) (Fin 2) :=
  bondDensity p + (2⁻¹ : ℂ) • (Op.site (axisMatrix p.b) 0 + Op.site (axisMatrix p.b) 1)

private theorem site_zero_tensor (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.site M (0 : Fin 2) = Op.tensor ![M, 1] := by
  rw [Op.site]; congr 1; funext i; fin_cases i <;> rfl

private theorem site_one_tensor (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.site M (1 : Fin 2) = Op.tensor ![1, M] := by
  rw [Op.site]; congr 1; funext i; fin_cases i <;> rfl

private theorem embed_shift_site_one {N : ℕ} (h₂ : 2 ≤ N) (j : Fin N)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.embed (Chain.shift j h₂) (Op.site M 1) = Op.site M (Chain.offset j 1) := by
  have h1 : Chain.shift j h₂ 1 = Chain.offset j 1 := rfl
  have h01 : Chain.shift j h₂ 0 ≠ Chain.offset j 1 := fun heq =>
    (Chain.shift j h₂).injective.ne (by decide : (0 : Fin 2) ≠ 1) (heq.trans h1.symm)
  ext s t
  simp only [Op.embed_apply, Op.site, Op.tensor_apply, Fin.prod_univ_two, Function.comp_apply,
    h1, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  by_cases hall : ∀ i : Fin N, i ≠ Chain.offset j 1 → s i = t i
  · have hc : ∀ i : Fin N, (∀ a : Fin 2, Chain.shift j h₂ a ≠ i) → s i = t i :=
      fun i hi => hall i fun h => hi 1 (h1.trans h.symm)
    have h0 : s (Chain.shift j h₂ 0) = t (Chain.shift j h₂ 0) := hall _ h01
    rw [ite_eq_left hc, h0, Matrix.one_apply_eq, one_mul,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (Chain.offset j 1)), Function.update_self]
    have hprod : ∏ i ∈ Finset.univ.erase (Chain.offset j 1),
        Function.update (fun _ : Fin N => (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (Chain.offset j 1) M i (s i) (t i) = 1 :=
      Finset.prod_eq_one fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
          hall i (Finset.ne_of_mem_erase hi), Matrix.one_apply_eq]
    rw [hprod, mul_one]
  · push Not at hall
    obtain ⟨i, hij, hne⟩ := hall
    symm
    have hr : ∏ k : Fin N,
        Function.update (fun _ : Fin N => (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (Chain.offset j 1) M k (s k) (t k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [Function.update_of_ne hij, Matrix.one_apply_ne hne])
    rw [hr]
    by_cases hi0 : i = Chain.shift j h₂ 0
    · rw [hi0] at hne
      split_ifs
      · rw [Matrix.one_apply_ne hne, zero_mul]
      · rfl
    · have hnc : ¬ ∀ k : Fin N, (∀ a : Fin 2, Chain.shift j h₂ a ≠ k) → s k = t k := fun hc =>
        hne (hc i fun a ha => by
          match a with
          | 0 => exact hi0 ha.symm
          | 1 => exact hij (ha.symm.trans h1))
      rw [ite_eq_right hnc]

private theorem symFieldBondDensity_isBondDensity (p : Parameters) :
    IsBondDensity (periodic.family p) (symFieldBondDensity p) := by
  refine ⟨?_, ?_⟩
  · refine (bondDensity_isHermitian p).add ?_
    have h0 : (Op.site (axisMatrix p.b) (0 : Fin 2)).IsHermitian := by
      rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
      congr 1; funext i; fin_cases i <;> simp [(axisMatrix_isHermitian p.b).eq]
    have h1 : (Op.site (axisMatrix p.b) (1 : Fin 2)).IsHermitian := by
      rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
      congr 1; funext i; fin_cases i <;> simp [(axisMatrix_isHermitian p.b).eq]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (h0.add h1).eq]
    simp
  · intro N hN h₂
    have hfield :
        Chain.translationSum .periodic h₂ (fieldBondDensity p) = (periodic.family p).hamiltonian N hN :=
      (fieldBondDensity_isBondDensity p).2 N hN h₂
    have hshift :
        (∑ j : Fin N, Op.site (axisMatrix p.b) (Chain.offset j 1)) =
          ∑ j : Fin N, Op.site (axisMatrix p.b) j := by
      simpa only [← next_apply] using
        Equiv.sum_comp (next N) (fun j => Op.site (axisMatrix p.b) j)
    rw [← hfield]
    change Chain.translationSum .periodic h₂ (symFieldBondDensity p) =
      Chain.translationSum .periodic h₂ (fieldBondDensity p)
    simp only [symFieldBondDensity, fieldBondDensity, Chain.translationSum, Boundary.starts,
      Op.embed_add, Op.embed_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      embed_shift_site_zero h₂, embed_shift_site_one h₂, hshift]
    congr 1
    ext s t
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private theorem axisMatrix_mul_self (v : Fin 3 → ℝ) :
    axisMatrix v * axisMatrix v = ((v 0 * v 0 + v 1 * v 1 + v 2 * v 2 : ℝ) : ℂ) • 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [axisMatrix, axis, Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  · linear_combination -((v 1 : ℂ) ^ 2) * Complex.I_sq
  · ring
  · ring
  · linear_combination -((v 1 : ℂ) ^ 2) * Complex.I_sq

private theorem axisMatrix_anticomm {u v : Fin 3 → ℝ}
    (horth : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0) :
    axisMatrix u * axisMatrix v = -(axisMatrix v * axisMatrix u) := by
  have hc : (u 0 : ℂ) * (v 0 : ℂ) + (u 1 : ℂ) * (v 1 : ℂ) + (u 2 : ℂ) * (v 2 : ℂ) = 0 := by
    exact_mod_cast horth
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [axisMatrix, axis, Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  · linear_combination 2 * hc - 2 * (u 1 : ℂ) * (v 1 : ℂ) * Complex.I_sq
  · ring
  · ring
  · linear_combination 2 * hc - 2 * (u 1 : ℂ) * (v 1 : ℂ) * Complex.I_sq

private theorem tensor3_mul (A B C D E F : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.tensor ![A, B, C] * Op.tensor ![D, E, F] = Op.tensor ![A * D, B * E, C * F] := by
  rw [Op.tensor_mul]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem tensor3_smul_mid (c : ℂ) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.tensor ![A, c • B, C] = c • Op.tensor ![A, B, C] := by
  ext s t
  simp [Op.tensor_apply, Fin.prod_univ_three, mul_assoc, mul_left_comm]

private theorem tensor3_smul_left (c : ℂ) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.tensor ![c • A, B, C] = c • Op.tensor ![A, B, C] := by
  ext s t
  simp [Op.tensor_apply, Fin.prod_univ_three, mul_assoc]

private theorem tensor3_smul_right (c : ℂ) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.tensor ![A, B, c • C] = c • Op.tensor ![A, B, C] := by
  ext s t
  simp [Op.tensor_apply, Fin.prod_univ_three, mul_assoc, mul_left_comm]

private theorem tensor3_neg_left (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.tensor ![-A, B, C] = -Op.tensor ![A, B, C] := by
  simpa using tensor3_smul_left (-1) A B C

private theorem tensor3_neg_mid (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.tensor ![A, -B, C] = -Op.tensor ![A, B, C] := by
  simpa using tensor3_smul_mid (-1) A B C

private theorem tensor3_neg_right (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.tensor ![A, B, -C] = -Op.tensor ![A, B, C] := by
  simpa using tensor3_smul_right (-1) A B C

private theorem transverse_localIdentity (c u2 b2 : ℂ) (S F : Matrix (Fin 2) (Fin 2) ℂ)
    (hSS : S * S = u2 • 1) (hFF : F * F = b2 • 1) (hanti : F * S = -(S * F)) :
    LocalIdentity
      (c • Op.tensor ![S, S] + (2⁻¹ : ℂ) • (Op.tensor ![F, 1] + Op.tensor ![1, F]))
      (c • (Op.tensor ![S * F, S * F] + (2 * b2) • Op.tensor ![S, S])) := by
  have hS_SF : S * (S * F) = u2 • F := by
    rw [← Matrix.mul_assoc, hSS, Matrix.smul_mul, Matrix.one_mul]
  have hSF_S : (S * F) * S = -(u2 • F) := by
    rw [Matrix.mul_assoc, hanti, Matrix.mul_neg, ← Matrix.mul_assoc, hSS, Matrix.smul_mul,
      Matrix.one_mul]
  have hF_SF : F * (S * F) = -(b2 • S) := by
    rw [← Matrix.mul_assoc, hanti, Matrix.neg_mul, Matrix.mul_assoc, hFF, Matrix.mul_smul,
      Matrix.mul_one]
  have hSF_F : (S * F) * F = b2 • S := by
    rw [Matrix.mul_assoc, hFF, Matrix.mul_smul, Matrix.mul_one]
  let h : Op (Fin 2) (Fin 2) :=
    c • Op.tensor ![S, S] + (2⁻¹ : ℂ) • (Op.tensor ![F, 1] + Op.tensor ![1, F])
  let K : Op (Fin 2) (Fin 2) :=
    c • (Op.tensor ![S * F, S * F] + (2 * b2) • Op.tensor ![S, S])
  have hL : leftBond h =
      c • Op.tensor ![S, S, 1] + (2⁻¹ : ℂ) • (Op.tensor ![F, 1, 1] + Op.tensor ![1, F, 1]) := by
    simp only [h, leftBond, Op.embed_add, Op.embed_smul]
    change c • leftBond (Op.tensor ![S, S]) +
        (2⁻¹ : ℂ) • (leftBond (Op.tensor ![F, 1]) + leftBond (Op.tensor ![1, F])) = _
    rw [leftBond_tensor, leftBond_tensor, leftBond_tensor]
  have hR : rightBond h =
      c • Op.tensor ![1, S, S] + (2⁻¹ : ℂ) • (Op.tensor ![1, F, 1] + Op.tensor ![1, 1, F]) := by
    simp only [h, rightBond, Op.embed_add, Op.embed_smul]
    change c • rightBond (Op.tensor ![S, S]) +
        (2⁻¹ : ℂ) • (rightBond (Op.tensor ![F, 1]) + rightBond (Op.tensor ![1, F])) = _
    rw [rightBond_tensor, rightBond_tensor, rightBond_tensor]
  have hKL : leftBond K =
      c • (Op.tensor ![S * F, S * F, 1] + (2 * b2) • Op.tensor ![S, S, 1]) := by
    simp only [K, leftBond, Op.embed_add, Op.embed_smul]
    change c • (leftBond (Op.tensor ![S * F, S * F]) + (2 * b2) • leftBond (Op.tensor ![S, S])) = _
    rw [leftBond_tensor, leftBond_tensor]
  have hKR : rightBond K =
      c • (Op.tensor ![1, S * F, S * F] + (2 * b2) • Op.tensor ![1, S, S]) := by
    simp only [K, rightBond, Op.embed_add, Op.embed_smul]
    change c • (rightBond (Op.tensor ![S * F, S * F]) + (2 * b2) • rightBond (Op.tensor ![S, S])) = _
    rw [rightBond_tensor, rightBond_tensor]
  have hcomm : ⁅leftBond h, rightBond h⁆ =
      c • (Op.tensor ![S, S * F, 1] - Op.tensor ![1, S * F, S]) := by
    rw [hL, hR, Ring.lie_def]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, tensor3_mul,
      Matrix.one_mul, Matrix.mul_one, hanti, tensor3_neg_mid, smul_add, smul_neg, smul_smul]
    module
  change ⁅leftBond h + rightBond h, ⁅leftBond h, rightBond h⁆⁆ = rightBond K - leftBond K
  rw [hcomm, hL, hR, hKL, hKR, Ring.lie_def]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, tensor3_mul,
    Matrix.one_mul, Matrix.mul_one, hSS, hanti, hS_SF, hSF_S, hF_SF, hSF_F,
    tensor3_smul_left, tensor3_smul_mid, tensor3_smul_right,
    tensor3_neg_left, tensor3_neg_mid, tensor3_neg_right, smul_add, smul_sub, smul_neg, smul_smul]
  module

public theorem periodicIsingTransverseReshetikhin :
    Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition.periodic.isingTransverse where
  nonempty := ⟨⟨ezOuter, ![1, 0, 0]⟩, ezOuter_isSymm, ezOuter_rank,
    fun v => by
      simp [ezOuter, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three],
    fun h => by have := congrFun h 0; norm_num at this⟩
  applicable p _ :=
    ⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      symFieldBondDensity p, symFieldBondDensity_isBondDensity p⟩
  satisfies p hp := by
    obtain ⟨hsymm, hrank, hperp, _⟩ := hp
    obtain ⟨c, u, α, hc, hα, hJ⟩ := rankOne_factor hsymm hrank
    have hcols := (fieldPerpImage_iff_columns p).mp hperp α
    have horth : u 0 * p.b 0 + u 1 * p.b 1 + u 2 * p.b 2 = 0 := by
      have hfac : (u 0 * p.b 0 + u 1 * p.b 1 + u 2 * p.b 2) * (c * u α) = 0 := by
        calc
          (u 0 * p.b 0 + u 1 * p.b 1 + u 2 * p.b 2) * (c * u α)
              = p.b 0 * p.J 0 α + p.b 1 * p.J 1 α + p.b 2 * p.J 2 α := by
                simp only [hJ]; ring
          _ = 0 := hcols
      exact (mul_eq_zero.mp hfac).resolve_right (mul_ne_zero hc hα)
    have horth' : p.b 0 * u 0 + p.b 1 * u 1 + p.b 2 * u 2 = 0 := by
      linarith
    have hdens : symFieldBondDensity p =
        (c : ℂ) • Op.tensor ![axisMatrix u, axisMatrix u] +
          (2⁻¹ : ℂ) • (Op.tensor ![axisMatrix p.b, 1] + Op.tensor ![1, axisMatrix p.b]) := by
      dsimp only [symFieldBondDensity]
      rw [bondDensity_eq_rankOne hJ, site_zero_tensor, site_one_tensor]
    refine ⟨symFieldBondDensity p, symFieldBondDensity_isBondDensity p,
      (c : ℂ) • (Op.tensor ![axisMatrix u * axisMatrix p.b, axisMatrix u * axisMatrix p.b] +
        (2 * ((p.b 0 * p.b 0 + p.b 1 * p.b 1 + p.b 2 * p.b 2 : ℝ) : ℂ)) •
          Op.tensor ![axisMatrix u, axisMatrix u]), ?_⟩
    rw [hdens]
    exact transverse_localIdentity (c : ℂ)
      ((u 0 * u 0 + u 1 * u 1 + u 2 * u 2 : ℝ) : ℂ)
      ((p.b 0 * p.b 0 + p.b 1 * p.b 1 + p.b 2 * p.b 2 : ℝ) : ℂ)
      (axisMatrix u) (axisMatrix p.b)
      (axisMatrix_mul_self u) (axisMatrix_mul_self p.b) (axisMatrix_anticomm horth')

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily
