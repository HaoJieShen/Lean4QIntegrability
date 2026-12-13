module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Uniaxial
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial.Bonds
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial.Charge
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial.Torque
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.HokkyoDensity
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Translation
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.Field
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField.Field
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYNormalField.Field
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable.StrictPart
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Periodic `GeneralizedReshetikhinCondition` proofs with zero two-site correction (`A = 0`)
on all five spin-1/2 subdomains where the pure boost charge `i ∑_j [u_j, u_{j+1}]` commutes
with the full Hamiltonian: `xxx`, `xxzAxialField`, `xyzZeroField`, `xyNormalField`, and
`chiralFullRankAxial`. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart charge)
open NoHigherLocalCharges.XYZZeroField
open NoHigherLocalCharges.XXZAxialField (zeeman fieldVector hamiltonian_eq)
open NoHigherLocalCharges.RankTwoDifferentKernels (hokkyoDensity hokkyoDensity_isBondDensity)
open NotApplicable (strictPart_eq_bondDensity)
open Results.XXZ.NoHigherLocalCharges.ZeroField (commute_translationSum_lie_bonds)

/-- Any spin-1/2 chain with a nonzero exchange entry lies in the scope of
`GeneralizedReshetikhinCondition`. -/
public theorem applicable_of_entry_ne_zero {p : Parameters} {α β : Fin 3} (hne : p.J α β ≠ 0) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.criterion.applicable (periodic.family p) := by
  refine ⟨le_rfl, fun m => ⟨max m 2, le_max_right m 2, le_max_left m 2⟩, fun N hN => ?_,
    hokkyoDensity p, hokkyoDensity_isBondDensity p, ?_⟩
  · refine ⟨hamiltonian_isHermitian .periodic p N, ?_⟩
    have hH : hamiltonian .periodic p N = Chain.translationSum .periodic hN (hokkyoDensity p) :=
      ((hokkyoDensity_isBondDensity p).2 N hN hN).symm
    change HokkyoNonintegrability.TranslationInvariant (hamiltonian .periodic p N)
    rw [hH]
    exact HokkyoNonintegrability.translationInvariant_sum hN (hokkyoDensity p)
  · have hsp : strictPart (hokkyoDensity p) = bondDensity p :=
      strictPart_eq_bondDensity p (hokkyoDensity_isBondDensity p)
    change strictPart (hokkyoDensity p) ≠ 0
    rw [hsp, bondDensity_eq]
    intro h0
    have hnot := exchange_not_mem_range_one (A := couplings p) (α := α) (β := β)
      (Complex.ofReal_ne_zero.mpr hne) (le_rfl : 3 ≤ 3)
    apply hnot
    rw [h0]
    have hz : Chain.translationSum .periodic (by decide : 2 ≤ 3) (0 : Op (Fin 2) (Fin 2)) = 0 := by
      simp [Chain.translationSum]
    rw [hz]
    exact Submodule.zero_mem _

private theorem zero_correction_satisfies {p : Parameters}
    (hcomm : ∀ {N : ℕ} (h₄ : 4 ≤ N),
      Commute (hamiltonian .periodic p N)
        (Chain.translationSum .periodic (show 3 ≤ N by omega) (chargeDensity (couplings p))))
    (htriple : ∃ a e d, triple (couplings p) (couplings p) a e d ≠ 0) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  intro h hdens
  let h' : Op (Fin 2) (Fin 2) := h
  have hu : strictPart h' = bondDensity p := strictPart_eq_bondDensity p hdens
  obtain ⟨a, e, d, hne⟩ := htriple
  refine ⟨(0 : Op (Fin 2) (Fin 2)), Matrix.isHermitian_zero, 6, le_rfl, fun N _ hB => ?_⟩
  have h₄ : 4 ≤ N := by omega
  have h₃ : 3 ≤ N := (by decide : 3 ≤ 6).trans (le_rfl.trans hB)
  have hQ : charge h₃ (strictPart h') (0 : Op (Fin 2) (Fin 2)) =
      Chain.translationSum .periodic h₃ (chargeDensity (couplings p)) := by
    change Complex.I • Chain.translationSum .periodic h₃ ⁅ReshetikhinCondition.leftBond (strictPart h'),
        ReshetikhinCondition.rightBond (strictPart h')⁆ +
      Chain.translationSum .periodic ((by decide : 2 ≤ 3).trans h₃) (0 : Op (Fin 2) (Fin 2)) = _
    have hz : Chain.translationSum .periodic ((by decide : 2 ≤ 3).trans h₃)
        (0 : Op (Fin 2) (Fin 2)) = 0 := by
      simp [Chain.translationSum]
    rw [hz, add_zero, hu, bondDensity_eq, ← translationSum_chargeDensity]
  change charge h₃ (strictPart h') (0 : Op (Fin 2) (Fin 2)) ∈ Chain.rangeLE (Fin 2) .periodic N 3 ∧
    charge h₃ (strictPart h') (0 : Op (Fin 2) (Fin 2)) ∉ Chain.rangeLE (Fin 2) .periodic N 2 ∧
    Commute (hamiltonian .periodic p N) (charge h₃ (strictPart h') (0 : Op (Fin 2) (Fin 2)))
  rw [hQ]
  exact ⟨Chain.translationSum_mem_rangeLE h₃ le_rfl _,
    charge_not_mem_range_two hne h₄, hcomm h₄⟩

/-! ### 1. Isotropic exchange (`xxx`) -/

private noncomputable def xxxWitness : Parameters := ⟨1, 0⟩

private theorem xxxWitness_mem : xxx xxxWitness :=
  (full_rank_scalar_iff xxxWitness).mpr ⟨1, one_ne_zero, (one_smul ℝ _).symm⟩

public theorem periodicXXX :
    Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.periodic.xxx where
  nonempty := ⟨xxxWitness, xxxWitness_mem⟩
  applicable p hp := by
    obtain ⟨α, β, hne⟩ := rank_pos_iff_entry.mp (by rw [hp.2.1]; decide : 0 < p.J.rank)
    exact applicable_of_entry_ne_zero hne
  satisfies p hp := by
    obtain ⟨a, nonzero, scalar⟩ := (full_rank_scalar_iff p).mp hp
    have isotropic := NoHigherLocalCharges.XXX.couplings_scalar scalar
    apply zero_correction_satisfies
    · intro N h₄
      have h₃ : 3 ≤ N := by omega
      rw [NoHigherLocalCharges.XXX.hamiltonian_eq_exchange_add_field p (by omega)]
      refine Commute.add_left ?_ (NoHigherLocalCharges.XXX.commute_field_charge isotropic h₃)
      rw [translationSum_chargeDensity]
      exact (commute_translationSum_lie_bonds h₄
        (exchange_localIdentity (couplings_isSymm hp.1))).smul_right _
    · refine ⟨0, 2, 1, ?_⟩
      rw [isotropic, NoHigherLocalCharges.XXX.triple_scalar]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr nonzero) (Complex.ofReal_ne_zero.mpr nonzero)

/-! ### 2. Uniaxial symmetric exchange with axial field (`xxzAxialField`) -/

private noncomputable def axialWitness : Parameters :=
  ⟨axialMatrix 1 2 (Pi.single 2 1), Pi.single 2 1⟩

private theorem axialWitness_mem : xxzAxialField axialWitness := by
  have unit : dotProduct (Pi.single 2 1 : Fin 3 → ℝ) (Pi.single 2 1) = 1 := by simp
  have ne : (1 : ℝ) ≠ 2 := by norm_num
  obtain ⟨symm, rank, count⟩ := (uniaxial_iff axialWitness).mpr
    ⟨1, 2, _, one_ne_zero, two_ne_zero, ne, unit, rfl⟩
  exact ⟨symm, rank, count,
    (fieldOnSimpleAxis_iff_multiple axialWitness unit ne rfl).mpr ⟨1, fun i => by
      simp [axialWitness]⟩⟩

public theorem periodicXXZAxialField :
    Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.periodic.xxzAxialField where
  nonempty := ⟨axialWitness, axialWitness_mem⟩
  applicable p hp := by
    obtain ⟨α, β, hne⟩ := rank_pos_iff_entry.mp (by rw [hp.2.1]; decide : 0 < p.J.rank)
    exact applicable_of_entry_ne_zero hne
  satisfies p hp := by
    have hzero := NoHigherLocalCharges.XXZAxialField.torque_eq_zero hp
    apply zero_correction_satisfies
    · intro N h₄
      have h₃ : 3 ≤ N := by omega
      rw [hamiltonian_eq p (by omega), translationSum_chargeDensity]
      exact ((commute_translationSum_lie_bonds h₄
        (exchange_localIdentity (couplings_isSymm hp.1))).add_left
        (NoHigherLocalCharges.XXZAxialField.commute_translationSum_site_lie_bonds h₃
          (NoHigherLocalCharges.XXZAxialField.commute_zeeman_exchange hzero))).smul_right _
    · obtain ⟨e, hne⟩ := exists_triple_ne_zero hp.1 hp.2.1
      exact ⟨0, e, 1, hne⟩

/-! ### 3. Zero-field XYZ chain (`xyzZeroField`) -/

public theorem periodicXYZZeroField :
    Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.periodic.xyzZeroField where
  nonempty := NoHigherLocalCharges.periodicXYZZeroField.nonempty
  applicable p hp := by
    obtain ⟨α, β, hne⟩ := rank_pos_iff_entry.mp (by rw [hp.2.1]; decide : 0 < p.J.rank)
    exact applicable_of_entry_ne_zero hne
  satisfies p hp := by
    apply zero_correction_satisfies
    · intro N h₄
      rw [hamiltonian_eq_translationSum hp.2.2.2 (by omega), translationSum_chargeDensity]
      exact (commute_translationSum_lie_bonds h₄
        (exchange_localIdentity (couplings_isSymm hp.1))).smul_right _
    · obtain ⟨e, hne⟩ := exists_triple_ne_zero hp.1 hp.2.1
      exact ⟨0, e, 1, hne⟩

/-! ### 4. Normal-field XY chain (`xyNormalField`) -/

private noncomputable def xyWitness : Parameters :=
  ⟨Matrix.diagonal ![1, 1, 0], Pi.single 2 1⟩

private theorem xyWitness_mem : xyNormalField xyWitness := by
  refine ⟨Matrix.isSymm_diagonal _, rank_two_iff_minor_and_det.mpr ⟨?_, ?_⟩, ?_⟩
  · exact ⟨0, 1, 0, 1, by norm_num [xyWitness, Matrix.diagonal]⟩
  · simp [xyWitness, Matrix.det_diagonal, Fin.prod_univ_three]
  · ext i
    fin_cases i <;> simp [xyWitness, Matrix.col, Matrix.diagonal]

private theorem nonzero_triple_symm_rank_two {p : Parameters} (symm : p.J.IsSymm)
    (rank : p.J.rank = 2) : ∃ a e d, triple (couplings p) (couplings p) a e d ≠ 0 := by
  obtain ⟨⟨a, d, k, l, minor⟩, -⟩ := rank_two_iff_minor_and_det.mp rank
  by_contra! zero
  have column : (fun c => couplings p c d) = couplings p d :=
    funext ((couplings_isSymm symm).apply d)
  have van (e : Fin 3) : cross (couplings p a) (couplings p d) e = 0 := by
    simpa only [triple, column] using zero a e d
  have x := van 0
  have y := van 1
  have z := van 2
  simp [cross, couplings, sub_eq_zero] at x y z
  norm_cast at x y z
  apply minor
  fin_cases k <;> fin_cases l <;> first | rfl | assumption | symm; assumption

public theorem periodicXYNormalField :
    Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.periodic.xyNormalField where
  nonempty := ⟨xyWitness, xyWitness_mem⟩
  applicable p hp := by
    obtain ⟨α, β, hne⟩ := rank_pos_iff_entry.mp (by rw [hp.2.1]; decide : 0 < p.J.rank)
    exact applicable_of_entry_ne_zero hne
  satisfies p hp := by
    apply zero_correction_satisfies
    · intro N h₄
      have h₃ : 3 ≤ N := by omega
      rw [hamiltonian_eq p (by omega)]
      refine Commute.add_left ?_ (NoHigherLocalCharges.XYNormalField.field_commutes hp h₃)
      rw [translationSum_chargeDensity]
      exact (commute_translationSum_lie_bonds h₄
        (exchange_localIdentity (couplings_isSymm hp.1))).smul_right _
    · exact nonzero_triple_symm_rank_two hp.1 hp.2.1

/-! ### 5. Full-rank normal chiral exchange with axial field (`chiralFullRankAxial`) -/

private noncomputable def chiralWitness : Parameters :=
  ⟨!![0, -1, 0; 1, 0, 0; 0, 0, 1], ![0, 0, 1]⟩

private theorem chiralWitness_mem : chiralFullRankAxial chiralWitness := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have e := h.apply 0 1
    norm_num [chiralWitness] at e
  · norm_num [chiralWitness, Matrix.det_fin_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [chiralWitness, Matrix.mul_apply, Fin.sum_univ_three]
  · funext i
    fin_cases i <;> norm_num [chiralWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

public theorem periodicChiralFullRankAxial :
    Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.periodic.chiralFullRankAxial where
  nonempty := ⟨chiralWitness, chiralWitness_mem⟩
  applicable p hp := by
    have hrank : p.J.rank = 3 := rank_three_iff_det_ne_zero.mpr hp.2.1
    obtain ⟨α, β, hne⟩ := rank_pos_iff_entry.mp (by rw [hrank]; decide : 0 < p.J.rank)
    exact applicable_of_entry_ne_zero hne
  satisfies p hp := by
    have normal : Commute (couplings p) (couplings p).transpose := by
      ext i j
      have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hp.2.2.1
      simpa [couplings, Matrix.mul_apply, Fin.sum_univ_three] using congrArg Complex.ofReal h
    have det : (couplings p).det ≠ 0 := by
      change (Complex.ofRealHom.mapMatrix p.J).det ≠ 0
      rw [← Complex.ofRealHom.map_det]
      exact Complex.ofReal_ne_zero.mpr hp.2.1
    apply zero_correction_satisfies
    · intro N h₄
      have h₃ : 3 ≤ N := by omega
      rw [hamiltonian_eq p (by omega), translationSum_chargeDensity]
      exact ((commute_translationSum_lie_bonds h₄
        (NoHigherLocalCharges.ChiralFullRankAxial.normal_localIdentity normal)).add_left
        (NoHigherLocalCharges.XXZAxialField.commute_translationSum_site_lie_bonds h₃
          (NoHigherLocalCharges.XXZAxialField.commute_zeeman_exchange
            (NoHigherLocalCharges.ChiralFullRankAxial.torque_eq_zero hp)))).smul_right _
    · obtain ⟨e, d, hne⟩ := NoHigherLocalCharges.ChiralFullRankAxial.triple_of_det det
      exact ⟨0, e, d, hne⟩

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition
