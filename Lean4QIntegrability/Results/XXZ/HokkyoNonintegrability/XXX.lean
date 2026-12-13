module

public import Lean4QIntegrability.Tasks.XXZ.HokkyoNonintegrability
import Lean4QIntegrability.Models.XXZ.Lemmas
import Lean4QIntegrability.Models.XXZ.ParameterMap
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Periodic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Applicable
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Translation
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Density
import Mathlib.Tactic.FinCases

/-! At zero field and `Δ = 1`, the periodic XXZ Hamiltonian agrees from `N ≥ 2` with the
isotropic full-rank spin-1/2 chain (`J = I`, `b = 0`). Transporting full-rank Hokkyo
applicability and combining it with the verified failure of `NoHigherLocalCharges` refutes
`HokkyoNonintegrability` on `XXZ.xxx`. -/

namespace Lean4QIntegrability.Results.XXZ.HokkyoNonintegrability

open Lean4QIntegrability.XXZ
open Lean4QIntegrability.HokkyoNonintegrability
open Lean4QIntegrability.SpinHalfNearestNeighbor (bondDensity axis)
open NoHigherLocalCharges.ZeroField

private theorem bond_eq (p : Parameters) :
    bondDensity (toSpinHalfNearestNeighbor p) = density p.Δ := by
  have pair (a : Pauli) : PauliString.toOp ![a, a] = bondPair a := by
    change PauliString.toOp ![a, a] = PauliString.toOp (fun _ : Fin 2 => a)
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [bondDensity, toSpinHalfNearestNeighbor, axis, Fin.sum_univ_three,
    Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero, zero_add,
    pair, density]
  rfl

private theorem agree {p : Parameters} (hp : zeroField p) {N : ℕ} (h : 2 ≤ N) :
    XXZ.hamiltonian .periodic p N =
      SpinHalfNearestNeighbor.hamiltonian .periodic (toSpinHalfNearestNeighbor p) N := by
  rw [hamiltonian_eq_translationSum hp h, SpinHalfNearestNeighbor.hamiltonian,
    dite_eq_left h, bond_eq]
  simp [toSpinHalfNearestNeighbor]

private theorem translationInvariant_xxz {p : Parameters} (hp : zeroField p) {N : ℕ} (hN : 1 ≤ N) :
    TranslationInvariant (XXZ.hamiltonian .periodic p N) := by
  by_cases h₂ : 2 ≤ N
  · rw [hamiltonian_eq_translationSum hp h₂]
    exact Lean4QIntegrability.HokkyoNonintegrability.translationInvariant_sum h₂ (density p.Δ)
  · have h1 : N = 1 := by omega
    subst h1
    intro s t
    have hs : (fun j : Fin 1 => s (Chain.offset j 1)) = s := by
      funext j; exact congrArg s (Subsingleton.elim _ _)
    have ht : (fun j : Fin 1 => t (Chain.offset j 1)) = t := by
      funext j; exact congrArg t (Subsingleton.elim _ _)
    rw [hs, ht]

private theorem xxx_applicable {p : Parameters} (hp : xxx p) :
    Applicable (XXZ.periodic.family p) := by
  let q := toSpinHalfNearestNeighbor p
  have hdet : q.J.det ≠ 0 := by
    change (Matrix.diagonal ![(1 : ℝ), 1, p.Δ]).det ≠ 0
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simp [hp.2]
  obtain ⟨_, _, _, h, u, hdens, hstrict, hinj, B₂, h₆, hunique⟩ :=
    SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.applicable_of_det hdet
  refine ⟨le_rfl, fun m => ⟨max 1 m, le_max_left 1 m, le_max_right 1 m⟩,
    fun N hN => ⟨XXZ.hamiltonian_isHermitian .periodic p N, translationInvariant_xxz hp.1 hN⟩,
    h, u, ?_, hstrict, hinj, B₂, h₆, ?_⟩
  · refine ⟨hdens.1, fun N _ h₂ => ?_⟩
    change Chain.translationSum .periodic h₂ h = XXZ.hamiltonian .periodic p N
    rw [agree hp.1 h₂]
    exact hdens.2 N h₂ h₂
  · intro N _ hB (X : Op (Fin 2) (Fin N))
    have h₂ : 2 ≤ N := (by decide : 2 ≤ 6).trans (h₆.trans hB)
    change (X ∈ Chain.rangeLE (Fin 2) .periodic N 2 ∧
        (∀ Y ∈ Chain.rangeLE (Fin 2) .periodic N 1, Orthogonal Y X) ∧
        ⁅XXZ.hamiltonian .periodic p N, X⁆ ∈ Chain.rangeLE (Fin 2) .periodic N 2) ↔ _
    rw [agree hp.1 h₂]
    exact hunique N h₂ hB X

public theorem periodicXXX :
    Tasks.XXZ.HokkyoNonintegrability.periodic.xxx where
  nonempty := ⟨⟨1, fun _ _ => 0⟩, fun _ _ => rfl, rfl⟩
  applicable _ hp := xxx_applicable hp
  satisfies p hp hok :=
    NoHigherLocalCharges.periodicZeroField.satisfies p hp.1
      (Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.periodic
        (XXZ.periodic.family p) trivial
        (xxx_applicable hp)
        hok).2

end Lean4QIntegrability.Results.XXZ.HokkyoNonintegrability
