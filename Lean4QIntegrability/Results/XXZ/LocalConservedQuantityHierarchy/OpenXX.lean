module

public import Lean4QIntegrability.Tasks.XXZ.LocalConservedQuantityHierarchy
import Lean4QIntegrability.Models.XXZ.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenMajorana
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Density
import Mathlib.Tactic.FinCases

/-! Open free-end commuting local conserved quantity hierarchy for the zero-field XX chain
(`XXZ.xx`). At `Δ = 0` and zero field, `XXZ.openFree.family p` coincides identically at every
length `N ≥ 1` with `SpinHalfNearestNeighbor.openFree.family ⟨Matrix.diagonal ![1, 1, 0], 0⟩`,
so the open-chain Majorana odd-power hierarchy applies directly with exact ranges `4, 6, 8, …`. -/

namespace Lean4QIntegrability.Results.XXZ.LocalConservedQuantityHierarchy

open Lean4QIntegrability.XXZ
open Lean4QIntegrability.LocalConservedQuantityHierarchy
open Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenMajorana

private noncomputable def xxPlanarParam : SpinHalfNearestNeighbor.Parameters :=
  ⟨Matrix.diagonal ![1, 1, 0], 0⟩

private theorem xx_hamiltonian_eq {p : XXZ.Parameters} (hp : XXZ.xx p) (N : ℕ) :
    XXZ.hamiltonian .openFree p N =
      SpinHalfNearestNeighbor.hamiltonian .openFree xxPlanarParam N := by
  have hzero : ∀ n j, p.h n j = 0 := hp.1
  have hΔ : p.Δ = 0 := hp.2
  have hzero_b : xxPlanarParam.b = 0 := rfl
  unfold XXZ.hamiltonian SpinHalfNearestNeighbor.hamiltonian
  simp only [hzero, hΔ, hzero_b, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero,
    Pi.zero_apply]
  by_cases h₂ : 2 ≤ N
  · rw [dite_eq_left h₂, Chain.translationSum, Chain.productSum, Chain.productSum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbond : SpinHalfNearestNeighbor.bondDensity xxPlanarParam =
        NoHigherLocalCharges.ZeroField.bondPair .X +
        NoHigherLocalCharges.ZeroField.bondPair .Y := by
      have hv0 : (![(1 : ℝ), 1, 0] : Fin 3 → ℝ) 0 = 1 := rfl
      have hv1 : (![(1 : ℝ), 1, 0] : Fin 3 → ℝ) 1 = 1 := rfl
      have hv2 : (![(1 : ℝ), 1, 0] : Fin 3 → ℝ) 2 = 0 := rfl
      simp only [SpinHalfNearestNeighbor.bondDensity, xxPlanarParam, Fin.sum_univ_three,
        Matrix.diagonal_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, hv0, hv1, hv2,
        Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul, add_zero, zero_add,
        SpinHalfNearestNeighbor.axis, Matrix.cons_val_zero, Matrix.cons_val_one,
        NoHigherLocalCharges.ZeroField.bondPair, PauliWord.matrix]
      congr 1
    rw [hbond, Op.embed_add, NoHigherLocalCharges.ZeroField.embed_bondPair h₂ j .X,
      NoHigherLocalCharges.ZeroField.embed_bondPair h₂ j .Y]
  · rw [dite_eq_right h₂]
    have hempty : Boundary.starts .openFree N 2 = ∅ := by
      ext j
      simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      omega
    simp [Chain.productSum, hempty]

private theorem xx_family_eq {p : XXZ.Parameters} (hp : XXZ.xx p) :
    XXZ.openFree.family p = SpinHalfNearestNeighbor.openFree.family xxPlanarParam := by
  cases p
  dsimp only [XXZ.openFree, XXZ.family, SpinHalfNearestNeighbor.openFree,
    SpinHalfNearestNeighbor.family, SpinHalfNearestNeighbor.minimumSize]
  congr 1
  funext N hN
  exact xx_hamiltonian_eq hp N

public theorem openFreeXX :
    Tasks.XXZ.LocalConservedQuantityHierarchy.openFree.xx where
  nonempty := ⟨⟨0, fun _ _ => 0⟩, fun _ _ => rfl, rfl⟩
  applicable p _ :=
    ⟨le_rfl, fun m => ⟨max 1 m, le_max_left 1 m, le_max_right 1 m⟩,
      fun N _ => XXZ.hamiltonian_isHermitian .openFree p N,
      2, 0, fun N _ _ => XXZ.hamiltonian_mem_rangeLE .openFree p N⟩
  satisfies p hp := by
    rw [xx_family_eq hp]
    have hrow (k : Fin 3) : xxPlanarParam.J 2 k = 0 := by
      fin_cases k <;> simp [xxPlanarParam]
    have hcol (k : Fin 3) : xxPlanarParam.J k 2 = 0 := by
      fin_cases k <;> simp [xxPlanarParam]
    have hb : xxPlanarParam.b = ![0, 0, 0] := by
      funext k; fin_cases k <;> rfl
    have hdet : (stepBlock (xxPlanarParam.J 0 0) (xxPlanarParam.J 0 1)
        (xxPlanarParam.J 1 0) (xxPlanarParam.J 1 1)).det ≠ 0 := by
      simp [xxPlanarParam, stepBlock, Matrix.det_fin_two]
    exact openPlanar_satisfies hrow hcol hb (Or.inl hdet)

end Lean4QIntegrability.Results.XXZ.LocalConservedQuantityHierarchy
