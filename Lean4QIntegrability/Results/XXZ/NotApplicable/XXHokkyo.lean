module

public import Lean4QIntegrability.Tasks.XXZ.HokkyoNonintegrability
import Lean4QIntegrability.Models.XXZ.ParameterMap
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable.PlanarHokkyo
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable.StrictPart
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Density
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! On every ring of length `N ≥ 2`, the periodic zero-field XX chain (`Δ = 0`) agrees with
the spin-1/2 chain at `J = diag(1, 1, 0)` and `b = 0`. Since `e_z` lies in the common kernel
of `J` and `Jᵀ`, two-local uniqueness fails and `HokkyoNonintegrability` is out of scope. -/

namespace Lean4QIntegrability.Results.XXZ.NotApplicable

open Lean4QIntegrability.XXZ
open Lean4QIntegrability.SpinHalfNearestNeighbor (bondDensity axis)
open NoHigherLocalCharges.ZeroField (density bondPair hamiltonian_eq_translationSum)
open Results.SpinHalfNearestNeighbor.NotApplicable (eq_bondDensity_of_isStrictPart
  planar_not_twoLocalUnique)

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

private def xxWitness : Parameters :=
  ⟨0, fun _ _ => 0⟩

private theorem xxWitness_xx : xx xxWitness :=
  ⟨fun _ _ => rfl, rfl⟩

/-- The periodic zero-field XX chain (`Δ = 0`) is outside the scope of Hokkyo’s
nonintegrability criterion because two-local uniqueness fails at every ring length `N ≥ 6`. -/
public theorem periodicXXHokkyo :
    Tasks.XXZ.HokkyoNonintegrability.periodic.xx where
  nonempty := ⟨xxWitness, xxWitness_xx⟩
  outside p hp := by
    rintro ⟨_, _, _, h, u, hdens, hu, _, huniq⟩
    let q := toSpinHalfNearestNeighbor p
    have hdens' : ReshetikhinCondition.IsBondDensity (SpinHalfNearestNeighbor.periodic.family q) h :=
      ⟨hdens.1, fun N hN h₂ => by
        change Chain.translationSum .periodic h₂ h = SpinHalfNearestNeighbor.hamiltonian .periodic q N
        rw [← agree hp.1 h₂]
        exact hdens.2 N (by omega : 1 ≤ N) h₂⟩
    have hu_eq : u = bondDensity q := eq_bondDensity_of_isStrictPart q hdens' hu
    have huniq' : HokkyoNonintegrability.TwoLocalUnique
        (SpinHalfNearestNeighbor.periodic.family q) (bondDensity q) := by
      obtain ⟨B₂, h₆, hB⟩ := huniq
      refine ⟨B₂, h₆, fun N hN hle X => ?_⟩
      have h1 : 1 ≤ N := by omega
      have eqH : (SpinHalfNearestNeighbor.periodic.family q).hamiltonian N hN =
          (XXZ.periodic.family p).hamiltonian N h1 := (agree hp.1 hN).symm
      rw [eqH, ← hu_eq]
      exact hB N h1 hle X
    have hnz : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := by
      intro h0
      have e := congrFun h0 2
      norm_num at e
    have hJn : q.J.mulVec ![0, 0, 1] = 0 := by
      funext i
      fin_cases i <;>
        simp [q, toSpinHalfNearestNeighbor, hp.2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hJTn : q.J.transpose.mulVec ![0, 0, 1] = 0 := by
      funext i
      fin_cases i <;>
        simp [q, toSpinHalfNearestNeighbor, hp.2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact planar_not_twoLocalUnique hnz hJn hJTn huniq'

end Lean4QIntegrability.Results.XXZ.NotApplicable
