module

public import Lean4QIntegrability.Tasks.XXZ.RegularTwoParameterRMatrix
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum
import Lean4QIntegrability.Models.XXZ.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.Periodic
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Density
import Lean4QIntegrability.Results.XXZ.ReshetikhinCondition.StaggeredField
import Lean4QIntegrability.Results.XXZ.ReshetikhinCondition.XXX
import Mathlib.Tactic.FinCases

/-! `RegularTwoParameterRMatrix` results on two periodic subdomains of `XXZ`:

- `staggeredField` (`not_applicable`): no periodic bond density exists at `N = 2`, refuting
  `ReshetikhinCondition.Applicable` and hence `RegularTwoParameterRMatrix.Applicable`.
- `xxx` (`holds`): for `N ≥ 2` the periodic isotropic XXZ ring coincides with
  `SpinHalfNearestNeighbor.periodic` at `J = I`, `b = 0`, while the one-site Hamiltonian is
  Hermitian; the Yang R-matrix witness from `SpinHalfNearestNeighbor.RegularTwoParameterRMatrix`
  therefore transfers directly. -/

namespace Lean4QIntegrability.Results.XXZ.RegularTwoParameterRMatrix

open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity)
open Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField (bondPair embed_bondPair)

public theorem periodicStaggeredField :
    Tasks.XXZ.RegularTwoParameterRMatrix.periodic.staggeredField where
  nonempty := ReshetikhinCondition.periodicStaggeredField.nonempty
  outside p hp hApp := ReshetikhinCondition.periodicStaggeredField.outside p hp hApp.1

private def isoParam : SpinHalfNearestNeighbor.Parameters := ⟨1, 0⟩

private theorem isoParam_xxx : SpinHalfNearestNeighbor.xxx isoParam :=
  (SpinHalfNearestNeighbor.full_rank_scalar_iff isoParam).mpr ⟨1, one_ne_zero, by simp [isoParam]⟩

private theorem hamiltonian_eq_iso {p : XXZ.Parameters} (hp : XXZ.xxx p) {N : ℕ} (hN : 2 ≤ N) :
    SpinHalfNearestNeighbor.hamiltonian .periodic isoParam N = XXZ.hamiltonian .periodic p N := by
  have hbond : SpinHalfNearestNeighbor.bondDensity isoParam =
      NoHigherLocalCharges.ZeroField.density 1 := by
    unfold SpinHalfNearestNeighbor.bondDensity NoHigherLocalCharges.ZeroField.density bondPair
    have h0 : SpinHalfNearestNeighbor.axis (0 : Fin 3) = .X := rfl
    have h1 : SpinHalfNearestNeighbor.axis (1 : Fin 3) = .Y := rfl
    have h2 : SpinHalfNearestNeighbor.axis (2 : Fin 3) = .Z := rfl
    have eX : PauliWord.matrix ![Pauli.X, Pauli.X] = PauliWord.matrix (fun _ : Fin 2 => Pauli.X) := by
      congr 1; funext i; fin_cases i <;> rfl
    have eY : PauliWord.matrix ![Pauli.Y, Pauli.Y] = PauliWord.matrix (fun _ : Fin 2 => Pauli.Y) := by
      congr 1; funext i; fin_cases i <;> rfl
    have eZ : PauliWord.matrix ![Pauli.Z, Pauli.Z] = PauliWord.matrix (fun _ : Fin 2 => Pauli.Z) := by
      congr 1; funext i; fin_cases i <;> rfl
    simp [Fin.sum_univ_three, isoParam, Matrix.one_apply, h0, h1, h2, eX, eY, eZ]
  rw [SpinHalfNearestNeighbor.hamiltonian, dite_eq_left hN, hbond]
  have hfield0 : (∑ a : Fin 3, (isoParam.b a : ℂ) •
      ∑ j : Fin N, Op.site (SpinHalfNearestNeighbor.axis a).matrix j) = 0 := by
    simp [isoParam]
  rw [hfield0, add_zero]
  have hzero : ∀ j : Fin N, p.h N j = 0 := hp.1 N
  simp only [Chain.translationSum, NoHigherLocalCharges.ZeroField.density, Op.embed_add,
    Finset.sum_add_distrib, embed_bondPair hN, XXZ.hamiltonian, hzero, hp.2, Chain.productSum,
    Boundary.starts, Complex.ofReal_zero, Complex.ofReal_one, one_smul, zero_smul,
    Finset.sum_const_zero, add_zero]

public theorem periodicXXX :
    Tasks.XXZ.RegularTwoParameterRMatrix.periodic.xxx where
  nonempty := ReshetikhinCondition.periodicXXX.nonempty
  applicable p hp :=
    ⟨ReshetikhinCondition.periodicXXX.applicable p hp,
      fun _ => XXZ.hamiltonian_isHermitian .periodic p 1⟩
  satisfies p hp := by
    obtain ⟨ρ, hρ, C, ha, hreg, hbraid, hherm, hdens, hne⟩ :=
      SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodicXXX.satisfies isoParam isoParam_xxx
    refine ⟨ρ, hρ, C, ha, hreg, hbraid, hherm, ?_, hne⟩
    refine ⟨hdens.1, fun N _ hN => ?_⟩
    exact (hdens.2 N hN hN).trans (hamiltonian_eq_iso hp hN)

end Lean4QIntegrability.Results.XXZ.RegularTwoParameterRMatrix
