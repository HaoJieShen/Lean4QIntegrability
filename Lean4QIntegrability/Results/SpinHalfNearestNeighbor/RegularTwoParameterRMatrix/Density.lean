module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.Braid
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily.Common
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open ReshetikhinFamily LocalConservedQuantityHierarchy.XXX
open NormedSpace
open scoped Matrix.Norms.Operator

noncomputable section

theorem analytic (J : ℂ) (G : Bond) (p : ℂ × ℂ) : AnalyticAt ℂ (dressed J G) p := by
  have a : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1 - q.2) p := analyticAt_fst.sub analyticAt_snd
  have b : AnalyticAt ℂ (fun q : ℂ × ℂ => bare J (q.1 - q.2)) p :=
    (analyticAt_const.sub (analyticAt_const.mul a)).smul
      (analyticAt_const.add ((analyticAt_const.mul a).smul analyticAt_const))
  have x : AnalyticAt ℂ (fun q : ℂ × ℂ => exp (q.1 • G)) p :=
    (exp_analytic _).comp (analyticAt_fst.smul analyticAt_const)
  have y : AnalyticAt ℂ (fun q : ℂ × ℂ => exp (-q.2 • G)) p :=
    (exp_analytic _).comp (analyticAt_snd.neg.smul analyticAt_const)
  exact (x.mul b).mul y

theorem regular (J : ℂ) (G : Bond) (z : ℂ) : dressed J G (z, z) = 1 := by
  simp only [dressed, bare, sub_self, mul_zero, sub_zero, zero_smul, add_zero, one_smul, mul_one, neg_smul]
  erw [← exp_add_of_commute ((Commute.refl (z • G)).neg_right)]
  simp

private theorem isotropic (p : Parameters) (J : ℝ) (hJ : p.J = J • 1) :
    bondDensity p = (J : ℂ) • ((2 : ℕ) • swap (B := Fin 2) (0 : Fin 2) 1 - 1) := by
  have pair (a : Pauli) : (![a, a] : Fin 2 → Pauli) = fun _ => a := by
    funext i
    fin_cases i <;> rfl
  rw [← pauli_bond_eq_swap]
  simp [bondDensity, hJ, Fin.sum_univ_three, Matrix.smul_apply, Matrix.one_apply, axis, pair,
    smul_add]

private theorem bare_deriv (p : Parameters) (J : ℝ) (hJ : p.J = J • 1) (t : ℂ) :
    HasDerivAt (fun u : ℂ => bare J (u - t)) (Complex.I • bondDensity p) t := by
  have d : HasDerivAt (fun u => u - t) 1 t := (hasDerivAt_id' t).sub_const t
  have a := HasDerivAt.const_sub (1 : ℂ) (d.const_mul (Complex.I * J))
  have b := HasDerivAt.const_add (1 : Bond) ((d.const_mul (2 * Complex.I * J)).smul_const
    (swap (B := Fin 2) (0 : Fin 2) 1))
  convert a.smul b using 1
  · rfl
  · rfl
  simp only [isotropic p J hJ, two_nsmul, sub_self, mul_zero, sub_zero, mul_one, zero_smul,
    add_zero, one_smul]
  module

def field (p : Parameters) : Bond := Op.site (axisMatrix p.b) 0

private theorem field_hermitian (p : Parameters) : (field p).IsHermitian := by
  rw [Matrix.IsHermitian, field, Op.site, Op.tensor_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> simp [(axisMatrix_isHermitian p.b).eq]

def witness (p : Parameters) (J : ℝ) := dressed J (Complex.I • field p)

/-- The field is unchanged and the exchange is conjugated on the first site. -/
theorem density_eq (p : Parameters) (J : ℝ) (hJ : p.J = J • 1) (t : ℝ) :
    density (witness p J) t =
      exp ((t : ℂ) • Complex.I • field p) * bondDensity p *
        exp (-(t : ℂ) • Complex.I • field p) + field p := by
  let G := Complex.I • field p
  have d := ((hasDerivAt_exp_smul_const' G (t : ℂ)).mul (bare_deriv p J hJ t)).mul_const
    (exp (-(t : ℂ) • G))
  have inv : exp ((t : ℂ) • G) * exp (-(t : ℂ) • G) = 1 := by
    simpa [dressed, bare] using regular J G t
  unfold density
  erw [d.deriv]
  simp only [sub_self, bare, mul_zero, sub_zero, zero_smul, add_zero, one_smul, mul_one,
    add_mul, mul_assoc G]
  erw [inv, mul_one]
  simp only [G, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul, neg_mul,
    Complex.I_mul_I, neg_neg, one_smul, add_comm]
  rfl

theorem hermitian (p : Parameters) (J : ℝ) (hJ : p.J = J • 1) (t : ℝ) :
    (density (witness p J) t).IsHermitian := by
  rw [density_eq p J hJ]
  apply Matrix.IsHermitian.add _ (field_hermitian p)
  have e : exp (-(t : ℂ) • Complex.I • field p) =
      (exp ((t : ℂ) • Complex.I • field p)).conjTranspose := by
    rw [← Matrix.exp_conjTranspose]
    simp [Matrix.conjTranspose_smul, (field_hermitian p).eq]
  rw [e]
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (bondDensity_isHermitian p).eq, mul_assoc]

theorem anchor (p : Parameters) (J : ℝ) (hJ : p.J = J • 1) :
    density (witness p J) 0 = fieldBondDensity p := by
  simp [density_eq p J hJ, fieldBondDensity, field]

end

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix
