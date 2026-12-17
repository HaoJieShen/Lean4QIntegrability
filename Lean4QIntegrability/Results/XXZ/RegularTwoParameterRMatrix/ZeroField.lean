module

public import Lean4QIntegrability.Tasks.XXZ.RegularTwoParameterRMatrix
import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
import Lean4QIntegrability.Models.XXZ.Lemmas
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Density
import Lean4QIntegrability.Results.XXZ.ReshetikhinCondition.ZeroField
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The six-vertex solution in braid form for the periodic zero-field XXZ chain.

For `r² = Δ² - 1`, use the spectral difference `x = 2i(u-v)` and the weights
`b = sinh(rx)/r`, `a = cosh(rx) + Δb`. At **both** isotropic endpoints use `b = x`.
The scalar factor `1 - Δx/2` removes the identity term from the logarithmic derivative;
the model requires the Hamiltonian itself, not just its class modulo scalars. -/

namespace Lean4QIntegrability.Results.XXZ.RegularTwoParameterRMatrix

open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond leftBond_apply rightBond_apply)
open Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField
  (bondPair hamiltonian_eq_translationSum)
open scoped Matrix.Norms.Operator

noncomputable section

private abbrev Bond := Op (Fin 2) (Fin 2)
private abbrev Triple := Op (Fin 2) (Fin 3)

/-! ### The braid identity reduces to three scalar equations -/

private def gate (a b : ℂ) : Bond :=
  1 + ((a - 1) / 2) • (1 + bondPair .Z) + (b / 2) • (bondPair .X + bondPair .Y)

private theorem gate_apply (a b : ℂ) (i j k l : Fin 2) :
    gate a b ![i, j] ![k, l] =
      (if i = j then a else 1) * (if i = k ∧ j = l then 1 else 0) +
      (if i = j then 0 else b) * (if j = k ∧ i = l then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [gate, bondPair, PauliWord.matrix, PauliString.toOp, Pauli.matrix, Fin.prod_univ_two,
      Matrix.one_apply, funext_iff, Fin.forall_fin_succ, Complex.I_mul_I]

private theorem left_action (a b : ℂ) (M : Triple) (i j k : Fin 2) (t : Fin 3 → Fin 2) :
    (leftBond (gate a b) * M) ![i, j, k] t =
      (if i = j then a else 1) * M ![i, j, k] t +
      (if i = j then 0 else b) * M ![j, i, k] t := by
  have entry (s : Fin 3 → Fin 2) : leftBond (gate a b) ![i, j, k] s =
      (if i = j then a else 1) * (if ![i, j, k] = s then 1 else 0) +
      (if i = j then 0 else b) * (if ![j, i, k] = s then 1 else 0) := by
    by_cases h : k = s 2 <;> simp [leftBond_apply, gate_apply, funext_iff, Fin.forall_fin_succ, h]
  simp [Matrix.mul_apply, entry, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem right_action (a b : ℂ) (M : Triple) (i j k : Fin 2) (t : Fin 3 → Fin 2) :
    (rightBond (gate a b) * M) ![i, j, k] t =
      (if j = k then a else 1) * M ![i, j, k] t +
      (if j = k then 0 else b) * M ![i, k, j] t := by
  have entry (s : Fin 3 → Fin 2) : rightBond (gate a b) ![i, j, k] s =
      (if j = k then a else 1) * (if ![i, j, k] = s then 1 else 0) +
      (if j = k then 0 else b) * (if ![i, k, j] = s then 1 else 0) := by
    by_cases h : i = s 0 <;> simp [rightBond_apply, gate_apply, funext_iff, Fin.forall_fin_succ, h]
  simp [Matrix.mul_apply, entry, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem gate_braid (a b c d e f : ℂ)
    (ha : c = a * e - b * f) (hb : b = d * e - c * f) (hf : f = d * a - c * b) :
    rightBond (gate a b) * leftBond (gate c d) * rightBond (gate e f) =
      leftBond (gate e f) * rightBond (gate c d) * leftBond (gate a b) := by
  have action (M : Triple) :
      rightBond (gate a b) * (leftBond (gate c d) * (rightBond (gate e f) * M)) =
        leftBond (gate e f) * (rightBond (gate c d) * (leftBond (gate a b) * M)) := by
    ext s t
    obtain ⟨i, j, k, rfl⟩ : ∃ i j k, s = ![i, j, k] :=
      ⟨s 0, s 1, s 2, funext fun l => by fin_cases l <;> rfl⟩
    simp only [left_action, right_action]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num <;> grind
  simpa only [mul_one, Matrix.mul_assoc] using action 1

/-! ### Entire weights, including the case `r = 0` -/

private def flip (r x : ℂ) : ℂ :=
  if r = 0 then x else Complex.sinh (r * x) / r

private def parallel (Δ r x : ℂ) : ℂ := Complex.cosh (r * x) + Δ * flip r x

private theorem parallel_add {Δ r : ℂ} (hr : r ^ 2 = Δ ^ 2 - 1) (x y : ℂ) :
    parallel Δ r (x + y) = parallel Δ r x * parallel Δ r y - flip r x * flip r y := by
  by_cases h : r = 0
  · subst r
    simp [parallel, flip]
    linear_combination x * y * hr
  · simp only [parallel, flip, ite_eq_right h, mul_add, Complex.sinh_add, Complex.cosh_add]
    field_simp
    linear_combination Complex.sinh (r * x) * Complex.sinh (r * y) * hr

private theorem flip_sub (Δ r x y : ℂ) :
    flip r (x - y) = flip r x * parallel Δ r y - parallel Δ r x * flip r y := by
  by_cases h : r = 0
  · subst r
    simp [parallel, flip]
    ring
  · simp only [parallel, flip, ite_eq_right h, mul_sub, Complex.sinh_sub]
    ring

private def solution (Δ r : ℂ) : Checked 2 := fun p =>
  let x := 2 * Complex.I * (p.1 - p.2)
  (1 - Δ * x / 2) • gate (parallel Δ r x) (flip r x)

private theorem braid {Δ r : ℂ} (hr : r ^ 2 = Δ ^ 2 - 1) (u v w : ℂ) :
    Braid (solution Δ r) u v w := by
  let x := 2 * Complex.I * (u - v)
  let y := 2 * Complex.I * (v - w)
  have add : 2 * Complex.I * (u - w) = x + y := by dsimp [x, y]; ring
  have h := gate_braid _ _ _ _ _ _ (parallel_add hr x y)
    (by simpa only [add_sub_cancel_right] using flip_sub Δ r (x + y) y)
    (by simpa only [add_sub_cancel_left] using flip_sub Δ r (x + y) x)
  simp only [Braid, solution, add, leftBond, rightBond, Op.embed_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  exact congrArg₂ (fun (c : ℂ) (M : Triple) => c • M) (by ring) h

private theorem analytic (Δ r : ℂ) (p : ℂ × ℂ) : AnalyticAt ℂ (solution Δ r) p := by
  let x := fun z : ℂ × ℂ => 2 * Complex.I * (z.1 - z.2)
  have hx : AnalyticAt ℂ x p := analyticAt_const.mul (analyticAt_fst.sub analyticAt_snd)
  have hr : AnalyticAt ℂ (fun z => r * x z) p := analyticAt_const.mul hx
  have hb : AnalyticAt ℂ (fun z => flip r (x z)) p := by
    by_cases h : r = 0
    · simpa only [flip, h, ite_true] using hx
    · simp only [flip, ite_eq_right h]
      exact (Complex.analyticAt_sinh.comp hr).div_const
  have ha : AnalyticAt ℂ (fun z => parallel Δ r (x z)) p :=
    (Complex.analyticAt_cosh.comp hr).add (analyticAt_const.mul hb)
  have hg : AnalyticAt ℂ (fun z => gate (parallel Δ r (x z)) (flip r (x z))) p :=
    (analyticAt_const.add ((ha.sub analyticAt_const).div_const.smul analyticAt_const)).add
      (hb.div_const.smul analyticAt_const)
  exact (analyticAt_const.sub (analyticAt_const.mul hx).div_const).smul hg

private theorem flip_zero (r : ℂ) : flip r 0 = 0 := by simp [flip]

private theorem regular (Δ r z : ℂ) : solution Δ r (z, z) = 1 := by
  simp [solution, parallel, gate, flip_zero]

/-! ### The exact density on the diagonal -/

private theorem density_eq (Δ : ℝ) (r : ℂ) (t : ℝ) :
    density (solution Δ r) t = NoHigherLocalCharges.ZeroField.density Δ := by
  let x := fun u : ℂ => 2 * Complex.I * (u - t)
  have hx : HasDerivAt x (2 * Complex.I) (t : ℂ) := by
    simpa [x] using ((hasDerivAt_id' (t : ℂ)).sub_const (t : ℂ)).const_mul (2 * Complex.I)
  have h0 : x t = 0 := by simp [x]
  have hb : HasDerivAt (fun u => flip r (x u)) (2 * Complex.I) (t : ℂ) := by
    by_cases h : r = 0
    · simpa only [flip, h, ite_true] using hx
    · simpa [flip, h, h0, mul_div_cancel_left₀ _ h] using
        (hx.const_mul r).csinh.div_const r
  have ha : HasDerivAt (fun u => parallel Δ r (x u)) (Δ * (2 * Complex.I)) (t : ℂ) := by
    simpa [parallel, h0] using (hx.const_mul r).ccosh.fun_add (hb.const_mul (Δ : ℂ))
  have hg := (HasDerivAt.const_add (1 : Bond)
    (((ha.sub_const 1).div_const 2).smul_const (1 + bondPair .Z))).fun_add
      ((hb.div_const 2).smul_const (bondPair .X + bondPair .Y))
  have hd := (HasDerivAt.const_sub (1 : ℂ) ((hx.const_mul (Δ : ℂ)).div_const 2)).smul hg
  unfold density
  erw [hd.deriv]
  simp only [h0, parallel, flip_zero, mul_zero, Complex.cosh_zero, add_zero, sub_self, zero_div,
    zero_smul, sub_zero, one_smul, NoHigherLocalCharges.ZeroField.density]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq]

private theorem hermitian (Δ : ℝ) : (NoHigherLocalCharges.ZeroField.density Δ).IsHermitian := by
  have hz : ((Δ : ℂ) • bondPair .Z).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (PauliString.toOp_isHermitian _).eq,
      Complex.star_def, Complex.conj_ofReal]
  exact ((PauliString.toOp_isHermitian _).add (PauliString.toOp_isHermitian _)).add hz

-- The matrix element exchanging opposite spins is untouched by one-site and scalar terms.
private theorem strict_ne_zero (Δ : ℝ) :
    GeneralizedReshetikhinCondition.strictPart (NoHigherLocalCharges.ZeroField.density Δ) ≠ 0 := by
  intro h
  have e := congrArg (fun M : Bond => M ![0, 1] ![1, 0]) h
  norm_num [GeneralizedReshetikhinCondition.strictPart, Op.site, Fin.prod_univ_two,
    NoHigherLocalCharges.ZeroField.density, bondPair, PauliWord.matrix, PauliString.toOp,
    Pauli.matrix, Matrix.one_apply, funext_iff, Fin.forall_fin_succ, Complex.I_mul_I] at e

/-- At every real anisotropy the zero-field XXZ ring admits a regular six-vertex solution. -/
public theorem periodicZeroField : Tasks.XXZ.RegularTwoParameterRMatrix.periodic.zeroField where
  nonempty := ReshetikhinCondition.periodicZeroField.nonempty
  applicable p hp :=
    ⟨ReshetikhinCondition.periodicZeroField.applicable p hp,
      fun _ => XXZ.hamiltonian_isHermitian .periodic p 1⟩
  satisfies (p : XXZ.Parameters) hp := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((p.Δ : ℂ) ^ 2 - 1) (by decide : 0 < 2)
    refine ⟨1, one_pos, solution p.Δ r, fun z _ => analytic _ _ z, fun z _ => regular _ _ z,
      fun u _ v _ w _ => braid hr u v w, ?_, ?_, ?_⟩
    · intro t _
      erw [density_eq]
      exact hermitian _
    · erw [density_eq]
      exact ⟨hermitian _, fun _ _ h₂ => (hamiltonian_eq_translationSum hp h₂).symm⟩
    · erw [density_eq]
      exact strict_ne_zero _

end

end Lean4QIntegrability.Results.XXZ.RegularTwoParameterRMatrix
