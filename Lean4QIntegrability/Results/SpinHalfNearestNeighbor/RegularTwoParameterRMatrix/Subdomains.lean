module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix
import Lean4QIntegrability.Results.Relations.RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition.Periodic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable.StrictPart
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition.IsingMixed
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily.Common
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily.IsingGeneralized
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily.Nonintegrable
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! `RegularTwoParameterRMatrix` results on nine periodic subdomains of
`SpinHalfNearestNeighbor`:

- On the eight nonintegrable subdomains (`chiralFullRankNonaxial`, `chiralRankOneInPlaneField`,
  `chiralRankTwoInPlaneField`, `isingMixed`, `rankTwoDifferentKernels`, `xxzOffAxisField`,
  `xyInPlaneComponent`, `xyzNonzeroField`), the criterion fails by contrapositive from
  `RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition.periodic`.
- On `isingLongitudinal`, the canonical generating bond density `h = fieldBondDensity p` has
  commuting adjacent translates (`Commute (leftBond h) (rightBond h)`), so the exponential
  braid operator `C (u, v) = exp ((u - v) • (I • h))` is entire, regular, Hermitian-generating,
  and satisfies the braid Yang–Baxter equation identically. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open ReshetikhinCondition (IsBondDensity leftBond rightBond)
open ReshetikhinFamily
open NotApplicable (strictPart_eq_bondDensity)
open NormedSpace
open scoped Matrix.Norms.Operator

private theorem applicable (p : Parameters) : Applicable (periodic.family p) :=
  ⟨⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
    fieldBondDensity p, fieldBondDensity_isBondDensity p⟩, fun h => False.elim (by
      change 2 ≤ 1 at h
      omega)⟩

/-! ### Eight nonintegrable subdomains via contrapositive of the R-matrix implication -/

private theorem fails_of_param {P : Parameters → Prop}
    (h : FailsClaim SpinHalfNearestNeighbor.periodic ParametrizedReshetikhinCondition.criterion P) :
    FailsClaim SpinHalfNearestNeighbor.periodic RegularTwoParameterRMatrix.criterion P where
  nonempty := h.nonempty
  applicable p _ := applicable p
  satisfies p hp hsat :=
    h.satisfies p hp
      (Relations.RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition.periodic
        (periodic.family p) trivial (applicable p) hsat).2

public theorem periodicChiralFullRankNonaxial :
    Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodic.chiralFullRankNonaxial :=
  fails_of_param ReshetikhinFamily.periodicChiralFullRankNonaxialParametrized

public theorem periodicChiralRankOneInPlaneField :
    Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodic.chiralRankOneInPlaneField :=
  fails_of_param ReshetikhinFamily.periodicChiralRankOneInPlaneFieldParametrized

public theorem periodicChiralRankTwoInPlaneField :
    Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodic.chiralRankTwoInPlaneField :=
  fails_of_param ReshetikhinFamily.periodicChiralRankTwoInPlaneFieldParametrized

public theorem periodicIsingMixed :
    Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodic.isingMixed :=
  fails_of_param ParametrizedReshetikhinCondition.periodicIsingMixed

public theorem periodicRankTwoDifferentKernels :
    Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodic.rankTwoDifferentKernels :=
  fails_of_param ReshetikhinFamily.periodicRankTwoDifferentKernelsParametrized

public theorem periodicXXZOffAxisField :
    Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodic.xxzOffAxisField :=
  fails_of_param ReshetikhinFamily.periodicXXZOffAxisFieldParametrized

public theorem periodicXYInPlaneComponent :
    Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodic.xyInPlaneComponent :=
  fails_of_param ReshetikhinFamily.periodicXYInPlaneComponentParametrized

public theorem periodicXYZNonzeroField :
    Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodic.xyzNonzeroField :=
  fails_of_param ReshetikhinFamily.periodicXYZNonzeroFieldParametrized

/-! ### Longitudinal-field Ising chain via the commuting-bond exponential R-matrix -/

private theorem embed_exp (e : Fin 2 ↪ Fin 3) (G : Op (Fin 2) (Fin 2)) :
    Op.embed e (exp G) = exp (Op.embed e G) := by
  let f : Op (Fin 2) (Fin 2) →+* Op (Fin 2) (Fin 3) :=
    { toFun := Op.embed e
      map_zero' := Op.embed_zero e
      map_add' := Op.embed_add e
      map_one' := Op.embed_one e
      map_mul' := Op.embed_mul e }
  exact map_exp f (Op.embedLinear e).continuous_of_finiteDimensional G

private theorem site_zero_eq_tensor (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.site M (0 : Fin 2) = Op.tensor ![M, 1] := by
  ext s t
  simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]

private theorem isingLongitudinal_commute {p : Parameters} (hp : isingLongitudinal p) :
    Commute (leftBond (fieldBondDensity p)) (rightBond (fieldBondDensity p)) := by
  obtain ⟨c, u, _, _, _, hJ⟩ := rankOne_factor hp.1 hp.2.1
  obtain ⟨v, hv⟩ := hp.2.2
  let t : ℝ := c * ∑ l : Fin 3, u l * v l
  have hb : ∀ k : Fin 3, p.b k = t * u k := by
    intro k
    have hk := congrFun hv k
    simp only [Matrix.mulVec, dotProduct, hJ] at hk
    rw [← hk]
    dsimp only [t]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hax : axisMatrix p.b = (t : ℂ) • axisMatrix u := by
    simp only [axisMatrix, hb, Complex.ofReal_mul, ← smul_smul, ← Finset.smul_sum]
  have hsite : Op.site (axisMatrix p.b) (0 : Fin 2) =
      (t : ℂ) • Op.tensor ![axisMatrix u, 1] := by
    rw [hax, site_zero_eq_tensor]
    ext s t'
    simp [Op.tensor_apply, Fin.prod_univ_two, mul_assoc]
  have hform : fieldBondDensity p =
      (c : ℂ) • Op.tensor ![axisMatrix u, axisMatrix u] +
      (t : ℂ) • Op.tensor ![axisMatrix u, 1] := by
    rw [fieldBondDensity, bondDensity_eq_rankOne hJ, hsite]
  have hL : leftBond (fieldBondDensity p) =
      (c : ℂ) • Op.tensor ![axisMatrix u, axisMatrix u, 1] +
      (t : ℂ) • Op.tensor ![axisMatrix u, 1, 1] := by
    rw [hform, leftBond, Op.embed_add, Op.embed_smul, Op.embed_smul]
    exact congrArg₂ (· + ·)
      (congrArg ((c : ℂ) • ·) (leftBond_tensor (axisMatrix u) (axisMatrix u)))
      (congrArg ((t : ℂ) • ·) (leftBond_tensor (axisMatrix u) 1))
  have hR : rightBond (fieldBondDensity p) =
      (c : ℂ) • Op.tensor ![1, axisMatrix u, axisMatrix u] +
      (t : ℂ) • Op.tensor ![1, axisMatrix u, 1] := by
    rw [hform, rightBond, Op.embed_add, Op.embed_smul, Op.embed_smul]
    exact congrArg₂ (· + ·)
      (congrArg ((c : ℂ) • ·) (rightBond_tensor (axisMatrix u) (axisMatrix u)))
      (congrArg ((t : ℂ) • ·) (rightBond_tensor (axisMatrix u) 1))
  rw [hL, hR]
  have c11 : Commute (Op.tensor ![axisMatrix u, axisMatrix u, 1])
      (Op.tensor ![1, axisMatrix u, axisMatrix u]) :=
    tensor_three_commute (Commute.one_right _) (Commute.refl _) (Commute.one_left _)
  have c12 : Commute (Op.tensor ![axisMatrix u, axisMatrix u, 1])
      (Op.tensor ![1, axisMatrix u, 1]) :=
    tensor_three_commute (Commute.one_right _) (Commute.refl _) (Commute.one_left _)
  have c21 : Commute (Op.tensor ![axisMatrix u, 1, 1])
      (Op.tensor ![1, axisMatrix u, axisMatrix u]) :=
    tensor_three_commute (Commute.one_right _) (Commute.one_left _) (Commute.one_left _)
  have c22 : Commute (Op.tensor ![axisMatrix u, 1, 1])
      (Op.tensor ![1, axisMatrix u, 1]) :=
    tensor_three_commute (Commute.one_right _) (Commute.one_left _) (Commute.one_left _)
  exact (((c11.smul_left _).smul_right _).add_right ((c12.smul_left _).smul_right _)).add_left
    (((c21.smul_left _).smul_right _).add_right ((c22.smul_left _).smul_right _))

private noncomputable def expWitness (h : Op (Fin 2) (Fin 2)) : Checked 2 :=
  fun q => exp ((q.1 - q.2) • (Complex.I • h))

private theorem expWitness_braid {h : Op (Fin 2) (Fin 2)}
    (hcomm : Commute (leftBond h) (rightBond h)) (u v w : ℂ) :
    Braid (expWitness h) u v w := by
  let L : Op (Fin 2) (Fin 3) := Complex.I • leftBond h
  let R : Op (Fin 2) (Fin 3) := Complex.I • rightBond h
  have hLR : Commute L R := (hcomm.smul_left Complex.I).smul_right Complex.I
  have hRL : Commute R L := hLR.symm
  have hL (s : ℂ) : leftBond (exp (s • (Complex.I • h))) = exp (s • L) := by
    simp only [leftBond, embed_exp, Op.embed_smul, L]
  have hR (s : ℂ) : rightBond (exp (s • (Complex.I • h))) = exp (s • R) := by
    simp only [rightBond, embed_exp, Op.embed_smul, R]
  unfold Braid expWitness
  rw [hR, hL, hR, hL, hR, hL]
  have lhs_eq :
      exp ((u - v) • R) * exp ((u - w) • L) * exp ((v - w) • R) =
        exp ((u - w) • L + (u - w) • R) := by
    erw [← exp_add_of_commute ((hRL.smul_left (u - v)).smul_right (u - w))]
    have hcomm2 : Commute ((u - v) • R + (u - w) • L) ((v - w) • R) :=
      (((Commute.refl R).smul_left (u - v)).smul_right (v - w)).add_left
        ((hLR.smul_left (u - w)).smul_right (v - w))
    erw [← exp_add_of_commute hcomm2]
    congr 1
    module
  have rhs_eq :
      exp ((v - w) • L) * exp ((u - w) • R) * exp ((u - v) • L) =
        exp ((u - w) • L + (u - w) • R) := by
    erw [← exp_add_of_commute ((hLR.smul_left (v - w)).smul_right (u - w))]
    have hcomm2 : Commute ((v - w) • L + (u - w) • R) ((u - v) • L) :=
      (((Commute.refl L).smul_left (v - w)).smul_right (u - v)).add_left
        ((hRL.smul_left (u - w)).smul_right (u - v))
    erw [← exp_add_of_commute hcomm2]
    congr 1
    module
  rw [lhs_eq, rhs_eq]

private theorem expWitness_density (h : Op (Fin 2) (Fin 2)) (t : ℝ) :
    density (expWitness h) t = h := by
  let G : Op (Fin 2) (Fin 2) := Complex.I • h
  have heq : (fun u : ℂ => expWitness h (u, (t : ℂ))) =
      fun u : ℂ => exp (u • G) * exp (-(t : ℂ) • G) := by
    funext u
    dsimp only [expWitness]
    erw [← exp_add_of_commute (((Commute.refl G).smul_left u).smul_right (-(t : ℂ)))]
    congr 1
    rw [← add_smul, sub_eq_add_neg]
  have d := (hasDerivAt_exp_smul_const' G (t : ℂ)).mul_const (exp (-(t : ℂ) • G))
  have inv : exp ((t : ℂ) • G) * exp (-(t : ℂ) • G) = 1 := by
    erw [← exp_add_of_commute (((Commute.refl G).smul_left (t : ℂ)).smul_right (-(t : ℂ)))]
    simp
  unfold density
  rw [heq]
  erw [d.deriv]
  rw [mul_assoc]
  erw [inv, mul_one]
  simp [G, smul_smul]

public theorem periodicIsingLongitudinal :
    Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodic.isingLongitudinal where
  nonempty := ReshetikhinFamily.periodicIsingLongitudinalGeneralizedReshetikhin.nonempty
  applicable p _ := applicable p
  satisfies (p : Parameters) hp := by
    refine ⟨1, one_pos, expWitness (fieldBondDensity p), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro q _
      exact (exp_analytic _).comp
        ((analyticAt_fst.sub analyticAt_snd).smul analyticAt_const)
    · intro z _
      simp [expWitness]
      rfl
    · intro u _ v _ w _
      exact expWitness_braid (isingLongitudinal_commute hp) u v w
    · intro t _
      erw [expWitness_density]
      exact (fieldBondDensity_isBondDensity p).1
    · erw [expWitness_density]
      exact fieldBondDensity_isBondDensity p
    · obtain ⟨h', hd', hn'⟩ :=
        (ReshetikhinFamily.periodicIsingLongitudinalGeneralizedReshetikhin.applicable p hp).2.2.2
      change GeneralizedReshetikhinCondition.strictPart (density (expWitness (fieldBondDensity p)) 0) ≠ 0
      erw [expWitness_density, strictPart_eq_bondDensity p (fieldBondDensity_isBondDensity p),
        ← strictPart_eq_bondDensity p hd']
      exact hn'

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix
