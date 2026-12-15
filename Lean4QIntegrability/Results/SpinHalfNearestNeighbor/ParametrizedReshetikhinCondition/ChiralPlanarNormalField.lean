module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition
import Lean4QIntegrability.Knowledge.Pauli.PauliAlgebra
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralPlanarNormalField.Frame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Conjugation
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily.Common
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Density
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Proof of `ParametrizedReshetikhinCondition` on the periodic planar chiral normal-field
subdomain `chiralPlanarNormalField` of `SpinHalfNearestNeighbor`.

Using `LocalConservedQuantityHierarchy.ChiralPlanarNormalField.exists_normal_frame`, an oriented
spin rotation maps the common null direction to the `X` axis, placing the exchange in the `(Y, Z)`
plane with parameters `(J_+, γ_1, γ_2, D)` and the field along `g X`. Keeping `(γ_1, γ_2, D)`
constant and evolving `(J_+(t), g(t))` along the hyperbolic flow `J_+' = 2 D g`, `g' = 8 D J_+`
produces a globally smooth Hermitian curve `h(t)` solving the parametrized Reshetikhin identity
at every `t ∈ (-1, 1)` with an explicit polynomial two-site witness `K(t)`. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity leftBond rightBond)
open Lean4QIntegrability.ParametrizedReshetikhinCondition (LocalIdentity)
open LocalConservedQuantityHierarchy.ChiralPlanarNormalField (exists_normal_frame)
open NoHigherLocalCharges.IsingMixed (conj conj_add conj_smul conj_sum conj_mul conj_embed conj_conj)
open ReshetikhinFamily (fieldBondDensity fieldBondDensity_isBondDensity)
open Results.XXZ.NoHigherLocalCharges.ZeroField (word word_mul)
open scoped ContDiff Matrix.Norms.Elementwise

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

/-! ### Canonical `(Y, Z)`-plane algebraic identity -/

private theorem leftBond_w2 (a b : Pauli) :
    leftBond (PauliWord.matrix ![a, b]) = word a b .I := by
  refine PauliWord.embed_matrix _ ![a, b] ![a, b, .I] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · exact absurd ⟨0, rfl⟩ hi
    · exact absurd ⟨1, rfl⟩ hi
    · rfl

private theorem rightBond_w2 (a b : Pauli) :
    rightBond (PauliWord.matrix ![a, b]) = word .I a b := by
  refine PauliWord.embed_matrix _ ![a, b] ![.I, a, b] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · rfl
    · exact absurd ⟨0, rfl⟩ hi
    · exact absurd ⟨1, rfl⟩ hi

private theorem leftBond_add (A B : Op (Fin 2) (Fin 2)) :
    leftBond (A + B) = leftBond A + leftBond B := Op.embed_add _ A B

private theorem rightBond_add (A B : Op (Fin 2) (Fin 2)) :
    rightBond (A + B) = rightBond A + rightBond B := Op.embed_add _ A B

private theorem leftBond_smul (r : ℂ) (A : Op (Fin 2) (Fin 2)) :
    leftBond (r • A) = r • leftBond A := Op.embed_smul _ r A

private theorem rightBond_smul (r : ℂ) (A : Op (Fin 2) (Fin 2)) :
    rightBond (r • A) = r • rightBond A := Op.embed_smul _ r A

private noncomputable def canonH (jp g1 g2 D g : ℂ) : Op (Fin 2) (Fin 2) :=
  (jp + g1) • PauliWord.matrix ![.Y, .Y] +
  (g2 + D) • PauliWord.matrix ![.Y, .Z] +
  (g2 - D) • PauliWord.matrix ![.Z, .Y] +
  (jp - g1) • PauliWord.matrix ![.Z, .Z] +
  (g / 2) • PauliWord.matrix ![.X, .I] +
  (g / 2) • PauliWord.matrix ![.I, .X]

private noncomputable def canonDH (jp D g : ℂ) : Op (Fin 2) (Fin 2) :=
  (2 * D * g) • PauliWord.matrix ![.Y, .Y] +
  (2 * D * g) • PauliWord.matrix ![.Z, .Z] +
  (4 * D * jp) • PauliWord.matrix ![.X, .I] +
  (4 * D * jp) • PauliWord.matrix ![.I, .X]

private noncomputable def canonK (jp g1 g2 D g : ℂ) : Op (Fin 2) (Fin 2) :=
  (12 * D ^ 2 * g1 + 12 * D ^ 2 * jp + 8 * D * g2 * jp + 3 * g ^ 2 * g1 + g ^ 2 * jp +
    4 * g1 ^ 3 - 4 * g1 ^ 2 * jp + 4 * g1 * g2 ^ 2 - 4 * g1 * jp ^ 2 - 4 * g2 ^ 2 * jp +
    4 * jp ^ 3) • PauliWord.matrix ![.Y, .Y] +
  (4 * D ^ 3 + 12 * D ^ 2 * g2 + 3 * D * g ^ 2 + 12 * D * g1 ^ 2 - 8 * D * g1 * jp +
    12 * D * g2 ^ 2 - 4 * D * jp ^ 2 + 3 * g ^ 2 * g2 + 4 * g1 ^ 2 * g2 + 4 * g2 ^ 3 -
    4 * g2 * jp ^ 2) • PauliWord.matrix ![.Y, .Z] +
  (-4 * D ^ 3 + 12 * D ^ 2 * g2 - 3 * D * g ^ 2 - 12 * D * g1 ^ 2 - 8 * D * g1 * jp -
    12 * D * g2 ^ 2 + 4 * D * jp ^ 2 + 3 * g ^ 2 * g2 + 4 * g1 ^ 2 * g2 + 4 * g2 ^ 3 -
    4 * g2 * jp ^ 2) • PauliWord.matrix ![.Z, .Y] +
  (-12 * D ^ 2 * g1 + 12 * D ^ 2 * jp - 8 * D * g2 * jp - 3 * g ^ 2 * g1 + g ^ 2 * jp -
    4 * g1 ^ 3 - 4 * g1 ^ 2 * jp - 4 * g1 * g2 ^ 2 + 4 * g1 * jp ^ 2 - 4 * g2 ^ 2 * jp +
    4 * jp ^ 3) • PauliWord.matrix ![.Z, .Z] +
  (-4 * g * (-3 * D ^ 2 + g1 ^ 2 + g2 ^ 2 - jp ^ 2)) • PauliWord.matrix ![.X, .I] +
  (-4 * g * (-D ^ 2 + g1 ^ 2 + g2 ^ 2 - jp ^ 2)) • PauliWord.matrix ![.I, .X]

private theorem canon_localIdentity (jp g1 g2 D g : ℂ) :
    LocalIdentity (canonH jp g1 g2 D g) (canonDH jp D g) (canonK jp g1 g2 D g) := by
  unfold LocalIdentity canonH canonDH canonK
  simp only [leftBond_add, leftBond_smul, leftBond_w2, rightBond_add, rightBond_smul, rightBond_w2,
    Ring.lie_def, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, word_mul,
    Pauli.phase, Pauli.combine]
  match_scalars
  all_goals ring_nf
  all_goals simp only [Complex.I_sq]
  all_goals ring

/-! ### Conjugation, Hermiticity, and smoothness helpers -/

private theorem conj_sub {n : ℕ} {S T : Mat2} (A B : Op (Fin 2) (Fin n)) :
    conj S T (A - B) = conj S T A - conj S T B := by
  simp only [conj, mul_sub, sub_mul]

private theorem conj_leftBond {S T : Mat2} (inv : S * T = 1) (A : Op (Fin 2) (Fin 2)) :
    conj S T (leftBond A) = leftBond (conj S T A) :=
  conj_embed inv _ A

private theorem conj_rightBond {S T : Mat2} (inv : S * T = 1) (A : Op (Fin 2) (Fin 2)) :
    conj S T (rightBond A) = rightBond (conj S T A) :=
  conj_embed inv _ A

private theorem conj_lie {n : ℕ} {S T : Mat2} (inv : S * T = 1) (A B : Op (Fin 2) (Fin n)) :
    conj S T ⁅A, B⁆ = ⁅conj S T A, conj S T B⁆ := by
  rw [Ring.lie_def, Ring.lie_def, conj_sub, conj_mul inv, conj_mul inv]

private theorem conj_localIdentity {S T : Mat2} (inv : S * T = 1)
    {h dh K : Op (Fin 2) (Fin 2)} (hl : LocalIdentity h dh K) :
    LocalIdentity (conj S T h) (conj S T dh) (conj S T K) := by
  have h0 := congrArg (conj S T) hl
  simp only [conj_add, conj_sub, conj_smul, conj_lie inv, conj_leftBond inv,
    conj_rightBond inv] at h0
  exact h0

private theorem tensor2_isHermitian {A B : Mat2} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Op.tensor ![A, B]).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext s t
  simp only [Matrix.conjTranspose_apply, Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_mul']
  have a' : star (A (t 0) (s 0)) = A (s 0) (t 0) :=
    congrFun (congrFun hA (s 0)) (t 0)
  have b' : star (B (t 1) (s 1)) = B (s 1) (t 1) :=
    congrFun (congrFun hB (s 1)) (t 1)
  rw [a', b', mul_comm]

private theorem real_smul_isHermitian {n : Type*} (r : ℝ) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

private theorem conj_tensor2 {S T A B : Mat2} :
    conj S T (Op.tensor ![A, B]) = Op.tensor ![S * A * T, S * B * T] := by
  rw [conj, Op.tensor_mul, Op.tensor_mul]
  congr 1
  funext i; fin_cases i <;> rfl

private theorem real_smul_eq_complex_smul {n : ℕ} (r : ℝ) (A : Op (Fin 2) (Fin n)) :
    r • A = (r : ℂ) • A := by
  ext s t; simp [Complex.real_smul]

private noncomputable def affineCLM (M₁ M₂ : Op (Fin 2) (Fin 2)) :
    (ℝ × ℝ) →L[ℝ] Op (Fin 2) (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (v.1 : ℂ) • M₁ + (v.2 : ℂ) • M₂
      map_add' := fun v w => by
        simp only [Prod.fst_add, Prod.snd_add, Complex.ofReal_add, add_smul]
        abel
      map_smul' := fun r v => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply,
          Complex.ofReal_mul, real_smul_eq_complex_smul, smul_add, smul_smul] }

private theorem contDiff_cosh_mul (a : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => Real.cosh (a * t)) := by
  have heq : (fun t : ℝ => Real.cosh (a * t)) = fun t => (Real.exp (a * t) + Real.exp (-(a * t))) / 2 := by
    funext t; rw [Real.cosh_eq]
  rw [heq]
  exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add
    (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).neg))).div_const 2

private theorem contDiff_sinh_mul (a : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => Real.sinh (a * t)) := by
  have heq : (fun t : ℝ => Real.sinh (a * t)) = fun t => (Real.exp (a * t) - Real.exp (-(a * t))) / 2 := by
    funext t; rw [Real.sinh_eq]
  rw [heq]
  exact ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub
    (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).neg))).div_const 2

private theorem hasDerivAt_cosh_mul (a t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.cosh (a * x)) (a * Real.sinh (a * t)) t := by
  have heq : (fun x : ℝ => Real.cosh (a * x)) = fun x => (Real.exp (a * x) + Real.exp (-(a * x))) / 2 := by
    funext x; rw [Real.cosh_eq]
  rw [heq]
  have hlin : HasDerivAt (fun x : ℝ => a * x) a t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul a
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (a * x)) (Real.exp (a * t) * a) t := hlin.exp
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(a * x))) (Real.exp (-(a * t)) * (-a)) t :=
    hlin.neg.exp
  have hsum := (h1.add h2).div_const 2
  have hval : (Real.exp (a * t) * a + Real.exp (-(a * t)) * -a) / 2 = a * Real.sinh (a * t) := by
    rw [Real.sinh_eq]; ring
  rwa [hval] at hsum

private theorem hasDerivAt_sinh_mul (a t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sinh (a * x)) (a * Real.cosh (a * t)) t := by
  have heq : (fun x : ℝ => Real.sinh (a * x)) = fun x => (Real.exp (a * x) - Real.exp (-(a * x))) / 2 := by
    funext x; rw [Real.sinh_eq]
  rw [heq]
  have hlin : HasDerivAt (fun x : ℝ => a * x) a t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul a
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (a * x)) (Real.exp (a * t) * a) t := hlin.exp
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(a * x))) (Real.exp (-(a * t)) * (-a)) t :=
    hlin.neg.exp
  have hsub := (h1.sub h2).div_const 2
  have hval : (Real.exp (a * t) * a - Real.exp (-(a * t)) * -a) / 2 = a * Real.cosh (a * t) := by
    rw [Real.cosh_eq]; ring
  rwa [hval] at hsub

private theorem embed_shift_site {N : ℕ} (h₂ : 2 ≤ N) (j : Fin N) (a : Fin 2) (M : Mat2) :
    Op.embed (Chain.shift j h₂) (Op.site M a) = Op.site M (Chain.shift j h₂ a) := by
  have hne : Chain.shift j h₂ (Fin.rev a) ≠ Chain.shift j h₂ a :=
    (Chain.shift j h₂).injective.ne (by fin_cases a <;> decide)
  ext s t
  simp only [Op.embed_apply, Op.site, Op.tensor_apply]
  by_cases hall : ∀ i : Fin N, i ≠ Chain.shift j h₂ a → s i = t i
  · have hc : ∀ i : Fin N, (∀ b : Fin 2, Chain.shift j h₂ b ≠ i) → s i = t i :=
      fun i hi => hall i (fun h => hi a h.symm)
    rw [ite_eq_left hc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (Chain.shift j h₂ a)),
      Function.update_self]
    have hprod : ∏ i ∈ Finset.univ.erase (Chain.shift j h₂ a),
        Function.update (fun _ : Fin N => (1 : Mat2)) (Chain.shift j h₂ a) M i (s i) (t i) = 1 :=
      Finset.prod_eq_one fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
          hall i (Finset.ne_of_mem_erase hi), Matrix.one_apply_eq]
    rw [hprod, mul_one]
    fin_cases a
    · have h1 : s (Chain.offset j 1) = t (Chain.offset j 1) := by
        simpa [Chain.shift_apply] using hall _ hne
      simp [Fin.prod_univ_two, h1]
    · have h0 : s j = t j := by
        simpa [Chain.shift_apply] using hall _ hne
      simp [Fin.prod_univ_two, h0]
  · push Not at hall
    obtain ⟨i, hij, hne_st⟩ := hall
    have hr : ∏ k : Fin N,
        Function.update (fun _ : Fin N => (1 : Mat2)) (Chain.shift j h₂ a) M k (s k) (t k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [Function.update_of_ne hij, Matrix.one_apply_ne hne_st])
    rw [hr]
    by_cases hcond : ∀ k : Fin N, (∀ b : Fin 2, Chain.shift j h₂ b ≠ k) → s k = t k
    · rw [ite_eq_left hcond]
      by_cases hi : ∃ b : Fin 2, Chain.shift j h₂ b = i
      · obtain ⟨b, rfl⟩ := hi
        have hba : b ≠ a := fun h => hij (by rw [h])
        exact Finset.prod_eq_zero (Finset.mem_univ b) (by
          rw [Function.update_of_ne hba]
          exact Matrix.one_apply_ne hne_st)
      · exfalso
        exact hne_st (hcond i (fun b hb => hi ⟨b, hb⟩))
    · rw [ite_eq_right hcond]

private theorem translationSum_IX_eq_XI {N : ℕ} (h₂ : 2 ≤ N) :
    Chain.translationSum .periodic h₂ (PauliWord.matrix ![.I, .X]) =
      Chain.translationSum .periodic h₂ (PauliWord.matrix ![.X, .I]) := by
  have h1 : PauliWord.matrix ![.I, .X] = Op.site Pauli.X.matrix (1 : Fin 2) := by
    rw [Op.site, PauliWord.matrix, PauliString.toOp]; congr 1; funext i; fin_cases i <;> rfl
  have h0 : PauliWord.matrix ![.X, .I] = Op.site Pauli.X.matrix (0 : Fin 2) := by
    rw [Op.site, PauliWord.matrix, PauliString.toOp]; congr 1; funext i; fin_cases i <;> rfl
  rw [h1, h0, Chain.translationSum, Chain.translationSum]
  simp only [embed_shift_site]
  have hinj : Function.Injective (fun j : Fin N => Chain.offset j 1) := by
    intro a b hab
    have hval := congrArg Fin.val hab
    simp only [Chain.offset] at hval
    apply Fin.ext
    by_cases ha : a.val + 1 < N <;> by_cases hb : b.val + 1 < N
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
    · have hb' : b.val + 1 = N := by omega
      rw [Nat.mod_eq_of_lt ha, hb', Nat.mod_self] at hval; omega
    · have ha' : a.val + 1 = N := by omega
      rw [ha', Nat.mod_self, Nat.mod_eq_of_lt hb] at hval; omega
    · omega
  refine Fintype.sum_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj))
    _ _ fun j => ?_
  congr 1
  ext
  simp [Chain.shift_apply, Chain.offset]

/-! ### Main theorem -/

private def planarWitness : Parameters :=
  ⟨!![0, 0, 0; 0, 0, 1; 0, -1, 0], 0⟩

private theorem planarWitness_mem : chiralPlanarNormalField planarWitness := by
  refine ⟨?_, ![1, 0, 0], ?_, ?_, ?_, 0, by simp [planarWitness]⟩
  · intro sym
    have e := sym.apply 1 2
    norm_num [planarWitness] at e
  · intro h
    have := congrFun h 0
    norm_num at this
  · funext i
    fin_cases i <;> norm_num [planarWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · funext i
    fin_cases i <;> norm_num [planarWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Every periodic planar chiral normal-field chain satisfies `ParametrizedReshetikhinCondition`. -/
public theorem periodicChiralPlanarNormalField :
    Tasks.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition.periodic.chiralPlanarNormalField where
  nonempty := ⟨planarWitness, planarWitness_mem⟩
  applicable p _ :=
    ⟨le_rfl, fun M => ⟨max 2 M, le_max_left 2 M, le_max_right 2 M⟩,
      fieldBondDensity p, fieldBondDensity_isBondDensity p⟩
  satisfies p hp := by
    obtain ⟨-, n, hn, jn, jtn, c, hb⟩ := hp
    obtain ⟨S, T, P, R, U, q, g, inv, hP, hR, hU, hSPT, hSRT, hSUT, hrow, hcol, hqb, hham⟩ :=
      exists_normal_frame n c hn jn jtn hb
    have rev : T * S = 1 := mul_eq_one_comm.mp inv
    let Jp0 : ℝ := (q.J 1 1 + q.J 2 2) / 2
    let g1 : ℝ := (q.J 1 1 - q.J 2 2) / 2
    let g2 : ℝ := (q.J 1 2 + q.J 2 1) / 2
    let D : ℝ := (q.J 1 2 - q.J 2 1) / 2
    let jp : ℝ → ℝ := fun t => Jp0 * Real.cosh (4 * D * t) + (g / 2) * Real.sinh (4 * D * t)
    let gt : ℝ → ℝ := fun t => g * Real.cosh (4 * D * t) + 2 * Jp0 * Real.sinh (4 * D * t)
    let UU : Op (Fin 2) (Fin 2) := Op.tensor ![U, U]
    let UP : Op (Fin 2) (Fin 2) := Op.tensor ![U, P]
    let PU : Op (Fin 2) (Fin 2) := Op.tensor ![P, U]
    let PP : Op (Fin 2) (Fin 2) := Op.tensor ![P, P]
    let RI : Op (Fin 2) (Fin 2) := Op.tensor ![R, (1 : Mat2)]
    let IR : Op (Fin 2) (Fin 2) := Op.tensor ![(1 : Mat2), R]
    let M₁ : Op (Fin 2) (Fin 2) := UU + PP
    let M₂ : Op (Fin 2) (Fin 2) := ((1 / 2 : ℝ) : ℂ) • (RI + IR)
    let M₀ : Op (Fin 2) (Fin 2) :=
      (g1 : ℂ) • UU + ((g2 + D : ℝ) : ℂ) • UP + ((g2 - D : ℝ) : ℂ) • PU + ((-g1 : ℝ) : ℂ) • PP
    let h : ℝ → Op (Fin 2) (Fin 2) := fun t => affineCLM M₁ M₂ (jp t, gt t) + M₀
    have hjp_smooth : ContDiff ℝ ∞ jp :=
      (contDiff_const.mul (contDiff_cosh_mul (4 * D))).add
        (contDiff_const.mul (contDiff_sinh_mul (4 * D)))
    have hgt_smooth : ContDiff ℝ ∞ gt :=
      (contDiff_const.mul (contDiff_cosh_mul (4 * D))).add
        (contDiff_const.mul (contDiff_sinh_mul (4 * D)))
    have hjp_deriv (t : ℝ) : HasDerivAt jp (2 * D * gt t) t := by
      have hsum := ((hasDerivAt_cosh_mul (4 * D) t).const_mul Jp0).add
        ((hasDerivAt_sinh_mul (4 * D) t).const_mul (g / 2))
      have heq : Jp0 * (4 * D * Real.sinh (4 * D * t)) +
          g / 2 * (4 * D * Real.cosh (4 * D * t)) = 2 * D * gt t := by
        simp only [gt]; ring
      rwa [heq] at hsum
    have hgt_deriv (t : ℝ) : HasDerivAt gt (8 * D * jp t) t := by
      have hsum := ((hasDerivAt_cosh_mul (4 * D) t).const_mul g).add
        ((hasDerivAt_sinh_mul (4 * D) t).const_mul (2 * Jp0))
      have heq : g * (4 * D * Real.sinh (4 * D * t)) +
          2 * Jp0 * (4 * D * Real.cosh (4 * D * t)) = 8 * D * jp t := by
        simp only [jp]; ring
      rwa [heq] at hsum
    have hI : S * (1 : Mat2) * T = Pauli.I.matrix := by rw [mul_one, inv]; rfl
    have hUU : conj S T UU = PauliWord.matrix ![.Y, .Y] := by rw [conj_tensor2, hSUT]; rfl
    have hUP : conj S T UP = PauliWord.matrix ![.Y, .Z] := by rw [conj_tensor2, hSUT, hSPT]; rfl
    have hPU : conj S T PU = PauliWord.matrix ![.Z, .Y] := by rw [conj_tensor2, hSPT, hSUT]; rfl
    have hPP : conj S T PP = PauliWord.matrix ![.Z, .Z] := by rw [conj_tensor2, hSPT]; rfl
    have hRI : conj S T RI = PauliWord.matrix ![.X, .I] := by rw [conj_tensor2, hSRT, hI]; rfl
    have hIR : conj S T IR = PauliWord.matrix ![.I, .X] := by rw [conj_tensor2, hI, hSRT]; rfl
    have h_conj (t : ℝ) : conj S T (h t) = canonH (jp t) g1 g2 D (gt t) := by
      simp only [h, affineCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        M₁, M₂, M₀, canonH, conj_add, conj_smul, hUU, hUP, hPU, hPP, hRI, hIR,
        smul_add, smul_smul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      have e1 : (gt t : ℂ) * (1 / 2 : ℂ) = (gt t : ℂ) / 2 := by ring
      rw [e1]
      simp only [add_smul, sub_smul, neg_smul]
      abel
    have h_deriv (t : ℝ) : HasDerivAt h (affineCLM M₁ M₂ (2 * D * gt t, 8 * D * jp t)) t :=
      ((affineCLM M₁ M₂).hasFDerivAt.comp_hasDerivAt t ((hjp_deriv t).prodMk (hgt_deriv t))).add_const M₀
    have h_deriv_eq (t : ℝ) : deriv h t = affineCLM M₁ M₂ (2 * D * gt t, 8 * D * jp t) :=
      (h_deriv t).deriv
    have h_deriv_conj (t : ℝ) : conj S T (deriv h t) = canonDH (jp t) D (gt t) := by
      rw [h_deriv_eq t]
      simp only [affineCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        M₁, M₂, canonDH, conj_add, conj_smul, hUU, hPP, hRI, hIR, smul_add, smul_smul,
        Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      have e1 : (8 : ℂ) * (D : ℂ) * (jp t : ℂ) * (1 / 2 : ℂ) = 4 * (D : ℂ) * (jp t : ℂ) := by ring
      rw [e1]
      abel
    have hM1_herm : M₁.IsHermitian := (tensor2_isHermitian hU hU).add (tensor2_isHermitian hP hP)
    have hM2_herm : M₂.IsHermitian :=
      real_smul_isHermitian _ ((tensor2_isHermitian hR Matrix.isHermitian_one).add
        (tensor2_isHermitian Matrix.isHermitian_one hR))
    have hM0_herm : M₀.IsHermitian :=
      (((real_smul_isHermitian _ (tensor2_isHermitian hU hU)).add
        (real_smul_isHermitian _ (tensor2_isHermitian hU hP))).add
        (real_smul_isHermitian _ (tensor2_isHermitian hP hU))).add
        (real_smul_isHermitian _ (tensor2_isHermitian hP hP))
    have h_herm (t : ℝ) : (h t).IsHermitian :=
      ((real_smul_isHermitian _ hM1_herm).add (real_smul_isHermitian _ hM2_herm)).add hM0_herm
    refine ⟨1, zero_lt_one, h, ?_, fun t _ => h_herm t, ?_, ?_⟩
    · exact (((affineCLM M₁ M₂).contDiff.comp (hjp_smooth.prodMk hgt_smooth)).add
        contDiff_const).contDiffOn
    · refine ⟨h_herm 0, fun N hN h₂ => ?_⟩
      change Chain.translationSum .periodic h₂ (h 0) = hamiltonian .periodic p N
      have h0q : conj S T (h 0) = bondDensity q +
          ((g : ℂ) / 2) • PauliWord.matrix ![.X, .I] +
          ((g : ℂ) / 2) • PauliWord.matrix ![.I, .X] := by
        rw [h_conj 0]
        have hjp0 : jp 0 = Jp0 := by simp [jp]
        have hgt0 : gt 0 = g := by simp [gt]
        rw [hjp0, hgt0]
        unfold canonH bondDensity
        have h11 : (Jp0 : ℂ) + (g1 : ℂ) = (q.J 1 1 : ℂ) := by
          simp only [Jp0, g1]; push_cast; ring
        have h12 : (g2 : ℂ) + (D : ℂ) = (q.J 1 2 : ℂ) := by
          simp only [g2, D]; push_cast; ring
        have h21 : (g2 : ℂ) - (D : ℂ) = (q.J 2 1 : ℂ) := by
          simp only [g2, D]; push_cast; ring
        have h22 : (Jp0 : ℂ) - (g1 : ℂ) = (q.J 2 2 : ℂ) := by
          simp only [Jp0, g1]; push_cast; ring
        rw [h11, h12, h21, h22]
        simp only [Fin.sum_univ_three, hrow, hcol, Complex.ofReal_zero, zero_smul, add_zero, zero_add]
        have a1 : axis (1 : Fin 3) = .Y := rfl
        have a2 : axis (2 : Fin 3) = .Z := rfl
        simp only [a1, a2]
        abel
      have hfield : Op.site (ReshetikhinFamily.axisMatrix q.b) (0 : Fin 2) =
          (g : ℂ) • PauliWord.matrix ![.X, .I] := by
        have hax : ReshetikhinFamily.axisMatrix q.b = (g : ℂ) • Pauli.X.matrix := by
          unfold ReshetikhinFamily.axisMatrix
          rw [hqb]
          simp [Fin.sum_univ_three, axis]
        rw [hax, Op.site, PauliWord.matrix, PauliString.toOp]
        ext s t
        simp only [Op.tensor_apply, Fin.prod_univ_two, Matrix.smul_apply, smul_eq_mul,
          Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Matrix.cons_val_zero, Matrix.cons_val_one]
        change (g : ℂ) * Pauli.X.matrix (s 0) (t 0) * (1 : Mat2) (s 1) (t 1) =
          (g : ℂ) * (Pauli.X.matrix (s 0) (t 0) * (1 : Mat2) (s 1) (t 1))
        ring
      have htsum_add (A B : Op (Fin 2) (Fin 2)) :
          Chain.translationSum .periodic h₂ (A + B) =
            Chain.translationSum .periodic h₂ A + Chain.translationSum .periodic h₂ B := by
        simp [Chain.translationSum, Op.embed_add, Finset.sum_add_distrib]
      have htsum_smul (c : ℂ) (A : Op (Fin 2) (Fin 2)) :
          Chain.translationSum .periodic h₂ (c • A) =
            c • Chain.translationSum .periodic h₂ A := by
        simp [Chain.translationSum, Op.embed_smul, Finset.smul_sum]
      have hconj_eq : conj S T (Chain.translationSum .periodic h₂ (h 0)) =
          conj S T (hamiltonian .periodic p N) := by
        rw [hham N h₂]
        have h1 : conj S T (Chain.translationSum .periodic h₂ (h 0)) =
            Chain.translationSum .periodic h₂ (conj S T (h 0)) := by
          rw [Chain.translationSum, conj_sum, Chain.translationSum]
          exact Finset.sum_congr rfl fun j _ => conj_embed inv _ _
        rw [h1, h0q, htsum_add, htsum_add, htsum_smul, htsum_smul, translationSum_IX_eq_XI h₂]
        have hgen : Chain.translationSum .periodic h₂ (fieldBondDensity q) =
            hamiltonian .periodic q N := (fieldBondDensity_isBondDensity q).2 N hN h₂
        rw [← hgen, fieldBondDensity, hfield, htsum_add, htsum_smul]
        have hhalf : ((g : ℂ) / 2) • Chain.translationSum .periodic h₂ (PauliWord.matrix ![.X, .I]) +
            ((g : ℂ) / 2) • Chain.translationSum .periodic h₂ (PauliWord.matrix ![.X, .I]) =
            (g : ℂ) • Chain.translationSum .periodic h₂ (PauliWord.matrix ![.X, .I]) := by
          rw [← add_smul]; congr 1; ring
        rw [add_assoc, hhalf]
      have hback := congrArg (conj T S) hconj_eq
      rwa [conj_conj inv, conj_conj inv] at hback
    · intro t _
      refine ⟨conj T S (canonK (jp t) g1 g2 D (gt t)), ?_⟩
      have hc := conj_localIdentity rev (canon_localIdentity (jp t) g1 g2 D (gt t))
      rw [← h_conj t, ← h_deriv_conj t, conj_conj inv, conj_conj inv] at hc
      exact hc

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition
