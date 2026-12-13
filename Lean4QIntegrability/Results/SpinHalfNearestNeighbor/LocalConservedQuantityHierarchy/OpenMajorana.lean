module

public import Lean4QIntegrability.Criteria.LocalConservedQuantityHierarchy.Basic
public import Lean4QIntegrability.Knowledge.Pauli.Window
public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Frame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Unified open-chain Majorana odd-power hierarchy engine for free-fermion spin-1/2 chains
with free ends. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenMajorana

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy
open NoHigherLocalCharges.SpinFrame
open NoHigherLocalCharges.IsingMixed

/-! ### Open-chain Majorana Pauli words -/

/-- The Jordan–Wigner Majorana Pauli word at `(j, α) : Fin N × Fin 2`:
`c_{j, 0} = Z_0 ⋯ Z_{j-1} X_j` and `c_{j, 1} = Z_0 ⋯ Z_{j-1} Y_j`. -/
def majWord {N : ℕ} (a : Fin N × Fin 2) : PauliWord N := fun i =>
  if i.val < a.1.val then .Z
  else if i.val = a.1.val then (if a.2 = 0 then .X else .Y)
  else .I

/-- The Majorana operator `c_a` on `N` qubits. -/
noncomputable def majOp {N : ℕ} (a : Fin N × Fin 2) : Op (Fin 2) (Fin N) :=
  (majWord a).matrix

theorem majOp_isHermitian {N : ℕ} (a : Fin N × Fin 2) : (majOp a).IsHermitian :=
  PauliString.toOp_isHermitian (majWord a)

theorem majOp_mul_self {N : ℕ} (a : Fin N × Fin 2) : majOp a * majOp a = 1 := by
  rw [majOp, PauliWord.matrix_mul]
  have hcomb : (majWord a).combine (majWord a) = fun _ => .I := by
    funext i; simp only [PauliWord.combine]; cases (majWord a i) <;> rfl
  have hph : (majWord a).phase (majWord a) = 1 := by
    simp only [PauliWord.phase]
    refine Finset.prod_eq_one fun i _ => ?_
    cases (majWord a i) <;> rfl
  rw [hcomb, hph, one_smul, PauliWord.identity_matrix]

private theorem pauli_combine_comm (p q : Pauli) : p.combine q = q.combine p := by
  cases p <;> cases q <;> rfl

theorem majOp_anticomm {N : ℕ} {a b : Fin N × Fin 2} (hne : a ≠ b) :
    majOp a * majOp b = -(majOp b * majOp a) := by
  rcases a with ⟨ai, a2⟩
  rcases b with ⟨bi, b2⟩
  rw [majOp, majOp, PauliWord.matrix_mul, PauliWord.matrix_mul]
  have hcomb : (majWord (ai, a2)).combine (majWord (bi, b2)) =
      (majWord (bi, b2)).combine (majWord (ai, a2)) := by
    funext i; exact pauli_combine_comm _ _
  have hph : (majWord (ai, a2)).phase (majWord (bi, b2)) =
      -((majWord (bi, b2)).phase (majWord (ai, a2))) := by
    let m : Fin N := if ai.val ≤ bi.val then ai else bi
    have hanti : (majWord (ai, a2) m).phase (majWord (bi, b2) m) =
        -((majWord (bi, b2) m).phase (majWord (ai, a2) m)) := by
      dsimp only [m]
      split_ifs with hle
      · by_cases heq : ai = bi
        · subst heq
          have h2 : a2 ≠ b2 := fun h => hne (Prod.ext rfl h)
          simp only [majWord, lt_irrefl, ↓reduceIte]
          fin_cases a2 <;> fin_cases b2 <;> simp_all [Pauli.phase]
        · have hlt : ai.val < bi.val := lt_of_le_of_ne hle (fun hv => heq (Fin.ext hv))
          simp only [majWord, lt_irrefl, ↓reduceIte, hlt]
          fin_cases a2 <;> simp [Pauli.phase]
      · have hlt : bi.val < ai.val := by omega
        simp only [majWord, lt_irrefl, ↓reduceIte, hlt]
        fin_cases b2 <;> simp [Pauli.phase]
    have hcomm (i : Fin N) (hi : i ≠ m) :
        (majWord (ai, a2) i).phase (majWord (bi, b2) i) =
          (majWord (bi, b2) i).phase (majWord (ai, a2) i) := by
      have hm_val : m.val = min ai.val bi.val := by
        dsimp only [m]; split_ifs <;> omega
      have hne_val : i.val ≠ min ai.val bi.val := fun hv => hi (Fin.ext (hv.trans hm_val.symm))
      by_cases hlt : i.val < min ai.val bi.val
      · have h1 : i.val < ai.val := by omega
        have h2 : i.val < bi.val := by omega
        simp [majWord, h1, h2]
      · have hgt : min ai.val bi.val < i.val := by omega
        by_cases ha : i.val < ai.val
        · have hb : ¬ i.val < bi.val ∧ i.val ≠ bi.val := by omega
          simp [majWord, ha, hb.1, hb.2, Pauli.phase]
        · by_cases hae : i.val = ai.val
          · have hb : ¬ i.val < bi.val ∧ i.val ≠ bi.val := by omega
            dsimp only [majWord]
            rw [ite_eq_right ha, ite_eq_left hae, ite_eq_right hb.1, ite_eq_right hb.2]
            cases (if a2 = 0 then Pauli.X else Pauli.Y) <;> rfl
          · have hbi : majWord (ai, a2) i = .I := by
              dsimp only [majWord]; rw [ite_eq_right ha, ite_eq_right hae]
            rw [hbi]
            cases (majWord (bi, b2) i) <;> rfl
    simp only [PauliWord.phase]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ m), hanti, neg_mul]
    congr 2
    exact Finset.prod_congr rfl fun i hi => hcomm i (Finset.ne_of_mem_erase hi)
  rw [hcomb, hph, neg_smul]

private theorem majOp_comm_pair {N : ℕ} (a p q : Fin N × Fin 2) :
    majOp a * (majOp p * majOp q) - (majOp p * majOp q) * majOp a =
      (if a = p then (2 : ℂ) else 0) • majOp q - (if a = q then (2 : ℂ) else 0) • majOp p := by
  by_cases hap : a = p <;> by_cases haq : a = q
  · subst hap; subst haq
    simp only [↓reduceIte, sub_self, majOp_mul_self, mul_one, one_mul]
  · subst hap
    simp only [↓reduceIte, haq, zero_smul, sub_zero]
    rw [← Matrix.mul_assoc, majOp_mul_self, one_mul, Matrix.mul_assoc,
      majOp_anticomm (Ne.symm haq), Matrix.mul_neg, ← Matrix.mul_assoc, majOp_mul_self,
      one_mul, sub_neg_eq_add, two_smul]
  · subst haq
    simp only [hap, ↓reduceIte, zero_smul, zero_sub]
    rw [Matrix.mul_assoc, majOp_mul_self, mul_one, ← Matrix.mul_assoc, majOp_anticomm hap,
      Matrix.neg_mul, Matrix.mul_assoc, majOp_mul_self, mul_one, two_smul]
    abel
  · simp only [hap, haq, ↓reduceIte, zero_smul, sub_zero]
    rw [← Matrix.mul_assoc, majOp_anticomm hap, Matrix.neg_mul, Matrix.mul_assoc,
      majOp_anticomm haq, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, sub_self]

private theorem majOp_quad_comm {N : ℕ} (a b p q : Fin N × Fin 2) :
    (majOp a * majOp b) * (majOp p * majOp q) - (majOp p * majOp q) * (majOp a * majOp b) =
      (if b = p then (2 : ℂ) else 0) • (majOp a * majOp q) -
      (if b = q then (2 : ℂ) else 0) • (majOp a * majOp p) +
      (if a = p then (2 : ℂ) else 0) • (majOp q * majOp b) -
      (if a = q then (2 : ℂ) else 0) • (majOp p * majOp b) := by
  have hleib :
      (majOp a * majOp b) * (majOp p * majOp q) - (majOp p * majOp q) * (majOp a * majOp b) =
      majOp a * (majOp b * (majOp p * majOp q) - (majOp p * majOp q) * majOp b) +
      (majOp a * (majOp p * majOp q) - (majOp p * majOp q) * majOp a) * majOp b := by
    simp only [mul_sub, sub_mul, Matrix.mul_assoc]; abel
  rw [hleib, majOp_comm_pair b p q, majOp_comm_pair a p q]
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  abel

/-! ### Quadratic Majorana operators and commutator homomorphism -/

/-- The quadratic Majorana operator `(i / 2) ∑_{a, b} A_{ab} c_a c_b` for a real matrix `A`. -/
noncomputable def quad {N : ℕ} (A : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ) :
    Op (Fin 2) (Fin N) :=
  (Complex.I / 2) • ∑ a, ∑ b, (A a b : ℂ) • (majOp a * majOp b)

/-- A real skew-symmetric matrix gives a Hermitian quadratic Majorana operator. -/
theorem quad_isHermitian {N : ℕ} {A : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ}
    (hskew : A.transpose = -A) : (quad A).IsHermitian := by
  rw [Matrix.IsHermitian, quad, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hstar : star (Complex.I / 2 : ℂ) = -(Complex.I / 2) := by
    simp [Complex.star_def, div_eq_mul_inv]
  rw [hstar, neg_smul, ← smul_neg, ← Finset.sum_neg_distrib]
  have hterm (a : Fin N × Fin 2) :
      -(∑ b, (A a b : ℂ) • (majOp a * majOp b)).conjTranspose =
        ∑ b, (A b a : ℂ) • (majOp b * majOp a) := by
    rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hba : A b a = -A a b := by
      have := congrFun (congrFun hskew a) b
      simpa [Matrix.transpose_apply] using this
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, (majOp_isHermitian a).eq,
      (majOp_isHermitian b).eq, Complex.star_def, Complex.conj_ofReal, hba, Complex.ofReal_neg,
      neg_smul]
  rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_comm]

private theorem ofReal_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : ℂ) = ∑ i ∈ s, (f i : ℂ) :=
  map_sum Complex.ofRealHom f s

/-- Commuting real skew-symmetric matrices give commuting quadratic Majorana operators. -/
theorem quad_commute {N : ℕ} {A B : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ}
    (_hA : A.transpose = -A) (hB : B.transpose = -B) (hcomm : Commute A B) :
    Commute (quad A) (quad B) := by
  rw [commute_iff_eq]
  apply sub_eq_zero.mp
  simp only [quad, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  suffices hsum :
      (∑ a, ∑ b, (A a b : ℂ) • (majOp a * majOp b)) *
        (∑ p, ∑ q, (B p q : ℂ) • (majOp p * majOp q)) -
      (∑ p, ∑ q, (B p q : ℂ) • (majOp p * majOp q)) *
        (∑ a, ∑ b, (A a b : ℂ) • (majOp a * majOp b)) = 0 by
    rw [hsum, smul_zero, smul_zero]
  have hB' (x y) : B y x = -B x y := by
    have := congrFun (congrFun hB x) y; simpa [Matrix.transpose_apply] using this
  have hprod1 :
      (∑ a, ∑ b, (A a b : ℂ) • (majOp a * majOp b)) *
        (∑ p, ∑ q, (B p q : ℂ) • (majOp p * majOp q)) =
      ∑ a, ∑ b, ∑ p, ∑ q, ((A a b : ℂ) * (B p q : ℂ)) •
        ((majOp a * majOp b) * (majOp p * majOp q)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [mul_comm (B p q : ℂ) (A a b : ℂ)]
  have hprod2 :
      (∑ p, ∑ q, (B p q : ℂ) • (majOp p * majOp q)) *
        (∑ a, ∑ b, (A a b : ℂ) • (majOp a * majOp b)) =
      ∑ a, ∑ b, ∑ p, ∑ q, ((A a b : ℂ) * (B p q : ℂ)) •
        ((majOp p * majOp q) * (majOp a * majOp b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hexp :
      (∑ a, ∑ b, (A a b : ℂ) • (majOp a * majOp b)) *
        (∑ p, ∑ q, (B p q : ℂ) • (majOp p * majOp q)) -
      (∑ p, ∑ q, (B p q : ℂ) • (majOp p * majOp q)) *
        (∑ a, ∑ b, (A a b : ℂ) • (majOp a * majOp b)) =
      ∑ a, ∑ b, ∑ p, ∑ q, ((A a b : ℂ) * (B p q : ℂ)) •
        ((majOp a * majOp b) * (majOp p * majOp q) - (majOp p * majOp q) * (majOp a * majOp b)) := by
    rw [hprod1, hprod2]
    simp only [← Finset.sum_sub_distrib, ← smul_sub]
  rw [hexp]
  simp only [majOp_quad_comm, smul_sub, smul_add, smul_smul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have s1 :
      ∑ a, ∑ b, ∑ p, ∑ q, ((A a b : ℂ) * (B p q : ℂ) * if b = p then (2 : ℂ) else 0) •
        (majOp a * majOp q) =
      (2 : ℂ) • ∑ a, ∑ q, (((A * B) a q : ℝ) : ℂ) • (majOp a * majOp q) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    conv_lhs =>
      arg 2; ext b
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hcol :
        ∑ b, ∑ p, ((A a b : ℂ) * (B p q : ℂ) * if b = p then (2 : ℂ) else 0) •
          (majOp a * majOp q) =
        ∑ b, ((2 : ℂ) * ((A a b : ℂ) * (B b q : ℂ))) • (majOp a * majOp q) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte]; congr 1; ring
      · intro p _ hp; simp [hp.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hcol, ← Finset.sum_smul, smul_smul]
    congr 1
    simp only [Matrix.mul_apply, ofReal_sum_eq, Complex.ofReal_mul, Finset.mul_sum]
  have s2 :
      ∑ a, ∑ b, ∑ p, ∑ q, ((A a b : ℂ) * (B p q : ℂ) * if b = q then (2 : ℂ) else 0) •
        (majOp a * majOp p) =
      -((2 : ℂ) • ∑ a, ∑ p, (((A * B) a p : ℝ) : ℂ) • (majOp a * majOp p)) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hcol :
        ∑ b, ∑ q, ((A a b : ℂ) * (B p q : ℂ) * if b = q then (2 : ℂ) else 0) •
          (majOp a * majOp p) =
        ∑ b, (-((2 : ℂ) * ((A a b : ℂ) * (B b p : ℂ)))) • (majOp a * majOp p) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte, hB' b p, Complex.ofReal_neg]; congr 1; ring
      · intro q _ hq; simp [hq.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hcol, ← Finset.sum_smul, Finset.sum_neg_distrib, neg_smul, smul_smul]
    congr 1
    simp only [Matrix.mul_apply, ofReal_sum_eq, Complex.ofReal_mul, Finset.mul_sum]
  have s3 :
      ∑ a, ∑ b, ∑ p, ∑ q, ((A a b : ℂ) * (B p q : ℂ) * if a = p then (2 : ℂ) else 0) •
        (majOp q * majOp b) =
      -((2 : ℂ) • ∑ q, ∑ b, (((B * A) q b : ℝ) : ℂ) • (majOp q * majOp b)) := by
    have h1 :
        ∑ a, ∑ b, ∑ p, ∑ q, ((A a b : ℂ) * (B p q : ℂ) * if a = p then (2 : ℂ) else 0) •
          (majOp q * majOp b) =
        ∑ a, ∑ b, ∑ q, (-((2 : ℂ) * ((B q a : ℂ) * (A a b : ℂ)))) • (majOp q * majOp b) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, hB' q a, Complex.ofReal_neg]; congr 1; ring
      · intro p _ hp; simp [hp.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [h1]
    calc
      ∑ a, ∑ b, ∑ q, (-((2 : ℂ) * ((B q a : ℂ) * (A a b : ℂ)))) • (majOp q * majOp b)
          = ∑ b, ∑ a, ∑ q, (-((2 : ℂ) * ((B q a : ℂ) * (A a b : ℂ)))) • (majOp q * majOp b) :=
            Finset.sum_comm
      _ = ∑ b, ∑ q, ∑ a, (-((2 : ℂ) * ((B q a : ℂ) * (A a b : ℂ)))) • (majOp q * majOp b) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ q, ∑ b, ∑ a, (-((2 : ℂ) * ((B q a : ℂ) * (A a b : ℂ)))) • (majOp q * majOp b) :=
            Finset.sum_comm
      _ = -((2 : ℂ) • ∑ q, ∑ b, (((B * A) q b : ℝ) : ℂ) • (majOp q * majOp b)) := by
            rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.sum_smul, Finset.sum_neg_distrib, neg_smul, smul_smul]
            congr 1
            simp only [Matrix.mul_apply, ofReal_sum_eq, Complex.ofReal_mul, Finset.mul_sum]
  have s4 :
      ∑ a, ∑ b, ∑ p, ∑ q, ((A a b : ℂ) * (B p q : ℂ) * if a = q then (2 : ℂ) else 0) •
        (majOp p * majOp b) =
      (2 : ℂ) • ∑ p, ∑ b, (((B * A) p b : ℝ) : ℂ) • (majOp p * majOp b) := by
    have h1 :
        ∑ a, ∑ b, ∑ p, ∑ q, ((A a b : ℂ) * (B p q : ℂ) * if a = q then (2 : ℂ) else 0) •
          (majOp p * majOp b) =
        ∑ a, ∑ b, ∑ p, ((2 : ℂ) * ((B p a : ℂ) * (A a b : ℂ))) • (majOp p * majOp b) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]; congr 1; ring
      · intro q _ hq; simp [hq.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [h1]
    calc
      ∑ a, ∑ b, ∑ p, ((2 : ℂ) * ((B p a : ℂ) * (A a b : ℂ))) • (majOp p * majOp b)
          = ∑ b, ∑ a, ∑ p, ((2 : ℂ) * ((B p a : ℂ) * (A a b : ℂ))) • (majOp p * majOp b) :=
            Finset.sum_comm
      _ = ∑ b, ∑ p, ∑ a, ((2 : ℂ) * ((B p a : ℂ) * (A a b : ℂ))) • (majOp p * majOp b) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ p, ∑ b, ∑ a, ((2 : ℂ) * ((B p a : ℂ) * (A a b : ℂ))) • (majOp p * majOp b) :=
            Finset.sum_comm
      _ = (2 : ℂ) • ∑ p, ∑ b, (((B * A) p b : ℝ) : ℂ) • (majOp p * majOp b) := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← Finset.sum_smul, smul_smul]
            congr 1
            simp only [Matrix.mul_apply, ofReal_sum_eq, Complex.ofReal_mul, Finset.mul_sum]
  rw [s1, s2, s3, s4, hcomm.eq]
  abel

/-! ### Locality: bandwidth upper bound and Pauli lower bound -/

/-- A single-particle matrix `B` has site bandwidth `≤ d` when `B (i, α) (j, β) = 0` whenever
`|i - j| > d`. -/
def HasBandwidth {N : ℕ} (B : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ) (d : ℕ) : Prop :=
  ∀ (i j : Fin N) (α β : Fin 2), i.val + d < j.val ∨ j.val + d < i.val → B (i, α) (j, β) = 0

private theorem majOp_mul_mem_rangeLE {N d : ℕ} (a b : Fin N × Fin 2)
    (hdist : a.1.val ≤ b.1.val + d ∧ b.1.val ≤ a.1.val + d) :
    majOp a * majOp b ∈ Chain.rangeLE (Fin 2) .openFree N (d + 1) := by
  rw [majOp, majOp, PauliWord.matrix_mul]
  apply Submodule.smul_mem
  let lo : Fin N := if a.1.val ≤ b.1.val then a.1 else b.1
  let hi : Fin N := if a.1.val ≤ b.1.val then b.1 else a.1
  have hlo_le : lo.val ≤ hi.val := by dsimp [lo, hi]; split_ifs <;> omega
  have hspan : hi.val - lo.val ≤ d := by dsimp [lo, hi]; split_ifs <;> omega
  let m : ℕ := hi.val - lo.val + 1
  have hmN : m ≤ N := by have := hi.isLt; omega
  have hmd : m ≤ d + 1 := by omega
  have hstart : lo ∈ Boundary.starts .openFree N m := by
    simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and]
    have := hi.isLt; omega
  let e : Fin m ↪ Fin N := Chain.shift lo hmN
  let w : PauliWord N := (majWord a).combine (majWord b)
  have hout (k : Fin N) (hk : k ∉ Set.range e) : w k = .I := by
    have hout_int : ¬ (lo.val ≤ k.val ∧ k.val < lo.val + m) := by
      rintro ⟨h1, h2⟩
      apply hk
      refine ⟨⟨k.val - lo.val, by omega⟩, ?_⟩
      apply Fin.ext
      have := hi.isLt
      simp [e, Chain.shift_apply, Chain.offset,
        Nat.mod_eq_of_lt (by omega : lo.val + (k.val - lo.val) < N)]
      omega
    have hlo_eq : lo.val = min a.1.val b.1.val := by dsimp [lo]; split_ifs <;> omega
    have hhi_eq : hi.val = max a.1.val b.1.val := by dsimp [hi]; split_ifs <;> omega
    by_cases hlt : k.val < lo.val
    · have ha : k.val < a.1.val := by omega
      have hb : k.val < b.1.val := by omega
      simp [w, PauliWord.combine, majWord, ha, hb, Pauli.combine]
    · have hgt : hi.val < k.val := by omega
      have ha1 : ¬ k.val < a.1.val := by omega
      have ha2 : k.val ≠ a.1.val := by omega
      have hb1 : ¬ k.val < b.1.val := by omega
      have hb2 : k.val ≠ b.1.val := by omega
      simp [w, PauliWord.combine, majWord, ha1, ha2, hb1, hb2, Pauli.combine]
  have heq : Op.embed e (PauliWord.matrix (w ∘ e)) = w.matrix :=
    PauliWord.embed_matrix e (w ∘ e) w (fun _ => rfl) hout
  rw [← heq]
  exact Chain.embed_shift_mem_rangeLE hmN hmd hstart _

theorem quad_mem_rangeLE {N d : ℕ} {B : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ}
    (hbw : HasBandwidth B d) :
    quad B ∈ Chain.rangeLE (Fin 2) .openFree N (d + 1) := by
  rw [quad]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_)
  by_cases hdist : a.1.val ≤ b.1.val + d ∧ b.1.val ≤ a.1.val + d
  · exact Submodule.smul_mem _ _ (majOp_mul_mem_rangeLE a b hdist)
  · have hfar : a.1.val + d < b.1.val ∨ b.1.val + d < a.1.val := by omega
    rw [hbw a.1 b.1 a.2 b.2 hfar, Complex.ofReal_zero, zero_smul]
    exact Submodule.zero_mem _

private theorem not_within_of_active_card {N k : ℕ} {w : PauliWord N}
    (hcard : k < (Finset.univ.filter fun i : Fin N => w i ≠ .I).card) : ¬ w.Within k := by
  rintro (allId | ⟨start, inside⟩)
  · have : (Finset.univ.filter fun i : Fin N => w i ≠ .I) = ∅ := by
      ext i; simp [allId i]
    rw [this, Finset.card_empty] at hcard; omega
  · have hsub : (Finset.univ.filter fun i : Fin N => w i ≠ .I) ⊆
        (Finset.range k).image (Chain.offset start) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨d, hd, rfl⟩ := inside i hi
      exact Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr hd, rfl⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at hle
    omega

private theorem majWord_combine_letter {N : ℕ} {a b : Fin N × Fin 2} (hlt : a.1.val < b.1.val)
    (k : Fin N) :
    ((majWord a).combine (majWord b)) k =
      if k.val < a.1.val then .I
      else if k.val = a.1.val then (if a.2 = 0 then .Y else .X)
      else if k.val < b.1.val then .Z
      else if k.val = b.1.val then (if b.2 = 0 then .X else .Y)
      else .I := by
  rcases a with ⟨ai, a2⟩
  rcases b with ⟨bi, b2⟩
  dsimp only at hlt ⊢
  simp only [PauliWord.combine, majWord]
  by_cases h1 : k.val < ai.val
  · have h2 : k.val < bi.val := by omega
    simp [h1, h2, Pauli.combine]
  · by_cases h2 : k.val = ai.val
    · have h3 : k.val < bi.val := by omega
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]
      fin_cases a2 <;> simp [Pauli.combine, h2]
    · by_cases h3 : k.val < bi.val
      · simp [h1, h2, h3, Pauli.combine]
      · by_cases h4 : k.val = bi.val
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
          fin_cases b2 <;> simp [Pauli.combine, h1, h2]
        · simp [h1, h2, h3, h4, Pauli.combine]

private theorem coeff_sum {α : Type*} {N : ℕ} (w : PauliWord N)
    (s : Finset α) (f : α → Op (Fin 2) (Fin N)) :
    w.coeff (∑ i ∈ s, f i) = ∑ i ∈ s, w.coeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, PauliWord.coeff_add, ih, Finset.sum_insert ha]

private theorem pauli_phase_ne_zero (p q : Pauli) : p.phase q ≠ 0 := by
  cases p <;> cases q <;> simp [Pauli.phase]

theorem quad_not_mem_rangeLE {N d : ℕ} (hd0 : 0 < d) (hdN : d < N)
    {B : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ} (hskew : B.transpose = -B)
    (α β : Fin 2) (hne : B (⟨0, by omega⟩, α) (⟨d, hdN⟩, β) ≠ 0) :
    quad B ∉ Chain.rangeLE (Fin 2) .openFree N d := by
  let a₀ : Fin N × Fin 2 := (⟨0, by omega⟩, α)
  let b₀ : Fin N × Fin 2 := (⟨d, hdN⟩, β)
  let w : PauliWord N := (majWord a₀).combine (majWord b₀)
  have hlt0 : a₀.1.val < b₀.1.val := hd0
  have hw_active (k : Fin N) : w k ≠ .I ↔ k.val ≤ d := by
    rw [show w k = ((majWord a₀).combine (majWord b₀)) k from rfl, majWord_combine_letter hlt0 k]
    change (if k.val < 0 then Pauli.I else if k.val = 0 then (if α = 0 then .Y else .X)
      else if k.val < d then .Z else if k.val = d then (if β = 0 then .X else .Y)
      else .I) ≠ .I ↔ k.val ≤ d
    simp only [Nat.not_lt_zero, ↓reduceIte]
    by_cases hk0 : k.val = 0
    · simp only [hk0, ↓reduceIte, Nat.zero_le, iff_true]
      fin_cases α <;> decide
    · by_cases hkd : k.val < d
      · simp only [hk0, hkd, ↓reduceIte]; exact ⟨fun _ => by omega, fun _ => by decide⟩
      · by_cases hke : k.val = d
        · have hd_ne : d ≠ 0 := by omega
          simp only [hke, hd_ne, lt_irrefl, ↓reduceIte, le_refl, iff_true]
          fin_cases β <;> decide
        · simp only [hk0, hkd, hke, ↓reduceIte, ne_eq, not_true_eq_false, false_iff]
          omega
  have hnotWithin : ¬ w.Within d := by
    apply not_within_of_active_card
    have hcard : (Finset.univ.filter fun i : Fin N => w i ≠ .I).card = d + 1 := by
      have hbi : (Finset.univ.filter fun i : Fin N => w i ≠ .I) =
          (Finset.range (d + 1)).attach.image (fun x => ⟨x.val, by
            have hx := Finset.mem_range.mp x.2; omega⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw_active, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · intro hi
          exact ⟨i.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
        · rintro ⟨x, hx, rfl⟩
          have := Finset.mem_range.mp hx
          dsimp only
          omega
      rw [hbi, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    omega
  have huniq (a b : Fin N × Fin 2) (heq : w = (majWord a).combine (majWord b)) :
      (a = a₀ ∧ b = b₀) ∨ (a = b₀ ∧ b = a₀) := by
    have hne_site : a.1 ≠ b.1 := by
      intro hsame
      have h1 : ∀ k : Fin N, k ≠ a.1 → ((majWord a).combine (majWord b)) k = .I := by
        intro k hk
        have hkv : k.val ≠ a.1.val := fun hv => hk (Fin.ext hv)
        have hbv : b.1.val = a.1.val := congrArg Fin.val hsame.symm
        by_cases hlt : k.val < a.1.val
        · simp [PauliWord.combine, majWord, hlt, hbv, Pauli.combine]
        · simp [PauliWord.combine, majWord, hlt, hkv, hbv, Pauli.combine]
      have h0 : w ⟨0, by omega⟩ ≠ .I := (hw_active _).mpr (Nat.zero_le d)
      have hd' : w ⟨d, hdN⟩ ≠ .I := (hw_active _).mpr le_rfl
      rw [heq] at h0 hd'
      have e0 : (⟨0, by omega⟩ : Fin N) = a.1 := by
        by_contra hne'; exact h0 (h1 _ hne')
      have ed : (⟨d, hdN⟩ : Fin N) = a.1 := by
        by_contra hne'; exact hd' (h1 _ hne')
      have := congrArg Fin.val (e0.trans ed.symm)
      simp at this
      omega
    have hordered (x y : Fin N × Fin 2) (hxy : x.1.val < y.1.val)
        (hxy_eq : w = (majWord x).combine (majWord y)) : x = a₀ ∧ y = b₀ := by
      rcases x with ⟨xi, x2⟩
      rcases y with ⟨yi, y2⟩
      dsimp only at hxy ⊢
      have hx0 : xi.val = 0 := by
        by_contra hpos
        have h0 := congrFun hxy_eq ⟨0, by omega⟩
        rw [majWord_combine_letter hxy ⟨0, by omega⟩] at h0
        have hlt : (⟨0, by omega⟩ : Fin N).val < xi.val := by simp; omega
        simp only [hlt, ↓reduceIte] at h0
        exact ((hw_active ⟨0, by omega⟩).mpr (Nat.zero_le d)) h0
      have hyd : yi.val = d := by
        by_contra hne_d
        by_cases hlt_d : yi.val < d
        · have hd' := congrFun hxy_eq ⟨d, hdN⟩
          rw [majWord_combine_letter hxy ⟨d, hdN⟩] at hd'
          have h1 : ¬ d < xi.val := by omega
          have h2 : d ≠ xi.val := by omega
          have h3 : ¬ d < yi.val := by omega
          have h4 : d ≠ yi.val := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte] at hd'
          exact ((hw_active ⟨d, hdN⟩).mpr le_rfl) hd'
        · have hgt_d : d < yi.val := by omega
          have hy := congrFun hxy_eq yi
          rw [majWord_combine_letter hxy yi] at hy
          have h1 : ¬ yi.val < xi.val := by omega
          have h2 : yi.val ≠ xi.val := by omega
          simp only [h1, h2, lt_irrefl, ↓reduceIte] at hy
          have hwy : w yi = .I := by
            by_contra hact
            have := (hw_active yi).mp hact; omega
          rw [hwy] at hy
          fin_cases y2 <;> simp at hy
      have hx2 : x2 = α := by
        have h0 := congrFun hxy_eq ⟨0, by omega⟩
        rw [show w ⟨0, by omega⟩ = ((majWord a₀).combine (majWord b₀)) ⟨0, by omega⟩ from rfl,
          majWord_combine_letter hlt0 ⟨0, by omega⟩, majWord_combine_letter hxy ⟨0, by omega⟩] at h0
        simp only [hx0, Nat.not_lt_zero, ↓reduceIte] at h0
        change (if α = 0 then Pauli.Y else .X) = (if x2 = 0 then Pauli.Y else .X) at h0
        fin_cases x2 <;> fin_cases α <;> simp_all
      have hy2 : y2 = β := by
        have hd' := congrFun hxy_eq ⟨d, hdN⟩
        rw [show w ⟨d, hdN⟩ = ((majWord a₀).combine (majWord b₀)) ⟨d, hdN⟩ from rfl,
          majWord_combine_letter hlt0 ⟨d, hdN⟩, majWord_combine_letter hxy ⟨d, hdN⟩] at hd'
        have h1 : ¬ d < 0 := Nat.not_lt_zero d
        have h2 : d ≠ 0 := by omega
        dsimp only [a₀, b₀] at hd'
        simp only [hx0, hyd, h1, h2, lt_irrefl, ↓reduceIte] at hd'
        change (if β = 0 then Pauli.X else .Y) = (if y2 = 0 then Pauli.X else .Y) at hd'
        fin_cases y2 <;> fin_cases β <;> simp_all
      exact ⟨Prod.ext (Fin.ext hx0) hx2, Prod.ext (Fin.ext hyd) hy2⟩
    rcases lt_or_gt_of_ne (fun hv => hne_site (Fin.ext hv)) with hlt | hgt
    · exact Or.inl (hordered a b hlt heq)
    · have heq' : w = (majWord b).combine (majWord a) := by
        rw [heq]; funext k; exact pauli_combine_comm _ _
      obtain ⟨hb, ha⟩ := hordered b a hgt heq'
      exact Or.inr ⟨ha, hb⟩
  have hcoeff : w.coeff (quad B) =
      Complex.I * (B a₀ b₀ : ℂ) * (majWord a₀).phase (majWord b₀) := by
    rw [quad, PauliWord.coeff_smul, coeff_sum]
    have hne0 : a₀ ≠ b₀ := fun h => by
      have := congrArg (fun x : Fin N × Fin 2 => x.1.val) h
      simp [a₀, b₀] at this; omega
    have hinner (a : Fin N × Fin 2) :
        w.coeff (∑ b, (B a b : ℂ) • (majOp a * majOp b)) =
          (if a = a₀ then (B a₀ b₀ : ℂ) * (majWord a₀).phase (majWord b₀) else 0) +
          (if a = b₀ then (B b₀ a₀ : ℂ) * (majWord b₀).phase (majWord a₀) else 0) := by
      rw [coeff_sum]
      by_cases ha1 : a = a₀
      · subst ha1
        simp only [↓reduceIte, hne0, add_zero]
        rw [Finset.sum_eq_single b₀]
        · rw [PauliWord.coeff_smul, majOp, majOp, PauliWord.matrix_mul, PauliWord.coeff_smul,
            PauliWord.coeff_matrix, ite_eq_left rfl, mul_one, mul_comm]
        · intro b _ hb
          rw [PauliWord.coeff_smul, majOp, majOp, PauliWord.matrix_mul, PauliWord.coeff_smul,
            PauliWord.coeff_matrix, ite_eq_right, mul_zero, mul_zero]
          intro heq
          rcases huniq a₀ b heq with ⟨_, rfl⟩ | ⟨hcontra, _⟩
          · exact hb rfl
          · exact hne0 hcontra
        · intro h; exact absurd (Finset.mem_univ b₀) h
      · by_cases ha2 : a = b₀
        · subst ha2
          simp only [ha1, ↓reduceIte, zero_add]
          rw [Finset.sum_eq_single a₀]
          · have hswap : w = (majWord b₀).combine (majWord a₀) := by
              funext k; exact pauli_combine_comm _ _
            rw [PauliWord.coeff_smul, majOp, majOp, PauliWord.matrix_mul, PauliWord.coeff_smul,
              PauliWord.coeff_matrix, ite_eq_left hswap, mul_one, mul_comm]
          · intro b _ hb
            rw [PauliWord.coeff_smul, majOp, majOp, PauliWord.matrix_mul, PauliWord.coeff_smul,
              PauliWord.coeff_matrix, ite_eq_right, mul_zero, mul_zero]
            intro heq
            rcases huniq b₀ b heq with ⟨hcontra, _⟩ | ⟨_, rfl⟩
            · exact hne0 hcontra.symm
            · exact hb rfl
          · intro h; exact absurd (Finset.mem_univ a₀) h
        · simp only [ha1, ha2, ↓reduceIte, add_zero]
          refine Finset.sum_eq_zero fun b _ => ?_
          rw [PauliWord.coeff_smul, majOp, majOp, PauliWord.matrix_mul, PauliWord.coeff_smul,
            PauliWord.coeff_matrix, ite_eq_right, mul_zero, mul_zero]
          intro heq
          rcases huniq a b heq with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact ha1 h1
          · exact ha2 h2
    simp only [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hBba : B b₀ a₀ = -B a₀ b₀ := by
      have := congrFun (congrFun hskew a₀) b₀; simpa [Matrix.transpose_apply] using this
    have hph_swap : (majWord b₀).phase (majWord a₀) = -((majWord a₀).phase (majWord b₀)) := by
      have hmul := majOp_anticomm hne0
      rw [majOp, majOp, PauliWord.matrix_mul, PauliWord.matrix_mul] at hmul
      have hswap : (majWord b₀).combine (majWord a₀) = w := by
        funext k; exact (pauli_combine_comm _ _).symm
      rw [hswap, show (majWord a₀).combine (majWord b₀) = w from rfl, ← neg_smul] at hmul
      have hc := congrArg w.coeff hmul
      rw [PauliWord.coeff_smul, PauliWord.coeff_smul, PauliWord.coeff_matrix, ite_eq_left rfl,
        mul_one, mul_one] at hc
      linear_combination hc
    rw [hBba, Complex.ofReal_neg, hph_swap]
    ring
  intro hmem
  have hz := PauliWord.coeff_eq_zero_of_not_within hmem w hnotWithin
  rw [hcoeff] at hz
  have hph_ne : (majWord a₀).phase (majWord b₀) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pauli_phase_ne_zero _ _
  exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hne)) hph_ne hz

/-! ### Block-tridiagonal planar Hamiltonian matrix and odd-power spectrum -/

def diagBlock (hz : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -hz; hz, 0]

def stepBlock (J00 J01 J10 J11 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![J10, J11; -J00, -J01]

def hamMat (N : ℕ) (J00 J01 J10 J11 hz : ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  fun a b =>
    if a.1 = b.1 then diagBlock hz a.2 b.2
    else if a.1.val + 1 = b.1.val then stepBlock J00 J01 J10 J11 a.2 b.2
    else if b.1.val + 1 = a.1.val then -(stepBlock J00 J01 J10 J11 b.2 a.2)
    else 0

theorem hamMat_skew (N : ℕ) (J00 J01 J10 J11 hz : ℝ) :
    (hamMat N J00 J01 J10 J11 hz).transpose = -(hamMat N J00 J01 J10 J11 hz) := by
  ext ⟨i, α⟩ ⟨j, β⟩
  simp only [Matrix.transpose_apply, Matrix.neg_apply, hamMat]
  by_cases h1 : j = i
  · subst h1
    simp only [↓reduceIte]
    fin_cases α <;> fin_cases β <;> simp [diagBlock]
  · have h1' : i ≠ j := Ne.symm h1
    by_cases h2 : j.val + 1 = i.val
    · have h2' : ¬ i.val + 1 = j.val := by omega
      simp [h1, h1', h2, h2']
    · by_cases h3 : i.val + 1 = j.val
      · simp [h1, h1', h2, h3]
      · simp [h1, h1', h2, h3]

theorem hamMat_hasBandwidth (N : ℕ) (J00 J01 J10 J11 hz : ℝ) :
    HasBandwidth (hamMat N J00 J01 J10 J11 hz) 1 := by
  intro i j α β hfar
  simp only [hamMat]
  have h1 : i ≠ j := fun h => by subst h; omega
  have h2 : i.val + 1 ≠ j.val := by omega
  have h3 : j.val + 1 ≠ i.val := by omega
  simp [h1, h2, h3]

theorem pow_odd_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.transpose = -A) (k : ℕ) :
    (A ^ (2 * k + 1)).transpose = -(A ^ (2 * k + 1)) := by
  rw [Matrix.transpose_pow, hA, neg_pow, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_mul]

theorem hasBandwidth_mul {N d₁ d₂ : ℕ}
    {A B : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ}
    (hA : HasBandwidth A d₁) (hB : HasBandwidth B d₂) :
    HasBandwidth (A * B) (d₁ + d₂) := by
  intro i j α β hfar
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun γ _ => ?_
  by_cases hk : i.val + d₁ < k.val ∨ k.val + d₁ < i.val
  · rw [hA i k α γ hk, zero_mul]
  · have hkj : k.val + d₂ < j.val ∨ j.val + d₂ < k.val := by omega
    rw [hB k j γ β hkj, mul_zero]

theorem hamMat_pow_bw_top (N : ℕ) (J00 J01 J10 J11 hz : ℝ) (m : ℕ) :
    HasBandwidth (hamMat N J00 J01 J10 J11 hz ^ m) m ∧
      ∀ (i : Fin N) (hi : i.val + m < N) (α β : Fin 2),
        (hamMat N J00 J01 J10 J11 hz ^ m) (i, α) (⟨i.val + m, hi⟩, β) =
          (stepBlock J00 J01 J10 J11 ^ m) α β := by
  set A := hamMat N J00 J01 J10 J11 hz
  set T := stepBlock J00 J01 J10 J11
  have hAbw : HasBandwidth A 1 := hamMat_hasBandwidth N J00 J01 J10 J11 hz
  induction m with
  | zero =>
    refine ⟨?_, fun i hi α β => ?_⟩
    · intro i j α β hfar
      have hne : (i, α) ≠ (j, β) := fun h => by
        have := congrArg (fun x : Fin N × Fin 2 => x.1.val) h; dsimp at this; omega
      simp [hne]
    · have hi' : (⟨i.val + 0, hi⟩ : Fin N) = i := Fin.ext (Nat.add_zero _)
      rw [pow_zero, pow_zero, hi']
      simp [Matrix.one_apply]
  | succ m ih =>
    obtain ⟨hbw, htop⟩ := ih
    refine ⟨?_, fun i hi α β => ?_⟩
    · rw [pow_succ]; exact hasBandwidth_mul hbw hAbw
    · rw [pow_succ, pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
      let k₀ : Fin N := ⟨i.val + m, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun γ _ => ?_
        rw [htop i (by omega) α γ]
        congr 1
        simp only [A, hamMat]
        have h1 : k₀ ≠ ⟨i.val + (m + 1), hi⟩ := fun h => by
          have := congrArg Fin.val h; dsimp [k₀] at this; omega
        have h2 : k₀.val + 1 = (⟨i.val + (m + 1), hi⟩ : Fin N).val := by dsimp [k₀]; omega
        simp [h1, h2, T]
      · intro k _ hk
        refine Finset.sum_eq_zero fun γ _ => ?_
        by_cases hfar : i.val + m < k.val ∨ k.val + m < i.val
        · rw [hbw i k α γ hfar, zero_mul]
        · have hk2 : k.val + 1 < i.val + (m + 1) ∨ i.val + (m + 1) + 1 < k.val := by
            have hkne : k.val ≠ i.val + m := fun hv => hk (Fin.ext hv)
            omega
          rw [hAbw k ⟨i.val + (m + 1), hi⟩ γ β hk2, mul_zero]
      · intro h; exact absurd (Finset.mem_univ k₀) h

theorem mat2_pow_ne_zero {T : Matrix (Fin 2) (Fin 2) ℝ}
    (h : T.det ≠ 0 ∨ T.trace ≠ 0) (m : ℕ) :
    ∃ α β : Fin 2, (T ^ (m + 1)) α β ≠ 0 := by
  have hne : T ^ (m + 1) ≠ 0 := by
    by_cases hdet : T.det ≠ 0
    · intro h0
      have hd : (T ^ (m + 1)).det = 0 := by rw [h0]; simp
      rw [Matrix.det_pow] at hd
      exact pow_ne_zero (m + 1) hdet hd
    · push Not at hdet
      have htr : T.trace ≠ 0 := h.resolve_left (not_not.mpr hdet)
      have hsq : T * T = T.trace • T := by
        rw [Matrix.det_fin_two] at hdet
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]
        · linear_combination -hdet
        · ring
        · ring
        · linear_combination -hdet
      have hpow : ∀ n : ℕ, T ^ (n + 1) = (T.trace ^ n) • T := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ, ihn, Matrix.smul_mul, hsq, smul_smul, pow_succ]
      intro h0
      rw [hpow m] at h0
      have ht := congrArg Matrix.trace h0
      simp only [Matrix.trace_smul, Matrix.trace_zero, smul_eq_mul] at ht
      exact mul_ne_zero (pow_ne_zero m htr) htr ht
  by_contra hall
  push Not at hall
  exact hne (Matrix.ext hall)

theorem ising_hamMat_odd_pow (N : ℕ) (c hz : ℝ) (k : ℕ) :
    HasBandwidth (hamMat N c 0 0 0 hz ^ (2 * k + 1)) (k + 1) ∧
      ∀ (h : k + 1 < N),
        (hamMat N c 0 0 0 hz ^ (2 * k + 1)) (⟨0, by omega⟩, 1) (⟨k + 1, h⟩, 0) =
          -(c ^ (k + 1) * hz ^ k) := by
  set A := hamMat N c 0 0 0 hz
  set T := stepBlock c 0 0 0
  set D := diagBlock hz
  have hAbw : HasBandwidth A 1 := hamMat_hasBandwidth N c 0 0 0 hz
  have hTT : T * T = 0 := by
    ext α β; fin_cases α <;> fin_cases β <;> simp [T, stepBlock, Matrix.mul_apply, Fin.sum_univ_two]
  have hDT_TD : D * T + T * D = (c * hz) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext α β; fin_cases α <;> fin_cases β <;>
      simp [D, T, diagBlock, stepBlock]; ring
  have hA2_bw : HasBandwidth (A ^ 2) 1 := by
    intro i j α β hfar
    by_cases hfar2 : i.val + 2 < j.val ∨ j.val + 2 < i.val
    · rw [sq]; exact hasBandwidth_mul hAbw hAbw i j α β hfar2
    · rw [sq, Matrix.mul_apply, Fintype.sum_prod_type]
      rcases hfar with hij | hji
      · have heq : j.val = i.val + 2 := by omega
        let k₀ : Fin N := ⟨i.val + 1, by have := j.isLt; omega⟩
        rw [Finset.sum_eq_single k₀]
        · have h1 : i ≠ k₀ := fun h => by have := congrArg Fin.val h; dsimp [k₀] at this; omega
          have h2 : i.val + 1 = k₀.val := by dsimp [k₀]
          have h3 : k₀ ≠ j := fun h => by have := congrArg Fin.val h; dsimp [k₀] at this; omega
          have h4 : k₀.val + 1 = j.val := by dsimp [k₀]; omega
          have : ∑ γ : Fin 2, A (i, α) (k₀, γ) * A (k₀, γ) (j, β) = (T * T) α β := by
            simp only [Matrix.mul_apply, A, hamMat, h1, h2, h3, h4, ↓reduceIte, T]
          rw [this, hTT]; rfl
        · intro k _ hk
          refine Finset.sum_eq_zero fun γ _ => ?_
          have hkne : k.val ≠ i.val + 1 := fun hv => hk (Fin.ext hv)
          by_cases h1 : i.val + 1 < k.val ∨ k.val + 1 < i.val
          · rw [hAbw i k α γ h1, zero_mul]
          · have h2 : k.val + 1 < j.val ∨ j.val + 1 < k.val := by omega
            rw [hAbw k j γ β h2, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k₀) h
      · have heq : i.val = j.val + 2 := by omega
        let k₀ : Fin N := ⟨j.val + 1, by have := i.isLt; omega⟩
        rw [Finset.sum_eq_single k₀]
        · have h1 : i ≠ k₀ := fun h => by have := congrArg Fin.val h; dsimp [k₀] at this; omega
          have h2 : ¬ i.val + 1 = k₀.val := by dsimp [k₀]; omega
          have h3 : k₀.val + 1 = i.val := by dsimp [k₀]; omega
          have h4 : k₀ ≠ j := fun h => by have := congrArg Fin.val h; dsimp [k₀] at this; omega
          have h5 : ¬ k₀.val + 1 = j.val := by dsimp [k₀]; omega
          have h6 : j.val + 1 = k₀.val := by dsimp [k₀]
          have : ∑ γ : Fin 2, A (i, α) (k₀, γ) * A (k₀, γ) (j, β) = (T * T) β α := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun γ _ => ?_
            dsimp only [A, hamMat]
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h4, ite_eq_right h5,
              ite_eq_left h6]
            dsimp only [T]; ring
          rw [this, hTT]; rfl
        · intro k _ hk
          refine Finset.sum_eq_zero fun γ _ => ?_
          have hkne : k.val ≠ j.val + 1 := fun hv => hk (Fin.ext hv)
          by_cases h1 : i.val + 1 < k.val ∨ k.val + 1 < i.val
          · rw [hAbw i k α γ h1, zero_mul]
          · have h2 : k.val + 1 < j.val ∨ j.val + 1 < k.val := by omega
            rw [hAbw k j γ β h2, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k₀) h
  have hA2_top (i : Fin N) (hi : i.val + 1 < N) (α β : Fin 2) :
      (A ^ 2) (i, α) (⟨i.val + 1, hi⟩, β) = (c * hz) * (1 : Matrix (Fin 2) (Fin 2) ℝ) α β := by
    rw [sq, Matrix.mul_apply, Fintype.sum_prod_type]
    let j : Fin N := ⟨i.val + 1, hi⟩
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [j] at this; omega
    have hsplit :
        ∑ k : Fin N, ∑ γ : Fin 2, A (i, α) (k, γ) * A (k, γ) (j, β) =
          (∑ γ : Fin 2, A (i, α) (i, γ) * A (i, γ) (j, β)) +
          (∑ γ : Fin 2, A (i, α) (j, γ) * A (j, γ) (j, β)) := by
      have hpair : ∑ k ∈ ({i, j} : Finset (Fin N)),
          ∑ γ : Fin 2, A (i, α) (k, γ) * A (k, γ) (j, β) =
          (∑ γ : Fin 2, A (i, α) (i, γ) * A (i, γ) (j, β)) +
          (∑ γ : Fin 2, A (i, α) (j, γ) * A (j, γ) (j, β)) :=
        Finset.sum_pair hij
      rw [← hpair]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      refine Finset.sum_eq_zero fun γ _ => ?_
      have hki : k.val ≠ i.val := fun hv => hk.1 (Fin.ext hv)
      have hkj : k.val ≠ i.val + 1 := fun hv => hk.2 (Fin.ext hv)
      by_cases h1 : i.val + 1 < k.val ∨ k.val + 1 < i.val
      · rw [hAbw i k α γ h1, zero_mul]
      · have h2 : k.val + 1 < j.val ∨ j.val + 1 < k.val := by dsimp [j]; omega
        rw [hAbw k j γ β h2, mul_zero]
    rw [hsplit]
    have hDT : (∑ γ : Fin 2, A (i, α) (i, γ) * A (i, γ) (j, β)) +
        (∑ γ : Fin 2, A (i, α) (j, γ) * A (j, γ) (j, β)) = (D * T + T * D) α β := by
      simp only [Matrix.add_apply, Matrix.mul_apply, A, hamMat, hij, ↓reduceIte,
        show i.val + 1 = j.val from rfl, D, T]
    rw [hDT, hDT_TD, Matrix.smul_apply, smul_eq_mul]
  have heven : ∀ m : ℕ,
      HasBandwidth (A ^ (2 * m)) m ∧
      ∀ (i : Fin N) (hi : i.val + m < N) (α β : Fin 2),
        (A ^ (2 * m)) (i, α) (⟨i.val + m, hi⟩, β) =
          (c * hz) ^ m * (1 : Matrix (Fin 2) (Fin 2) ℝ) α β := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, fun i hi α β => ?_⟩
      · intro i j α β hfar
        have hne : (i, α) ≠ (j, β) := fun h => by
          have := congrArg (fun x : Fin N × Fin 2 => x.1.val) h; dsimp at this; omega
        simp [hne]
      · have hi' : (⟨i.val + 0, hi⟩ : Fin N) = i := Fin.ext (Nat.add_zero _)
        rw [Nat.mul_zero, pow_zero, pow_zero, one_mul, hi']
        simp [Matrix.one_apply]
    | succ m ihm =>
      obtain ⟨hbw, htop⟩ := ihm
      have hpow : A ^ (2 * (m + 1)) = A ^ (2 * m) * A ^ 2 := by
        rw [← pow_add, show 2 * m + 2 = 2 * (m + 1) by omega]
      refine ⟨hpow ▸ hasBandwidth_mul hbw hA2_bw, fun i hi α β => ?_⟩
      rw [hpow, Matrix.mul_apply, Fintype.sum_prod_type]
      let k₀ : Fin N := ⟨i.val + m, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · have hstep (γ : Fin 2) :
            (A ^ 2) (k₀, γ) (⟨i.val + (m + 1), hi⟩, β) =
              (c * hz) * (1 : Matrix (Fin 2) (Fin 2) ℝ) γ β := by
          have heq : (⟨i.val + (m + 1), hi⟩ : Fin N) = ⟨k₀.val + 1, by dsimp [k₀]; omega⟩ := by
            apply Fin.ext; dsimp [k₀]; omega
          rw [heq]
          exact hA2_top k₀ (by dsimp [k₀]; omega) γ β
        have hleft (γ : Fin 2) :
            (A ^ (2 * m)) (i, α) (k₀, γ) =
              (c * hz) ^ m * (1 : Matrix (Fin 2) (Fin 2) ℝ) α γ := htop i (by omega) α γ
        simp only [hleft, hstep, Matrix.one_apply, Fin.sum_univ_two]
        match α, β with
        | 0, 0 => simp [pow_succ]
        | 0, 1 => simp
        | 1, 0 => simp
        | 1, 1 => simp [pow_succ]
      · intro k _ hk
        refine Finset.sum_eq_zero fun γ _ => ?_
        have hkne : k.val ≠ i.val + m := fun hv => hk (Fin.ext hv)
        by_cases h1 : i.val + m < k.val ∨ k.val + m < i.val
        · rw [hbw i k α γ h1, zero_mul]
        · have h2 : k.val + 1 < i.val + (m + 1) ∨ i.val + (m + 1) + 1 < k.val := by omega
          rw [hA2_bw k ⟨i.val + (m + 1), hi⟩ γ β h2, mul_zero]
      · intro h; exact absurd (Finset.mem_univ k₀) h
  obtain ⟨hbw_even, htop_even⟩ := heven k
  refine ⟨?_, fun hkN => ?_⟩
  · rw [pow_succ]; exact hasBandwidth_mul hbw_even hAbw
  · rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    let k₀ : Fin N := ⟨k, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · have hk₀_eq : k₀ = ⟨(⟨0, by omega⟩ : Fin N).val + k, by change 0 + k < N; omega⟩ := by
        apply Fin.ext; simp [k₀]
      have h1 : k₀ ≠ ⟨k + 1, hkN⟩ := fun h => by
        have := congrArg Fin.val h; dsimp [k₀] at this; omega
      have h2 : k₀.val + 1 = (⟨k + 1, hkN⟩ : Fin N).val := by dsimp [k₀]
      have hleft (γ : Fin 2) :
          (A ^ (2 * k)) (⟨0, by omega⟩, 1) (k₀, γ) =
            (c * hz) ^ k * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 γ := by
        rw [hk₀_eq]
        exact htop_even ⟨0, by omega⟩ (by change 0 + k < N; omega) 1 γ
      simp only [hleft, A, hamMat, h1, h2, ↓reduceIte, stepBlock, Matrix.one_apply,
        Fin.sum_univ_two]
      simp [pow_succ]
      ring
    · intro j _ hj
      refine Finset.sum_eq_zero fun γ _ => ?_
      have hjne : j.val ≠ k := fun hv => hj (Fin.ext hv)
      by_cases h1 : 0 + k < j.val ∨ j.val + k < 0
      · rw [hbw_even ⟨0, by omega⟩ j 1 γ h1, zero_mul]
      · have h2 : j.val + 1 < k + 1 ∨ k + 1 + 1 < j.val := by omega
        rw [hAbw j ⟨k + 1, hkN⟩ γ 0 h2, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k₀) h

/-! ### Matching `quad (hamMat ...)` to `SpinHalfNearestNeighbor.hamiltonian .openFree` -/

private theorem majOp_diag_mul {N : ℕ} (i : Fin N) :
    majOp (i, 0) * majOp (i, 1) = Complex.I • Op.site Pauli.Z.matrix i := by
  rw [majOp, majOp, PauliWord.matrix_mul]
  have hcomb : (majWord (i, 0)).combine (majWord (i, 1)) = fun k => if k = i then .Z else .I := by
    funext k
    simp only [PauliWord.combine, majWord]
    by_cases h1 : k.val < i.val
    · have hne : k ≠ i := fun h => by subst h; omega
      simp [h1, hne, Pauli.combine]
    · by_cases h2 : k.val = i.val
      · have heq : k = i := Fin.ext h2
        simp [heq, Pauli.combine]
      · have hne : k ≠ i := fun h => h2 (congrArg Fin.val h)
        simp [h1, h2, hne, Pauli.combine]
  have hph : (majWord (i, 0)).phase (majWord (i, 1)) = Complex.I := by
    simp only [PauliWord.phase]
    rw [Finset.prod_eq_single i]
    · simp [majWord, Pauli.phase]
    · intro k _ hk
      have hne : k.val ≠ i.val := fun hv => hk (Fin.ext hv)
      by_cases hlt : k.val < i.val
      · simp [majWord, hlt, Pauli.phase]
      · simp [majWord, hlt, hne, Pauli.phase]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hcomb, hph]
  congr 1
  rw [PauliWord.matrix, PauliString.toOp, Op.site]
  congr 1
  funext k
  by_cases h : k = i <;> simp [h, Pauli.matrix]

private theorem majOp_adj_mul {N : ℕ} (h₂ : 2 ≤ N) (i : Fin N) (hi : i.val + 1 < N)
    (α β : Fin 2) :
    Complex.I • (majOp (i, α) * majOp (⟨i.val + 1, hi⟩, β)) =
      (if α = 0 then (1 : ℂ) else -1) •
        Op.embed (Chain.shift i h₂)
          (PauliString.toOp ![if α = 0 then Pauli.Y else .X, if β = 0 then .X else .Y]) := by
  let j : Fin N := ⟨i.val + 1, hi⟩
  have hlt : i.val < j.val := by dsimp [j]; omega
  rw [majOp, majOp, PauliWord.matrix_mul, smul_smul]
  have hword : ((majWord (i, α)).combine (majWord (j, β))).matrix =
      Op.embed (Chain.shift i h₂)
        (PauliString.toOp ![if α = 0 then Pauli.Y else .X, if β = 0 then .X else .Y]) := by
    symm
    refine PauliWord.embed_matrix (Chain.shift i h₂) _ _ (fun a => ?_) (fun k hk => ?_)
    · rw [majWord_combine_letter hlt]
      match a with
      | 0 =>
        simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt i.isLt]
      | 1 =>
        have h1 : ¬ i.val + 1 < i.val := by omega
        simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt hi, j, h1]
    · rw [majWord_combine_letter hlt]
      have hk1 : k.val ≠ i.val := fun hv => hk ⟨0, Fin.ext (by
        simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt i.isLt, hv])⟩
      have hk2 : k.val ≠ i.val + 1 := fun hv => hk ⟨1, Fin.ext (by
        simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt hi, hv])⟩
      have hk_out : k.val < i.val ∨ j.val < k.val := by dsimp [j]; omega
      rcases hk_out with h1 | h2
      · simp [h1]
      · have a1 : ¬ k.val < i.val := by dsimp [j] at h2; omega
        have a2 : ¬ k.val < j.val := by omega
        have a3 : k.val ≠ j.val := by omega
        simp [a1, hk1, a2, a3]
  rw [hword]
  congr 1
  have hph : (majWord (i, α)).phase (majWord (j, β)) =
      if α = 0 then -Complex.I else Complex.I := by
    simp only [PauliWord.phase]
    rw [Finset.prod_eq_single i]
    · simp only [majWord, lt_irrefl, ↓reduceIte, hlt]
      fin_cases α <;> simp [Pauli.phase]
    · intro k _ hk
      have hkne : k.val ≠ i.val := fun hv => hk (Fin.ext hv)
      by_cases h1 : k.val < i.val
      · have h2 : k.val < j.val := by omega
        simp [majWord, h1, h2, Pauli.phase]
      · simp only [majWord, h1, hkne, ↓reduceIte]
        cases (majWord (j, β) k) <;> rfl
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hph]
  match α with
  | 0 => simp [Complex.I_mul_I]
  | 1 => simp [Complex.I_mul_I]

theorem quad_hamMat_eq_hamiltonian {q : Parameters} {hz : ℝ}
    (hrow : ∀ k, q.J 2 k = 0) (hcol : ∀ k, q.J k 2 = 0) (hb : q.b = ![0, 0, hz])
    (N : ℕ) :
    quad (hamMat N (q.J 0 0) (q.J 0 1) (q.J 1 0) (q.J 1 1) hz) =
      hamiltonian .openFree q N := by
  by_cases hN0 : N = 0
  · subst hN0
    simp [quad, hamiltonian]
  set A := hamMat N (q.J 0 0) (q.J 0 1) (q.J 1 0) (q.J 1 1) hz
  set T := stepBlock (q.J 0 0) (q.J 0 1) (q.J 1 0) (q.J 1 1)
  have hskew := hamMat_skew N (q.J 0 0) (q.J 0 1) (q.J 1 0) (q.J 1 1) hz
  rw [quad]
  simp only [Fintype.sum_prod_type]
  have hsplit_inner (i : Fin N) :
      (∑ α : Fin 2, ∑ j : Fin N, ∑ β : Fin 2, (A (i, α) (j, β) : ℂ) • (majOp (i, α) * majOp (j, β))) =
      (∑ α : Fin 2, ∑ β : Fin 2, (A (i, α) (i, β) : ℂ) • (majOp (i, α) * majOp (i, β))) +
      (if hi : i.val + 1 < N then
        ∑ α : Fin 2, ∑ β : Fin 2,
          (A (i, α) (⟨i.val + 1, hi⟩, β) : ℂ) • (majOp (i, α) * majOp (⟨i.val + 1, hi⟩, β))
      else 0) +
      (if hi' : 0 < i.val then
        ∑ α : Fin 2, ∑ β : Fin 2,
          (A (i, α) (⟨i.val - 1, by omega⟩, β) : ℂ) • (majOp (i, α) * majOp (⟨i.val - 1, by omega⟩, β))
      else 0) := by
    rw [Finset.sum_comm]
    have hsub : ∀ j : Fin N,
        (j ≠ i ∧ j.val ≠ i.val + 1 ∧ i.val ≠ j.val + 1) →
        ∑ α : Fin 2, ∑ β : Fin 2, (A (i, α) (j, β) : ℂ) • (majOp (i, α) * majOp (j, β)) = 0 := by
      intro j ⟨h1, h2, h3⟩
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
      have h0 : A (i, α) (j, β) = 0 := by
        simp [A, hamMat, Ne.symm h1, Ne.symm h2, Ne.symm h3]
      rw [h0, Complex.ofReal_zero, zero_smul]
    let f : Fin N → Op (Fin 2) (Fin N) := fun j =>
      ∑ α : Fin 2, ∑ β : Fin 2, (A (i, α) (j, β) : ℂ) • (majOp (i, α) * majOp (j, β))
    change ∑ j : Fin N, f j = f i + (if hi : i.val + 1 < N then f ⟨i.val + 1, hi⟩ else 0) +
      (if hi' : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0)
    have hset : ∑ j : Fin N, f j =
        ∑ j ∈ ({i} ∪ (if hi : i.val + 1 < N then {⟨i.val + 1, hi⟩} else ∅) ∪
          (if hi' : 0 < i.val then {⟨i.val - 1, by omega⟩} else ∅) : Finset (Fin N)), f j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      apply hsub j
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hj
      refine ⟨hj.1.1, fun h => ?_, fun h => ?_⟩
      · have hi : i.val + 1 < N := by omega
        exact hj.1.2 (by simp [hi, Fin.ext_iff, h])
      · have hi' : 0 < i.val := by omega
        exact hj.2 (by simp [hi', Fin.ext_iff]; omega)
    rw [hset, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
    · split_ifs <;> simp
    · split_ifs <;> simp [Fin.ext_iff]
    · split_ifs <;> simp [Fin.ext_iff]
      all_goals omega
  simp only [hsplit_inner, Finset.sum_add_distrib, smul_add]
  have hdiag :
      (Complex.I / 2) • ∑ i : Fin N, ∑ α : Fin 2, ∑ β : Fin 2,
        (A (i, α) (i, β) : ℂ) • (majOp (i, α) * majOp (i, β)) =
      ∑ α : Fin 3, (q.b α : ℂ) • ∑ j : Fin N, Op.site (axis α).matrix j := by
    rw [Fin.sum_univ_three]
    simp only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Complex.ofReal_zero, zero_smul, zero_add, axis]
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne10 : (i, (1 : Fin 2)) ≠ (i, 0) := fun h => by
      have := congrArg Prod.snd h; simp at this
    simp only [Fin.sum_univ_two, A, hamMat, ↓reduceIte, diagBlock, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.ofReal_zero, Complex.ofReal_neg, zero_smul, zero_add, add_zero]
    rw [majOp_anticomm hne10, majOp_diag_mul i, smul_neg, neg_smul, smul_smul,
      ← neg_smul, ← add_smul, smul_smul]
    congr 1
    linear_combination -(hz : ℂ) * Complex.I_sq
  have hsub_eq_sup :
      (∑ i : Fin N, if hi' : 0 < i.val then
        ∑ α : Fin 2, ∑ β : Fin 2,
          (A (i, α) (⟨i.val - 1, by omega⟩, β) : ℂ) • (majOp (i, α) * majOp (⟨i.val - 1, by omega⟩, β))
      else 0) =
      (∑ i : Fin N, if hi : i.val + 1 < N then
        ∑ α : Fin 2, ∑ β : Fin 2,
          (A (i, α) (⟨i.val + 1, hi⟩, β) : ℂ) • (majOp (i, α) * majOp (⟨i.val + 1, hi⟩, β))
      else 0) := by
    have h1 :
        (∑ i : Fin N, if hi' : 0 < i.val then
          ∑ α : Fin 2, ∑ β : Fin 2,
            (A (i, α) (⟨i.val - 1, by omega⟩, β) : ℂ) • (majOp (i, α) * majOp (⟨i.val - 1, by omega⟩, β))
        else 0) =
        ∑ k ∈ Finset.range (N - 1),
          if hk : k + 1 < N then
            ∑ α : Fin 2, ∑ β : Fin 2,
              (A (⟨k + 1, hk⟩, α) (⟨k, by omega⟩, β) : ℂ) •
                (majOp (⟨k + 1, hk⟩, α) * majOp (⟨k, by omega⟩, β))
          else 0 := by
      rw [← Finset.sum_filter_ne_zero]
      symm
      rw [← Finset.sum_filter_ne_zero]
      refine Finset.sum_nbij'
        (fun k => if hk : k + 1 < N then ⟨k + 1, hk⟩ else ⟨0, by omega⟩)
        (fun i => i.val - 1) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have hkN : k + 1 < N := by omega
        have hpos : 0 < k + 1 := Nat.succ_pos k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hkN, ↓reduceDIte] at hk ⊢
        simpa [hpos] using hk.2
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hi0 : 0 < i.val := by
          by_contra h0; simp [h0] at hi
        have hiN : i.val - 1 + 1 < N := by have := i.isLt; omega
        simp only [Finset.mem_filter, Finset.mem_range, hiN, ↓reduceDIte]
        refine ⟨by have := i.isLt; omega, ?_⟩
        have heq : (⟨i.val - 1 + 1, hiN⟩ : Fin N) = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
        simpa [hi0, heq] using hi
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have hkN : k + 1 < N := by omega
        simp [hkN]
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hi0 : 0 < i.val := by
          by_contra h0; simp [h0] at hi
        have hiN : i.val - 1 + 1 < N := by have := i.isLt; omega
        simp only [hiN, ↓reduceDIte]
        exact Fin.ext (by change i.val - 1 + 1 = i.val; omega)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have hkN : k + 1 < N := by omega
        simp [hkN]
    have h2 :
        (∑ i : Fin N, if hi : i.val + 1 < N then
          ∑ α : Fin 2, ∑ β : Fin 2,
            (A (i, α) (⟨i.val + 1, hi⟩, β) : ℂ) • (majOp (i, α) * majOp (⟨i.val + 1, hi⟩, β))
        else 0) =
        ∑ k ∈ Finset.range (N - 1),
          if hk : k + 1 < N then
            ∑ α : Fin 2, ∑ β : Fin 2,
              (A (⟨k, by omega⟩, α) (⟨k + 1, hk⟩, β) : ℂ) •
                (majOp (⟨k, by omega⟩, α) * majOp (⟨k + 1, hk⟩, β))
          else 0 := by
      rw [← Finset.sum_filter_ne_zero]
      symm
      rw [← Finset.sum_filter_ne_zero]
      refine Finset.sum_nbij'
        (fun k => if hk : k + 1 < N then ⟨k, by omega⟩ else ⟨0, by omega⟩)
        (fun i => i.val) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have hkN : k + 1 < N := by omega
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hkN, ↓reduceDIte] at hk ⊢
        exact hk.2
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hiN : i.val + 1 < N := by
          by_contra h0; simp [h0] at hi
        simp only [Finset.mem_filter, Finset.mem_range, hiN, ↓reduceDIte]
        exact ⟨by omega, by simpa [hiN] using hi⟩
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have hkN : k + 1 < N := by omega
        simp [hkN]
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hiN : i.val + 1 < N := by
          by_contra h0; simp [h0] at hi
        simp [hiN]
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have hkN : k + 1 < N := by omega
        simp [hkN]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hkN : k + 1 < N := by omega
    simp only [hkN, ↓reduceDIte]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    have hsk : A (⟨k + 1, hkN⟩, β) (⟨k, by omega⟩, α) = -A (⟨k, by omega⟩, α) (⟨k + 1, hkN⟩, β) := by
      have := congrFun (congrFun hskew (⟨k, by omega⟩, α)) (⟨k + 1, hkN⟩, β)
      simpa [Matrix.transpose_apply] using this
    have hne : ((⟨k + 1, hkN⟩ : Fin N), β) ≠ (⟨k, by omega⟩, α) := fun h => by
      have := congrArg (fun x : Fin N × Fin 2 => x.1.val) h; simp at this
    rw [hsk, Complex.ofReal_neg, majOp_anticomm hne, smul_neg, neg_smul, neg_neg]
  rw [hdiag, hsub_eq_sup, add_assoc, ← smul_add, ← two_smul ℂ, smul_smul,
    show (Complex.I / 2 : ℂ) * 2 = Complex.I by ring, add_comm]
  unfold hamiltonian
  congr 1
  by_cases h₂ : 2 ≤ N
  · rw [dite_eq_left h₂, Chain.translationSum, Finset.smul_sum]
    have hsmul_dite (i : Fin N) :
        Complex.I • (if hi : i.val + 1 < N then
          ∑ α : Fin 2, ∑ β : Fin 2,
            (A (i, α) (⟨i.val + 1, hi⟩, β) : ℂ) • (majOp (i, α) * majOp (⟨i.val + 1, hi⟩, β))
        else 0) =
        if hi : i.val + 1 < N then
          Complex.I • ∑ α : Fin 2, ∑ β : Fin 2,
            (A (i, α) (⟨i.val + 1, hi⟩, β) : ℂ) • (majOp (i, α) * majOp (⟨i.val + 1, hi⟩, β))
        else 0 := by
      split_ifs <;> simp
    simp only [hsmul_dite]
    have hsupp :
        (∑ i ∈ Boundary.starts .openFree N 2,
          if hi : i.val + 1 < N then
            Complex.I • ∑ α : Fin 2, ∑ β : Fin 2,
              (A (i, α) (⟨i.val + 1, hi⟩, β) : ℂ) • (majOp (i, α) * majOp (⟨i.val + 1, hi⟩, β))
          else 0) =
        ∑ i : Fin N,
          if hi : i.val + 1 < N then
            Complex.I • ∑ α : Fin 2, ∑ β : Fin 2,
              (A (i, α) (⟨i.val + 1, hi⟩, β) : ℂ) • (majOp (i, α) * majOp (⟨i.val + 1, hi⟩, β))
          else 0 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hnot : ¬ i.val + 1 < N := by omega
      simp [hnot]
    rw [← hsupp]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hi1 : i.val + 1 < N := by omega
    rw [dite_eq_left hi1]
    have hbond : bondDensity q =
        (q.J 0 0 : ℂ) • PauliString.toOp ![Pauli.X, .X] +
        (q.J 0 1 : ℂ) • PauliString.toOp ![Pauli.X, .Y] +
        (q.J 1 0 : ℂ) • PauliString.toOp ![Pauli.Y, .X] +
        (q.J 1 1 : ℂ) • PauliString.toOp ![Pauli.Y, .Y] := by
      simp only [bondDensity, Fin.sum_univ_three, hrow, hcol, Complex.ofReal_zero, zero_smul,
        add_zero, axis, Matrix.cons_val_zero, Matrix.cons_val_one]
      abel
    rw [hbond]
    simp only [Op.embed_add, Op.embed_smul, Fin.sum_univ_two, smul_add]
    have hne_i : i ≠ ⟨i.val + 1, hi1⟩ := fun h => by
      have := congrArg Fin.val h; simp at this
    have hstep (α β : Fin 2) :
        A (i, α) (⟨i.val + 1, hi1⟩, β) = T α β := by
      simp [A, hamMat, hne_i, T]
    simp only [hstep, smul_comm Complex.I, majOp_adj_mul h₂ i hi1, smul_smul]
    simp only [T, stepBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte, Fin.isValue,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, Complex.ofReal_neg, mul_one, mul_neg, neg_neg]
    abel
  · rw [dite_eq_right h₂]
    refine smul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun i _ => ?_))
    have hnot : ¬ i.val + 1 < N := by have := i.isLt; omega
    simp [hnot]

/-! ### Interaction range `2` and hierarchy builders for open planar & Ising chains -/

theorem openPlanar_interactionRange {q : Parameters} {α β : Fin 2}
    (hne : q.J α.castSucc β.castSucc ≠ 0) :
    IsInteractionRange (openFree.family q) 2 := by
  have hbound : EventualRangeBound (openFree.family q) 2 :=
    ⟨0, fun N _ _ => hamiltonian_mem_rangeLE .openFree q N⟩
  refine ⟨hbound, fun s hs ⟨M, hev⟩ => ?_⟩
  let N : ℕ := max M 2
  have h₂ : 2 ≤ N := le_max_right M 2
  have hmem : hamiltonian .openFree q N ∈ Chain.rangeLE (Fin 2) .openFree N 1 :=
    Chain.rangeLE_mono (by omega : s ≤ 1) (hev N (by change 1 ≤ N; omega) (le_max_left M 2))
  let p0 : Pauli := axis α.castSucc
  let p1 : Pauli := axis β.castSucc
  have hp0 : p0 ≠ .I := by fin_cases α <;> decide
  have hp1 : p1 ≠ .I := by fin_cases β <;> decide
  let t : PauliWord N := placed (⟨0, by omega⟩ : Fin N) ![p0, p1]
  have hnotWithin : ¬ t.Within 1 := by
    apply not_within_of_active_card
    let s2 : Finset (Fin N) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hsub : s2 ⊆ Finset.univ.filter fun i : Fin N => t i ≠ .I := by
      intro i hi
      simp only [s2, Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, t]
      rcases hi with rfl | rfl
      · rw [placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by change 0 + 2 ≤ N; omega)]; simpa using hp0
      · rw [placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by change 0 + 2 ≤ N; omega)]; simpa using hp1
    have hcard : s2.card = 2 := by dsimp [s2]; rw [Finset.card_pair]; simp [Fin.ext_iff]
    have := Finset.card_le_card hsub; omega
  have hz := PauliWord.coeff_eq_zero_of_not_within hmem t hnotWithin
  unfold hamiltonian at hz
  rw [dite_eq_left h₂, PauliWord.coeff_add] at hz
  have hfield0 : t.coeff (∑ γ : Fin 3, (q.b γ : ℂ) • ∑ j : Fin N, Op.site (axis γ).matrix j) = 0 := by
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [PauliWord.coeff_smul, coeff_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
    have hsite : Op.site (axis γ).matrix j = PauliWord.matrix (fun k => if k = j then axis γ else .I) := by
      rw [PauliWord.matrix, PauliString.toOp, Op.site]; congr 1; funext k
      by_cases h : k = j <;> simp [h, Pauli.matrix]
    rw [hsite, PauliWord.coeff_matrix, ite_eq_right]
    intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    have h1 := congrFun heq ⟨1, by omega⟩
    dsimp only [t] at h0 h1
    rw [placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by change 0 + 2 ≤ N; omega)] at h0 h1
    simp only [Nat.zero_le, show 0 < 0 + 2 by decide, show 1 < 0 + 2 by decide, and_self,
      ↓reduceDIte, Nat.sub_zero] at h0 h1
    by_cases hj0 : (⟨0, by omega⟩ : Fin N) = j
    · have hj1 : (⟨1, by omega⟩ : Fin N) ≠ j := by subst hj0; simp [Fin.ext_iff]
      exact hp1 (by simpa [hj1] using h1)
    · exact hp0 (by simpa [hj0] using h0)
  have hbond_c : t.coeff (Chain.translationSum .openFree h₂ (bondDensity q)) =
      (q.J α.castSucc β.castSucc : ℂ) := by
    have hemb_placed (j : Fin N) (γ δ : Fin 3) :
        Op.embed (Chain.shift j h₂) (PauliString.toOp ![axis γ, axis δ]) =
          (placed j ![axis γ, axis δ]).matrix :=
      PauliWord.embed_matrix _ _ _ (fun a => by rw [Chain.shift_apply, placed_at j _ h₂ a])
        (fun k hk => placed_miss j _ k fun a ha => hk ⟨a, ha.symm⟩)
    rw [Chain.translationSum, coeff_sum, Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)]
    · simp only [bondDensity, Op.embed_sum, Op.embed_smul, coeff_sum, PauliWord.coeff_smul]
      rw [Finset.sum_eq_single α.castSucc]
      · rw [Finset.sum_eq_single β.castSucc]
        · rw [hemb_placed ⟨0, by omega⟩ α.castSucc β.castSucc, PauliWord.coeff_matrix,
            ite_eq_left rfl, mul_one]
        · intro δ _ hδ
          rw [hemb_placed ⟨0, by omega⟩ α.castSucc δ, PauliWord.coeff_matrix, ite_eq_right,
            mul_zero]
          intro heq
          have h1 := congrFun heq ⟨1, by omega⟩
          dsimp only [t] at h1
          rw [placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by change 0 + 2 ≤ N; omega),
            placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by change 0 + 2 ≤ N; omega)] at h1
          simp only [Nat.zero_le, show 1 < 0 + 2 by decide, and_self, ↓reduceDIte, Nat.sub_zero] at h1
          have hinj : axis β.castSucc = axis δ → β.castSucc = δ := by
            fin_cases β <;> fin_cases δ <;> decide
          exact hδ (hinj h1).symm
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro γ _ hγ
        refine Finset.sum_eq_zero fun δ _ => ?_
        rw [hemb_placed ⟨0, by omega⟩ γ δ, PauliWord.coeff_matrix, ite_eq_right, mul_zero]
        intro heq
        have h0 := congrFun heq ⟨0, by omega⟩
        dsimp only [t] at h0
        rw [placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by change 0 + 2 ≤ N; omega),
          placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by change 0 + 2 ≤ N; omega)] at h0
        simp only [Nat.zero_le, show 0 < 0 + 2 by decide, and_self, ↓reduceDIte, Nat.sub_zero] at h0
        have hinj : axis α.castSucc = axis γ → α.castSucc = γ := by
          fin_cases α <;> fin_cases γ <;> decide
        exact hγ (hinj h0).symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j hj hne_j
      simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjpos : j.val ≠ 0 := fun hv => hne_j (Fin.ext hv)
      simp only [bondDensity, Op.embed_sum, Op.embed_smul, coeff_sum, PauliWord.coeff_smul]
      refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun δ _ => ?_
      rw [hemb_placed j γ δ, PauliWord.coeff_matrix, ite_eq_right, mul_zero]
      intro heq
      have h0 := congrFun heq ⟨0, by omega⟩
      dsimp only [t] at h0
      rw [placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by change 0 + 2 ≤ N; omega),
        placed_on_interval j _ hj] at h0
      simp only [Nat.zero_le, show 0 < 0 + 2 by decide, and_self, ↓reduceDIte, Nat.sub_zero] at h0
      rw [dite_eq_right (by omega : ¬ (j.val ≤ 0 ∧ 0 < j.val + 2))] at h0
      exact hp0 h0
    · intro hnot
      exact absurd (by simp [Boundary.starts]; omega) hnot
  rw [hbond_c, hfield0, add_zero] at hz
  exact Complex.ofReal_ne_zero.mpr hne hz

theorem openPlanar_satisfies {q : Parameters} {hz : ℝ}
    (hrow : ∀ k, q.J 2 k = 0) (hcol : ∀ k, q.J k 2 = 0) (hb : q.b = ![0, 0, hz])
    (hstep : (stepBlock (q.J 0 0) (q.J 0 1) (q.J 1 0) (q.J 1 1)).det ≠ 0 ∨
      (stepBlock (q.J 0 0) (q.J 0 1) (q.J 1 0) (q.J 1 1)).trace ≠ 0) :
    Satisfies (openFree.family q) := by
  have hex : ∃ α β : Fin 2, q.J α.castSucc β.castSucc ≠ 0 := by
    obtain ⟨α, β, hne⟩ := mat2_pow_ne_zero hstep 0
    rw [pow_one] at hne
    match α, β with
    | 0, 0 => exact ⟨1, 0, by simpa [stepBlock] using hne⟩
    | 0, 1 => exact ⟨1, 1, by simpa [stepBlock] using hne⟩
    | 1, 0 => exact ⟨0, 0, by simpa [stepBlock] using hne⟩
    | 1, 1 => exact ⟨0, 1, by simpa [stepBlock] using hne⟩
  obtain ⟨α₀, β₀, hJne⟩ := hex
  refine ⟨2, openPlanar_interactionRange hJne, fun a => 2 * a + 2, fun a => 2 * (2 * a + 2),
    by decide, fun a _ => ⟨by dsimp only; omega, le_rfl⟩, fun N _ => ?_⟩
  let A := hamMat N (q.J 0 0) (q.J 0 1) (q.J 1 0) (q.J 1 1) hz
  have hskew := hamMat_skew N (q.J 0 0) (q.J 0 1) (q.J 1 0) (q.J 1 1) hz
  refine ⟨fun a => quad (A ^ (2 * a.val + 1)), fun a => ?_, fun a c => ?_⟩
  · have hN : 2 * (2 * a.val + 2) ≤ N := a.2.2
    have hpow_skew := pow_odd_skew hskew a.val
    obtain ⟨hbw, htop⟩ :=
      hamMat_pow_bw_top N (q.J 0 0) (q.J 0 1) (q.J 1 0) (q.J 1 1) hz (2 * a.val + 1)
    obtain ⟨α, β, hTne⟩ := mat2_pow_ne_zero hstep (2 * a.val)
    refine ⟨quad_isHermitian hpow_skew, ⟨quad_mem_rangeLE hbw, ?_⟩, ?_⟩
    · change Commute (hamiltonian .openFree q N) (quad (A ^ (2 * a.val + 1)))
      rw [← quad_hamMat_eq_hamiltonian hrow hcol hb N]
      exact quad_commute hskew hpow_skew (Commute.pow_right rfl _)
    · rw [show 2 * a.val + 2 - 1 = 2 * a.val + 1 by omega]
      have hne_entry : (A ^ (2 * a.val + 1)) (⟨0, by omega⟩, α) (⟨2 * a.val + 1, by omega⟩, β) ≠ 0 := by
        have ht := htop ⟨0, by omega⟩ (by change 0 + (2 * a.val + 1) < N; omega) α β
        have hid : (⟨2 * a.val + 1, by omega⟩ : Fin N) =
            ⟨(⟨0, by omega⟩ : Fin N).val + (2 * a.val + 1), by change 0 + (2 * a.val + 1) < N; omega⟩ := by
          apply Fin.ext; simp
        rw [hid, ht]
        exact hTne
      exact quad_not_mem_rangeLE (by omega) (by omega) hpow_skew α β hne_entry
  · exact quad_commute (pow_odd_skew hskew a.val) (pow_odd_skew hskew c.val)
      (Commute.pow_pow rfl _ _)

theorem openIsing_satisfies {q : Parameters} {c hz : ℝ}
    (hJ : q.J = Matrix.diagonal ![c, 0, 0]) (hb : q.b = ![0, 0, hz])
    (hc : c ≠ 0) (hhz : hz ≠ 0) :
    Satisfies (openFree.family q) := by
  have hrow (k : Fin 3) : q.J 2 k = 0 := by rw [hJ]; fin_cases k <;> simp
  have hcol (k : Fin 3) : q.J k 2 = 0 := by rw [hJ]; fin_cases k <;> simp
  have h00 : q.J 0 0 = c := by rw [hJ]; simp
  have h01 : q.J 0 1 = 0 := by rw [hJ]; simp
  have h10 : q.J 1 0 = 0 := by rw [hJ]; simp
  have h11 : q.J 1 1 = 0 := by rw [hJ]; simp
  have hJne : q.J (0 : Fin 2).castSucc (0 : Fin 2).castSucc ≠ 0 := by simpa [h00] using hc
  refine ⟨2, openPlanar_interactionRange hJne, fun a => a + 2, fun a => 2 * (a + 2),
    by decide, fun a _ => ⟨by dsimp only; omega, le_rfl⟩, fun N _ => ?_⟩
  let A := hamMat N c 0 0 0 hz
  have hskew := hamMat_skew N c 0 0 0 hz
  refine ⟨fun a => quad (A ^ (2 * a.val + 1)), fun a => ?_, fun a c' => ?_⟩
  · have hN : 2 * (a.val + 2) ≤ N := a.2.2
    have hpow_skew := pow_odd_skew hskew a.val
    obtain ⟨hbw, htop⟩ := ising_hamMat_odd_pow N c hz a.val
    refine ⟨quad_isHermitian hpow_skew, ⟨quad_mem_rangeLE hbw, ?_⟩, ?_⟩
    · change Commute (hamiltonian .openFree q N) (quad (A ^ (2 * a.val + 1)))
      have hH := quad_hamMat_eq_hamiltonian hrow hcol hb N
      rw [h00, h01, h10, h11] at hH
      rw [← hH]
      exact quad_commute hskew hpow_skew (Commute.pow_right rfl _)
    · rw [show a.val + 2 - 1 = a.val + 1 by omega]
      have hne_entry : (A ^ (2 * a.val + 1)) (⟨0, by omega⟩, 1) (⟨a.val + 1, by omega⟩, 0) ≠ 0 := by
        rw [htop (by omega)]
        exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hhz))
      exact quad_not_mem_rangeLE (by omega) (by omega) hpow_skew 1 0 hne_entry
  · exact quad_commute (pow_odd_skew hskew a.val) (pow_odd_skew hskew c'.val)
      (Commute.pow_pow rfl _ _)

/-! ### Oriented-frame transport for `.openFree` hierarchies -/

private theorem inverse_adjoint {O : Matrix (Fin 3) (Fin 3) ℝ}
    {S T : Matrix (Fin 2) (Fin 2) ℂ} (inv : T * S = 1)
    (back : ∀ a, T * (axis a).matrix * S = spin (O.col a)) {N : ℕ} (Q : Op (Fin 2) (Fin N)) :
    (conj T S Q).conjTranspose = conj T S Q.conjTranspose := by
  have axes (w : Pauli) : (T * w.matrix * S).IsHermitian := by
    cases w with
    | I => simp [Pauli.matrix, inv]
    | X => exact (back 0).symm ▸ IsingTransverse.spin_isHermitian (O.col 0)
    | Y => exact (back 1).symm ▸ IsingTransverse.spin_isHermitian (O.col 1)
    | Z => exact (back 2).symm ▸ IsingTransverse.spin_isHermitian (O.col 2)
  have hQ : Q ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix N)) := by
    rw [PauliWord.span_all]; exact Submodule.mem_top
  induction hQ using Submodule.span_induction with
  | mem A h =>
    obtain ⟨w, rfl⟩ := h
    rw [show w.matrix.conjTranspose = w.matrix from PauliString.toOp_isHermitian w]
    change (conj T S (Op.tensor fun i => (w i).matrix)).conjTranspose =
      conj T S (Op.tensor fun i => (w i).matrix)
    rw [conj_tensor, Op.tensor_conjTranspose]
    exact congrArg Op.tensor (funext fun i => (axes (w i)).eq)
  | zero => simp
  | add _ _ _ _ ha hb => simp only [conj_add, Matrix.conjTranspose_add, ha, hb]
  | smul a _ _ ha => simp only [conj_smul, Matrix.conjTranspose_smul, ha]

theorem satisfies_openFree_in_oriented_frame (p : Parameters) (O : Matrix (Fin 3) (Fin 3) ℝ)
    (orth : O.transpose * O = 1) (orient : O.col 1 = crossProduct (O.col 2) (O.col 0))
    (inFrame : Satisfies (openFree.family (coordinates p O))) : Satisfies (openFree.family p) := by
  obtain ⟨S, T, inv, axes, bonds⟩ := axes_and_bond_in_frame O orth orient
  have reverse := mul_eq_one_comm.mp inv
  have back (a : Fin 3) : T * (axis a).matrix * S = spin (O.col a) := by
    rw [← axes]
    simp only [Matrix.mul_assoc, reverse, mul_one, ← Matrix.mul_assoc T S, one_mul]
  have spinBack (q : Fin 3 → ℝ) : T * spin q * S = spin (O.mulVec q) := by
    calc
      _ = ∑ a, (q a : ℂ) • spin (O.col a) := by
        conv_lhs => rw [spin]
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, back]
      _ = _ := by
        ext i j
        simp [spin, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.col, Complex.ofReal_add,
          Complex.ofReal_mul, Matrix.smul_apply]
        ring
  have field : T * spin (coordinates p O).b * S = spin p.b := by
    rw [spinBack]
    simp only [coordinates, Matrix.mulVec_mulVec, mul_eq_one_comm.mp orth, Matrix.one_mulVec]
  have bond : conj T S (bondDensity (coordinates p O)) = bondDensity p := by
    rw [← bonds, conj_conj inv]
  have ham (N : ℕ) : conj T S (hamiltonian .openFree (coordinates p O) N) =
      hamiltonian .openFree p N := by
    unfold hamiltonian
    simp only [field_eq, conj_add, conj_sum, conj_site reverse, field]
    split <;> simp only [Chain.translationSum, conj_sum, conj_embed reverse, bond, conj_zero]
  have mem {N s : ℕ} (A : Op (Fin 2) (Fin N)) :
      conj T S A ∈ Chain.rangeLE (Fin 2) .openFree N s ↔
        A ∈ Chain.rangeLE (Fin 2) .openFree N s := by
    refine ⟨fun h => ?_, conj_mem_rangeLE reverse⟩
    simpa only [conj_conj reverse] using conj_mem_rangeLE inv h
  have ranges (s : ℕ) : EventualRangeBound (openFree.family p) s ↔
      EventualRangeBound (openFree.family (coordinates p O)) s := by
    have eq (N : ℕ) : hamiltonian .openFree p N ∈ Chain.rangeLE (Fin 2) .openFree N s ↔
        hamiltonian .openFree (coordinates p O) N ∈ Chain.rangeLE (Fin 2) .openFree N s := by
      rw [← ham]; exact mem _
    constructor <;> rintro ⟨B, h⟩
    · exact ⟨B, fun N hN hB => (eq N).mp (h N hN hB)⟩
    · exact ⟨B, fun N hN hB => (eq N).mpr (h N hN hB)⟩
  obtain ⟨r, hr, size, threshold, first, grow, charges⟩ := inFrame
  refine ⟨r, ⟨(ranges r).mpr hr.1, fun s hs h => hr.2 s hs ((ranges s).mp h)⟩,
    size, threshold, first, grow, fun N hN => ?_⟩
  obtain ⟨Q, hQ, comm⟩ := charges N hN
  refine ⟨fun a => conj T S (Q a), fun a => ?_, fun a c => commute_conj reverse (comm a c)⟩
  obtain ⟨herm, charge, outside⟩ := hQ a
  refine ⟨?_, ?_, fun h => outside ((mem _).mp h)⟩
  · exact (inverse_adjoint reverse back (Q a)).trans (congrArg (conj T S) herm.eq)
  · change Chain.IsLocalCharge .openFree _ (hamiltonian .openFree p N) _
    rw [← ham]
    exact isLocalCharge_conj reverse charge

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenMajorana
