module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition
import Lean4QIntegrability.Knowledge.Pauli.Locality
import Lean4QIntegrability.Knowledge.Pauli.PauliAlgebra
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Conjugation
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Reduction
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.OrientedFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily.Common
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Density
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exclusion of `ParametrizedReshetikhinCondition` on the periodic mixed-field Ising subdomain
`isingMixed` of `SpinHalfNearestNeighbor`.

Unlike the static Reshetikhin identity, the linearized parametrized Reshetikhin equation at `t = 0`
is solvable for `isingMixed`, because adjacent rank-one exchange bonds commute. However, any smooth
curve `h(t)` solving the parametrized identity on `(-ε, ε)` encounters a rigid first-order
derivative obstruction at `t = 0`:

1. Rotating to an oriented orthonormal frame puts `J = diag(c, 0, 0)` and `b = (a, 0, d)` with
   `c a d ≠ 0`. Conjugation by the frame similarity `S * T = 1` transports any smooth solution
   curve `h(t)` to a smooth curve `g(t)` whose value `g(0)` generates the canonical periodic
   Hamiltonian, fixing its two-site and total one-site Pauli coefficients up to a complex gauge
   split `(m_x, m_y, m_z)` and scalar shift `α`.
2. Define two explicit three-site polynomial test operators `T_f` and `S_f` that both annihilate
   every telescoping difference `rightBond K - leftBond K` under the Hilbert–Schmidt trace.
   Evaluating `Φ_{T_f}(t) = tr(T_f · LHS(t)) ≡ 0` on `(-ε, ε)` gives `Φ'_{T_f}(0) = 0` without
   requiring `K(t)` to be differentiable, while `Φ_{S_f}(0) = 0`.
3. By exact three-site Pauli algebra, for every `4 × 4` complex matrix `E`,
   `tr(T_f · L(E)) = 0` and `tr(T_f · D(E)) = tr(S_f · L(E))`, while
   `tr(S_f · dc(g(0))) = 192 c^2 a d^3`. Subtracting yields
   `0 = Φ'_{T_f}(0) - Φ_{S_f}(0) = -192 c^2 a d^3 ≠ 0`, contradiction. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity leftBond rightBond)
open Lean4QIntegrability.ParametrizedReshetikhinCondition (LocalIdentity)
open NoHigherLocalCharges.IsingMixed
  (conj conj_add conj_smul conj_sum conj_mul conj_embed isingMixed_decompose)
open NoHigherLocalCharges.SpinFrame (coordinates hamiltonian_in_frame unit_direction)
open ReshetikhinFamily (fieldBondDensity fieldBondDensity_isBondDensity)
open Results.XXZ.NoHigherLocalCharges.ZeroField (word word_mul)
open scoped ContDiff Matrix.Norms.Elementwise

/-! ### Three-site Pauli trace and difference-annihilating helpers -/

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

private theorem op_add_lie {n : Type*} [Fintype n] (A B C : Matrix n n ℂ) :
    ⁅A + B, C⁆ = ⁅A, C⁆ + ⁅B, C⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]; abel

private theorem op_lie_add {n : Type*} [Fintype n] (A B C : Matrix n n ℂ) :
    ⁅A, B + C⁆ = ⁅A, B⁆ + ⁅A, C⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]; abel

private theorem op_smul_lie {n : Type*} [Fintype n] (r : ℂ) (A B : Matrix n n ℂ) :
    ⁅r • A, B⁆ = r • ⁅A, B⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

private theorem op_lie_smul {n : Type*} [Fintype n] (r : ℂ) (A B : Matrix n n ℂ) :
    ⁅A, r • B⁆ = r • ⁅A, B⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

private theorem op_zero_lie {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    ⁅(0 : Matrix n n ℂ), A⁆ = 0 := by
  simp only [Ring.lie_def, zero_mul, mul_zero, sub_self]

private theorem op_lie_zero {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    ⁅A, (0 : Matrix n n ℂ)⁆ = 0 := by
  simp only [Ring.lie_def, zero_mul, mul_zero, sub_self]

private theorem op_lie_self {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    ⁅A, A⁆ = 0 := by
  simp only [Ring.lie_def, sub_self]

private theorem op_lie_skew {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    ⁅A, B⁆ = -⁅B, A⁆ := by
  simp only [Ring.lie_def, neg_sub]

private theorem pauli_trace (p : Pauli) : p.matrix.trace = if p = .I then 2 else 0 := by
  cases p <;> simp [Pauli.matrix, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

private theorem trace_word (a b c : Pauli) :
    (word a b c).trace = if a = .I ∧ b = .I ∧ c = .I then 8 else 0 := by
  have htr : (word a b c).trace = ∏ i : Fin 3, (![a, b, c] i).matrix.trace := by
    simp only [word, PauliWord.matrix, PauliString.toOp, Matrix.trace, Matrix.diag, Op.tensor_apply]
    exact (Fintype.prod_sum fun (i : Fin 3) (x : Fin 2) => (![a, b, c] i).matrix x x).symm
  rw [htr, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, pauli_trace]
  cases a <;> cases b <;> cases c <;> norm_num

private theorem pauli_combine_eq_I_iff (p q : Pauli) :
    p.combine q = .I ↔ p = q := by
  cases p <;> cases q <;> decide

private theorem pauli_phase_self (p : Pauli) : p.phase p = 1 := by
  cases p <;> rfl

private theorem trace_word_mul (a b c d e f : Pauli) :
    (word a b c * word d e f).trace = if a = d ∧ b = e ∧ c = f then 8 else 0 := by
  rw [word_mul, Matrix.trace_smul, trace_word]
  simp only [pauli_combine_eq_I_iff]
  split_ifs with h
  · rcases h with ⟨rfl, rfl, rfl⟩
    simp [pauli_phase_self]
  · simp

private theorem trace_mul_lie {n : Type*} [Fintype n] (T A B : Matrix n n ℂ) :
    (T * ⁅A, B⁆).trace = (⁅T, A⁆ * B).trace := by
  simp only [Ring.lie_def, mul_sub, sub_mul, Matrix.trace_sub]
  congr 1
  · rw [Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc T B A, Matrix.trace_mul_comm (T * B) A, ← Matrix.mul_assoc]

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

private theorem trace_diff_eq_zero_of_basis {T : Op (Fin 2) (Fin 3)}
    (hbasis : ∀ a b : Pauli, (T * (word .I a b - word a b .I)).trace = 0)
    (K : Op (Fin 2) (Fin 2)) :
    (T * (rightBond K - leftBond K)).trace = 0 := by
  have hmem : K ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix 2)) := by
    rw [PauliWord.span_all]; trivial
  induction hmem using Submodule.span_induction with
  | zero => simp [leftBond, rightBond]
  | add X Y _ _ hX hY =>
    rw [rightBond_add, leftBond_add, add_sub_add_comm, mul_add, Matrix.trace_add, hX, hY, add_zero]
  | smul r X _ hX =>
    rw [rightBond_smul, leftBond_smul, ← smul_sub, Matrix.mul_smul, Matrix.trace_smul, hX,
      smul_zero]
  | mem X hX =>
    obtain ⟨u, rfl⟩ := hX
    have hu : u = ![u 0, u 1] := by funext i; fin_cases i <;> rfl
    rw [hu, rightBond_w2, leftBond_w2]
    exact hbasis (u 0) (u 1)

private noncomputable def pairSum (p q : Pauli) : Op (Fin 2) (Fin 3) :=
  word p q .I + word .I p q

private noncomputable def singleSum (p : Pauli) : Op (Fin 2) (Fin 3) :=
  word p .I .I + word .I p .I + word .I .I p

private theorem trace_word_diff_strict {p q r : Pauli} (hp : p ≠ .I) (hr : r ≠ .I)
    (a b : Pauli) :
    (word p q r * (word .I a b - word a b .I)).trace = 0 := by
  rw [mul_sub, word_mul, word_mul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    trace_word, trace_word]
  have h1 : p.combine .I ≠ .I := by cases p <;> simp_all [Pauli.combine]
  have h2 : r.combine .I ≠ .I := by cases r <;> simp_all [Pauli.combine]
  simp [h1, h2]

private theorem trace_pairSum_diff {p q : Pauli} (hp : p ≠ .I) (hq : q ≠ .I) (a b : Pauli) :
    (pairSum p q * (word .I a b - word a b .I)).trace = 0 := by
  rw [pairSum, add_mul, mul_sub, mul_sub, word_mul, word_mul, word_mul, word_mul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    trace_word, trace_word, trace_word, trace_word]
  cases p <;> cases q <;> cases a <;> cases b <;> simp_all [Pauli.combine, Pauli.phase]

private theorem trace_singleSum_diff (p a b : Pauli) :
    (singleSum p * (word .I a b - word a b .I)).trace = 0 := by
  rw [singleSum, add_mul, add_mul, mul_sub, mul_sub, mul_sub,
    word_mul, word_mul, word_mul, word_mul, word_mul, word_mul,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    trace_word, trace_word, trace_word, trace_word, trace_word, trace_word]
  cases p <;> cases a <;> cases b <;> simp [Pauli.combine, Pauli.phase]

/-! ### Explicit test operators `T_f` and `S_f` and the five algebraic identities -/

private noncomputable def canonH0 (c a d mx my mz α : ℂ) : Op (Fin 2) (Fin 2) :=
  c • PauliWord.matrix ![.X, .X] +
  (a / 2 + mx) • PauliWord.matrix ![.X, .I] +
  (a / 2 - mx) • PauliWord.matrix ![.I, .X] +
  my • PauliWord.matrix ![.Y, .I] +
  (-my) • PauliWord.matrix ![.I, .Y] +
  (d / 2 + mz) • PauliWord.matrix ![.Z, .I] +
  (d / 2 - mz) • PauliWord.matrix ![.I, .Z] +
  α • PauliWord.matrix ![.I, .I]

private noncomputable def opTf (c a d : ℂ) : Op (Fin 2) (Fin 3) :=
  (d ^ 2) • word .X .Y .X +
  (-(a * d)) • (word .X .Z .Y + word .Y .Z .X + word .X .Y .Z + word .Z .Y .X) +
  (c * d) • (pairSum .Y .Z + pairSum .Z .Y)

private noncomputable def opSf (c a d mx my mz : ℂ) : Op (Fin 2) (Fin 3) :=
  (4 * d ^ 3) • (word .X .Y .Y + word .X .Z .Z) +
  (4 * d ^ 2 * my) • word .X .Y .Z +
  (4 * a * d * my) • word .X .Y .X +
  (2 * d * (d * mx - a * mz)) • word .X .Z .X +
  (6 * c * d ^ 2) • (pairSum .X .Z - pairSum .Z .X) +
  (-2 * c * d * my) • (pairSum .X .Y + pairSum .Y .X) +
  (-4 * c ^ 2 * mz) • singleSum .X

private theorem trace_opTf_diff (c a d : ℂ) (K : Op (Fin 2) (Fin 2)) :
    (opTf c a d * (rightBond K - leftBond K)).trace = 0 := by
  refine trace_diff_eq_zero_of_basis (fun p q => ?_) K
  unfold opTf
  simp only [add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul,
    trace_word_diff_strict (by decide : Pauli.X ≠ .I) (by decide : Pauli.X ≠ .I),
    trace_word_diff_strict (by decide : Pauli.X ≠ .I) (by decide : Pauli.Y ≠ .I),
    trace_word_diff_strict (by decide : Pauli.Y ≠ .I) (by decide : Pauli.X ≠ .I),
    trace_word_diff_strict (by decide : Pauli.X ≠ .I) (by decide : Pauli.Z ≠ .I),
    trace_word_diff_strict (by decide : Pauli.Z ≠ .I) (by decide : Pauli.X ≠ .I),
    trace_pairSum_diff (by decide : Pauli.Y ≠ .I) (by decide : Pauli.Z ≠ .I),
    trace_pairSum_diff (by decide : Pauli.Z ≠ .I) (by decide : Pauli.Y ≠ .I),
    smul_zero, add_zero]

private theorem trace_opSf_diff (c a d mx my mz : ℂ) (K : Op (Fin 2) (Fin 2)) :
    (opSf c a d mx my mz * (rightBond K - leftBond K)).trace = 0 := by
  refine trace_diff_eq_zero_of_basis (fun p q => ?_) K
  unfold opSf
  simp only [add_mul, sub_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    trace_word_diff_strict (by decide : Pauli.X ≠ .I) (by decide : Pauli.Y ≠ .I),
    trace_word_diff_strict (by decide : Pauli.X ≠ .I) (by decide : Pauli.Z ≠ .I),
    trace_word_diff_strict (by decide : Pauli.X ≠ .I) (by decide : Pauli.X ≠ .I),
    trace_pairSum_diff (by decide : Pauli.X ≠ .I) (by decide : Pauli.Z ≠ .I),
    trace_pairSum_diff (by decide : Pauli.Z ≠ .I) (by decide : Pauli.X ≠ .I),
    trace_pairSum_diff (by decide : Pauli.X ≠ .I) (by decide : Pauli.Y ≠ .I),
    trace_pairSum_diff (by decide : Pauli.Y ≠ .I) (by decide : Pauli.X ≠ .I),
    trace_singleSum_diff, smul_zero, add_zero, sub_zero]

private noncomputable def linOp (h₀ E : Op (Fin 2) (Fin 2)) : Op (Fin 2) (Fin 3) :=
  Complex.I • (⁅leftBond h₀, leftBond E⁆ + ⁅leftBond h₀, rightBond E⁆ +
    ⁅rightBond h₀, leftBond E⁆)

private noncomputable def derivDcOp (h₀ E : Op (Fin 2) (Fin 2)) : Op (Fin 2) (Fin 3) :=
  ⁅leftBond E + rightBond E, ⁅leftBond h₀, rightBond h₀⁆⁆ +
  ⁅leftBond h₀ + rightBond h₀, ⁅leftBond E, rightBond h₀⁆ + ⁅leftBond h₀, rightBond E⁆⁆

private noncomputable def dcOp (h₀ : Op (Fin 2) (Fin 2)) : Op (Fin 2) (Fin 3) :=
  ⁅leftBond h₀ + rightBond h₀, ⁅leftBond h₀, rightBond h₀⁆⁆

private theorem leftBond_canonH0 (c a d mx my mz α : ℂ) :
    leftBond (canonH0 c a d mx my mz α) =
      c • word .X .X .I + (a / 2 + mx) • word .X .I .I + (a / 2 - mx) • word .I .X .I +
      my • word .Y .I .I + (-my) • word .I .Y .I + (d / 2 + mz) • word .Z .I .I +
      (d / 2 - mz) • word .I .Z .I + α • word .I .I .I := by
  simp only [canonH0, leftBond_add, leftBond_smul, leftBond_w2]

private theorem rightBond_canonH0 (c a d mx my mz α : ℂ) :
    rightBond (canonH0 c a d mx my mz α) =
      c • word .I .X .X + (a / 2 + mx) • word .I .X .I + (a / 2 - mx) • word .I .I .X +
      my • word .I .Y .I + (-my) • word .I .I .Y + (d / 2 + mz) • word .I .Z .I +
      (d / 2 - mz) • word .I .I .Z + α • word .I .I .I := by
  simp only [canonH0, rightBond_add, rightBond_smul, rightBond_w2]

private theorem lie_canonH0_eq (c a d mx my mz α : ℂ) :
    ⁅leftBond (canonH0 c a d mx my mz α), rightBond (canonH0 c a d mx my mz α)⁆ =
      (2 * Complex.I) • (
        (c * my) • (word .X .Z .I + word .I .Z .X) +
        (-(c * (d / 2 + mz))) • word .X .Y .I +
        (c * (d / 2 - mz)) • word .I .Y .X +
        (a * my) • word .I .Z .I +
        (d * mx - a * mz) • word .I .Y .I +
        (-(d * my)) • word .I .X .I) := by
  rw [leftBond_canonH0, rightBond_canonH0]
  simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, word_mul,
    Pauli.phase, Pauli.combine]
  match_scalars <;> ring

private noncomputable def opM1 (c a d mx my mz : ℂ) : Op (Fin 2) (Fin 3) :=
  (2*Complex.I*c*d*my) • word .I .X .Y +
  (Complex.I*c*d ^ 2 - 2*Complex.I*c*d*mz) • word .I .X .Z +
  (-Complex.I*a*c*d - 2*Complex.I*c*d*mx) • word .I .Y .Y +
  (-2*Complex.I*c*d ^ 2) • word .I .Z .X +
  (Complex.I*a*c*d + 2*Complex.I*c*d*mx) • word .I .Z .Z +
  (Complex.I*d ^ 3 - 2*Complex.I*d ^ 2*mz) • word .X .X .X +
  (-2*Complex.I*a*d*my) • word .X .X .Y +
  (-Complex.I*a*d ^ 2 + 2*Complex.I*a*d*mz) • word .X .X .Z +
  (-2*Complex.I*c*d*my) • word .X .Y .I +
  (2*Complex.I*a*d*my) • word .X .Y .X +
  (-Complex.I*a ^ 2*d + 2*Complex.I*a*d*mx + 2*Complex.I*c ^ 2*d) • word .X .Y .Y +
  (Complex.I*c*d ^ 2 + 2*Complex.I*c*d*mz) • word .X .Z .I +
  (-2*Complex.I*a*d ^ 2 - 2*Complex.I*a*d*mz + 2*Complex.I*d ^ 2*mx) • word .X .Z .X +
  (Complex.I*a ^ 2*d - 2*Complex.I*a*d*mx - 2*Complex.I*c ^ 2*d) • word .X .Z .Z +
  (2*Complex.I*c*d*my) • word .Y .X .I +
  (-2*Complex.I*a*d*my) • word .Y .X .X +
  (2*Complex.I*a*c*d) • word .Y .Y .I +
  (-2*Complex.I*a ^ 2*d - Complex.I*d ^ 3 - 2*Complex.I*d ^ 2*mz) • word .Y .Y .X +
  (Complex.I*a*d ^ 2 + 2*Complex.I*a*d*mz) • word .Y .Y .Z +
  (Complex.I*a*d ^ 2 + 2*Complex.I*a*d*mz) • word .Y .Z .Y +
  (Complex.I*c*d ^ 2 - 2*Complex.I*c*d*mz) • word .Z .X .I +
  (-Complex.I*a*d ^ 2 + 2*Complex.I*a*d*mz) • word .Z .X .X +
  (2*Complex.I*d ^ 2*my) • word .Z .Y .X +
  (-2*Complex.I*a*d*my) • word .Z .Y .Z +
  (-2*Complex.I*a*c*d) • word .Z .Z .I +
  (2*Complex.I*a ^ 2*d) • word .Z .Z .X +
  (-2*Complex.I*a*d*my) • word .Z .Z .Y

private noncomputable def opMH (c a d mx my mz : ℂ) : Op (Fin 2) (Fin 3) :=
  (2*Complex.I*c*d ^ 2) • word .I .X .Z +
  (2*Complex.I*c*d*my) • word .I .Y .X +
  (Complex.I*a*c*d - 2*Complex.I*c*d*mx) • word .I .Y .Y +
  (-Complex.I*c*d ^ 2 - 2*Complex.I*c*d*mz) • word .I .Z .X +
  (-Complex.I*a*c*d + 2*Complex.I*c*d*mx) • word .I .Z .Z +
  (2*Complex.I*d ^ 3) • word .X .X .X +
  (-2*Complex.I*a*d ^ 2) • word .X .X .Z +
  (-2*Complex.I*c*d*my) • word .X .Y .I +
  (-3*Complex.I*a ^ 2*d + 2*Complex.I*a*d*mx + 2*Complex.I*c ^ 2*d - Complex.I*d ^ 3 + 2*Complex.I*d ^ 2*mz) • word .X .Y .Y +
  (-2*Complex.I*d ^ 2*my) • word .X .Y .Z +
  (-Complex.I*c*d ^ 2 + 2*Complex.I*c*d*mz) • word .X .Z .I +
  (-4*Complex.I*a*d ^ 2) • word .X .Z .X +
  (3*Complex.I*a ^ 2*d - 2*Complex.I*a*d*mx - 2*Complex.I*c ^ 2*d) • word .X .Z .Z +
  (Complex.I*a*c*d + 2*Complex.I*c*d*mx) • word .Y .Y .I +
  (-3*Complex.I*a ^ 2*d - 2*Complex.I*a*d*mx + 2*Complex.I*c ^ 2*d - Complex.I*d ^ 3 - 2*Complex.I*d ^ 2*mz) • word .Y .Y .X +
  (Complex.I*a*d ^ 2 + 2*Complex.I*a*d*mz) • word .Y .Y .Z +
  (2*Complex.I*a*d ^ 2) • word .Y .Z .Y +
  (2*Complex.I*a*d*my) • word .Y .Z .Z +
  (2*Complex.I*c*d ^ 2) • word .Z .X .I +
  (-2*Complex.I*a*d ^ 2) • word .Z .X .X +
  (2*Complex.I*d ^ 2*my) • word .Z .Y .X +
  (Complex.I*a*d ^ 2 - 2*Complex.I*a*d*mz) • word .Z .Y .Y +
  (-Complex.I*a*c*d - 2*Complex.I*c*d*mx) • word .Z .Z .I +
  (3*Complex.I*a ^ 2*d + 2*Complex.I*a*d*mx - 2*Complex.I*c ^ 2*d) • word .Z .Z .X +
  (-2*Complex.I*a*d*my) • word .Z .Z .Y

private noncomputable def opMC (c a d mx my mz : ℂ) : Op (Fin 2) (Fin 3) :=
  (-2*c ^ 2*d ^ 2 + 4*c ^ 2*d*mz) • word .I .I .Y +
  (4*c ^ 2*d*my) • word .I .I .Z +
  (-4*c*d ^ 2*my) • word .I .X .X +
  (2*a*c*d ^ 2 + 4*c*d ^ 2*mx) • word .I .X .Y +
  (4*c*d ^ 2*my) • word .I .Y .Y +
  (-4*c*d ^ 2*my) • word .I .Z .Z +
  (2*a*c*d ^ 2 - 4*a*c*d*mz) • word .X .I .Y +
  (-4*a*c*d*my) • word .X .I .Z +
  (-4*c*d ^ 2*my) • word .X .X .I +
  (-4*a*d ^ 2*my) • word .X .X .X +
  (4*a ^ 2*d*mz - 4*a*d ^ 2*mx - 2*c ^ 2*d ^ 2 - 4*c ^ 2*d*mz) • word .X .X .Y +
  (4*a ^ 2*d*my - 4*c ^ 2*d*my) • word .X .X .Z +
  (-4*a*d ^ 2*my) • word .X .Y .Y +
  (-4*d ^ 3*my) • word .X .Z .X +
  (4*a*d ^ 2*my) • word .X .Z .Z +
  (2*c ^ 2*d ^ 2 + 4*c ^ 2*d*mz) • word .Y .I .I +
  (-2*a*c*d ^ 2 - 4*a*c*d*mz) • word .Y .I .X +
  (-2*a*c*d ^ 2 + 4*c*d ^ 2*mx) • word .Y .X .I +
  (4*a ^ 2*d*mz - 4*a*d ^ 2*mx + 2*c ^ 2*d ^ 2 - 4*c ^ 2*d*mz) • word .Y .X .X +
  (4*c*d ^ 2*my) • word .Y .Y .I +
  (-4*a*d ^ 2*my) • word .Y .Y .X +
  (4*c ^ 2*d*my) • word .Z .I .I +
  (-4*a*c*d*my) • word .Z .I .X +
  (4*a ^ 2*d*my - 4*c ^ 2*d*my) • word .Z .X .X +
  (-4*c*d ^ 2*my) • word .Z .Z .I +
  (4*a*d ^ 2*my) • word .Z .Z .X

private noncomputable def opN1a (c a d mx my mz : ℂ) : Op (Fin 2) (Fin 3) :=
  (8*c*d*my*mz) • word .I .X .X +
  (-a*c*d ^ 2 + 2*a*c*d*mz + 2*c*d ^ 2*mx - 4*c*d*mx*mz) • word .I .X .Y +
  (2*a*c*d*my - 4*c*d*mx*my) • word .I .X .Z +
  (2*c ^ 2*d ^ 2 - 4*c ^ 2*d*mz) • word .I .Y .I +
  (9*a*c*d ^ 2 + 2*a*c*d*mz - 2*c*d ^ 2*mx - 4*c*d*mx*mz) • word .I .Y .X +
  (-5*a ^ 2*c*d + 4*c ^ 3*d + 2*c*d ^ 3 - 4*c*d ^ 2*mz + 4*c*d*mx ^ 2) • word .I .Y .Z +
  (-4*c ^ 2*d*my) • word .I .Z .I +
  (2*a*c*d*my - 4*c*d*mx*my) • word .I .Z .X +
  (-5*a ^ 2*c*d + 4*c ^ 3*d - 2*c*d ^ 3 + 4*c*d ^ 2*mz + 4*c*d*mx ^ 2) • word .I .Z .Y +
  (8*c*d ^ 2*my - 8*c*d*my*mz) • word .X .X .I +
  (4*a*d ^ 2*my) • word .X .X .X +
  (3*a ^ 2*d ^ 2 - 6*a ^ 2*d*mz - 2*a*d ^ 2*mx + 4*a*d*mx*mz - 2*c ^ 2*d ^ 2 + 4*c ^ 2*d*mz + d ^ 4 - 4*d ^ 3*mz + 4*d ^ 2*mz ^ 2) • word .X .X .Y +
  (-6*a ^ 2*d*my + 4*a*d*mx*my + 4*c ^ 2*d*my + 2*d ^ 3*my - 4*d ^ 2*my*mz) • word .X .X .Z +
  (-4*a*c*d*mz - 4*c*d ^ 2*mx) • word .X .Y .I +
  (7*a ^ 2*d ^ 2 + 6*a ^ 2*d*mz - 6*a*d ^ 2*mx + 4*a*d*mx*mz + 3*d ^ 4 + 4*d ^ 2*my ^ 2 + 4*d ^ 2*mz ^ 2) • word .X .Y .X +
  (2*a*d ^ 2*my - 4*a*d*my*mz) • word .X .Y .Y +
  (-3*a ^ 3*d + 8*a ^ 2*d*mx + 4*a*c ^ 2*d - 3*a*d ^ 3 - 4*a*d*mx ^ 2 - 4*a*d*mz ^ 2 - 8*c ^ 2*d*mx) • word .X .Y .Z +
  (-4*a*c*d*my) • word .X .Z .I +
  (6*a ^ 2*d*my + 4*a*d*mx*my + 4*d ^ 3*my) • word .X .Z .X +
  (-3*a ^ 3*d + 8*a ^ 2*d*mx + 4*a*c ^ 2*d - 3*a*d ^ 3 - 2*a*d ^ 2*mz - 4*a*d*mx ^ 2 - 4*a*d*my ^ 2 - 8*c ^ 2*d*mx + 2*d ^ 3*mx - 4*d ^ 2*mx*mz) • word .X .Z .Y +
  (-8*a*d ^ 2*my - 4*a*d*my*mz + 4*d ^ 2*mx*my) • word .X .Z .Z +
  (-4*c ^ 2*d ^ 2) • word .Y .I .I +
  (4*a*c*d ^ 2) • word .Y .I .X

private noncomputable def opN1b (c a d mx my mz : ℂ) : Op (Fin 2) (Fin 3) :=
  (-3*a*c*d ^ 2 + 2*a*c*d*mz - 6*c*d ^ 2*mx + 4*c*d*mx*mz) • word .Y .X .I +
  (5*a ^ 2*d ^ 2 - 6*a ^ 2*d*mz + 6*a*d ^ 2*mx - 4*a*d*mx*mz - 2*c ^ 2*d ^ 2 + 4*c ^ 2*d*mz + 3*d ^ 4 + 4*d ^ 3*mz - 4*d ^ 2*mz ^ 2) • word .Y .X .X +
  (-4*a*d ^ 2*my) • word .Y .X .Y +
  (-3*a*d ^ 3 - 4*a*d ^ 2*mz - 4*a*d*my ^ 2 + 4*a*d*mz ^ 2) • word .Y .X .Z +
  (-2*c*d ^ 2*my - 4*c*d*my*mz) • word .Y .Y .I +
  (-2*a*d ^ 2*my - 4*d ^ 2*mx*my) • word .Y .Y .X +
  (-6*a ^ 2*d ^ 2 - 4*a ^ 2*d*mz + 4*a*d ^ 2*mx + 8*a*d*mx*mz + 2*c ^ 2*d ^ 2 + 4*c ^ 2*d*mz - d ^ 4 + 4*d ^ 2*mz ^ 2) • word .Y .Y .Y +
  (-2*a ^ 2*d*my + 4*a*d*mx*my - 2*d ^ 3*my - 4*d ^ 2*my*mz) • word .Y .Y .Z +
  (2*a ^ 2*c*d + 4*a*c*d*mx - c*d ^ 3 + 4*c*d*mz ^ 2) • word .Y .Z .I +
  (-6*a ^ 3*d - 4*a ^ 2*d*mx + 4*a*c ^ 2*d - 5*a*d ^ 3 - 10*a*d ^ 2*mz + 2*d ^ 3*mx + 4*d ^ 2*mx*mz) • word .Y .Z .X +
  (2*a ^ 2*d*my + 4*a*d*mx*my) • word .Y .Z .Y +
  (4*a ^ 2*d ^ 2 + 8*a ^ 2*d*mz - 4*a*d ^ 2*mx - 8*a*d*mx*mz - 2*c ^ 2*d ^ 2 - 4*c ^ 2*d*mz) • word .Y .Z .Z +
  (2*a*c*d*my + 4*c*d*mx*my) • word .Z .X .I +
  (-6*a ^ 2*d*my - 4*a*d*mx*my + 4*c ^ 2*d*my - 6*d ^ 3*my + 4*d ^ 2*my*mz) • word .Z .X .X +
  (-a*d ^ 3 + 4*a*d ^ 2*mz + 4*a*d*my ^ 2 - 4*a*d*mz ^ 2) • word .Z .X .Y +
  (4*a*d ^ 2*my) • word .Z .X .Z +
  (2*a ^ 2*c*d + 4*a*c*d*mx + 2*c*d ^ 3 - 4*c*d ^ 2*mz + 4*c*d*my ^ 2) • word .Z .Y .I +
  (-6*a ^ 3*d - 4*a ^ 2*d*mx + 4*a*c ^ 2*d - 3*a*d ^ 3 + 2*a*d ^ 2*mz - 2*d ^ 3*mx - 4*d ^ 2*mx*mz) • word .Z .Y .X +
  (8*a ^ 2*d*my - 8*a*d*mx*my - 4*c ^ 2*d*my + 2*d ^ 3*my - 4*d ^ 2*my*mz) • word .Z .Y .Y +
  (a ^ 2*d ^ 2 + 2*a ^ 2*d*mz + 2*a*d ^ 2*mx + 4*a*d*mx*mz + 4*d ^ 2*my ^ 2) • word .Z .Y .Z +
  (6*c*d ^ 2*my - 4*c*d*my*mz) • word .Z .Z .I +
  (6*a*d ^ 2*my - 4*d ^ 2*mx*my) • word .Z .Z .X +
  (3*a ^ 2*d ^ 2 - 2*a ^ 2*d*mz + 2*a*d ^ 2*mx + 4*a*d*mx*mz) • word .Z .Z .Y +
  (-4*a ^ 2*d*my + 8*a*d*mx*my + 4*c ^ 2*d*my) • word .Z .Z .Z

private noncomputable def opN1 (c a d mx my mz : ℂ) : Op (Fin 2) (Fin 3) :=
  opN1a c a d mx my mz + opN1b c a d mx my mz

private noncomputable def opN2a (c a d mx my mz : ℂ) : Op (Fin 2) (Fin 3) :=
  (-4*c ^ 2*d ^ 2) • word .I .I .Y +
  (-8*c*d ^ 2*my - 8*c*d*my*mz) • word .I .X .X +
  (-3*a*c*d ^ 2 - 2*a*c*d*mz + 6*c*d ^ 2*mx + 4*c*d*mx*mz) • word .I .X .Y +
  (-2*a*c*d*my + 4*c*d*mx*my) • word .I .X .Z +
  (2*c ^ 2*d ^ 2 + 4*c ^ 2*d*mz) • word .I .Y .I +
  (4*a*c*d*mz + 4*c*d ^ 2*mx) • word .I .Y .X +
  (2*c*d ^ 2*my - 4*c*d*my*mz) • word .I .Y .Y +
  (2*a ^ 2*c*d - 4*a*c*d*mx + 2*c*d ^ 3 + 4*c*d ^ 2*mz + 4*c*d*my ^ 2) • word .I .Y .Z +
  (4*c ^ 2*d*my) • word .I .Z .I +
  (4*a*c*d*my) • word .I .Z .X +
  (2*a ^ 2*c*d - 4*a*c*d*mx - c*d ^ 3 + 4*c*d*mz ^ 2) • word .I .Z .Y +
  (-6*c*d ^ 2*my - 4*c*d*my*mz) • word .I .Z .Z +
  (4*a*c*d ^ 2) • word .X .I .Y +
  (8*c*d*my*mz) • word .X .X .I +
  (-4*a*d ^ 2*my) • word .X .X .X +
  (5*a ^ 2*d ^ 2 + 6*a ^ 2*d*mz - 6*a*d ^ 2*mx - 4*a*d*mx*mz - 2*c ^ 2*d ^ 2 - 4*c ^ 2*d*mz + 3*d ^ 4 - 4*d ^ 3*mz - 4*d ^ 2*mz ^ 2) • word .X .X .Y +
  (6*a ^ 2*d*my - 4*a*d*mx*my - 4*c ^ 2*d*my + 6*d ^ 3*my + 4*d ^ 2*my*mz) • word .X .X .Z +
  (9*a*c*d ^ 2 - 2*a*c*d*mz + 2*c*d ^ 2*mx - 4*c*d*mx*mz) • word .X .Y .I +
  (7*a ^ 2*d ^ 2 - 6*a ^ 2*d*mz + 6*a*d ^ 2*mx + 4*a*d*mx*mz + 3*d ^ 4 + 4*d ^ 2*my ^ 2 + 4*d ^ 2*mz ^ 2) • word .X .Y .X +
  (2*a*d ^ 2*my - 4*d ^ 2*mx*my) • word .X .Y .Y +
  (-6*a ^ 3*d + 4*a ^ 2*d*mx + 4*a*c ^ 2*d - 3*a*d ^ 3 - 2*a*d ^ 2*mz + 2*d ^ 3*mx - 4*d ^ 2*mx*mz) • word .X .Y .Z +
  (-2*a*c*d*my - 4*c*d*mx*my) • word .X .Z .I +
  (-6*a ^ 2*d*my + 4*a*d*mx*my - 4*d ^ 3*my) • word .X .Z .X

private noncomputable def opN2b (c a d mx my mz : ℂ) : Op (Fin 2) (Fin 3) :=
  (-6*a ^ 3*d + 4*a ^ 2*d*mx + 4*a*c ^ 2*d - 5*a*d ^ 3 + 10*a*d ^ 2*mz - 2*d ^ 3*mx + 4*d ^ 2*mx*mz) • word .X .Z .Y +
  (-6*a*d ^ 2*my - 4*d ^ 2*mx*my) • word .X .Z .Z +
  (-a*c*d ^ 2 - 2*a*c*d*mz - 2*c*d ^ 2*mx - 4*c*d*mx*mz) • word .Y .X .I +
  (3*a ^ 2*d ^ 2 + 6*a ^ 2*d*mz + 2*a*d ^ 2*mx + 4*a*d*mx*mz - 2*c ^ 2*d ^ 2 - 4*c ^ 2*d*mz + d ^ 4 + 4*d ^ 3*mz + 4*d ^ 2*mz ^ 2) • word .Y .X .X +
  (4*a*d ^ 2*my) • word .Y .X .Y +
  (-a*d ^ 3 - 4*a*d ^ 2*mz + 4*a*d*my ^ 2 - 4*a*d*mz ^ 2) • word .Y .X .Z +
  (-2*a*d ^ 2*my - 4*a*d*my*mz) • word .Y .Y .X +
  (-6*a ^ 2*d ^ 2 + 4*a ^ 2*d*mz - 4*a*d ^ 2*mx + 8*a*d*mx*mz + 2*c ^ 2*d ^ 2 - 4*c ^ 2*d*mz - d ^ 4 + 4*d ^ 2*mz ^ 2) • word .Y .Y .Y +
  (-8*a ^ 2*d*my - 8*a*d*mx*my + 4*c ^ 2*d*my - 2*d ^ 3*my - 4*d ^ 2*my*mz) • word .Y .Y .Z +
  (-5*a ^ 2*c*d + 4*c ^ 3*d - 2*c*d ^ 3 - 4*c*d ^ 2*mz + 4*c*d*mx ^ 2) • word .Y .Z .I +
  (-3*a ^ 3*d - 8*a ^ 2*d*mx + 4*a*c ^ 2*d - 3*a*d ^ 3 + 2*a*d ^ 2*mz - 4*a*d*mx ^ 2 - 4*a*d*my ^ 2 + 8*c ^ 2*d*mx - 2*d ^ 3*mx - 4*d ^ 2*mx*mz) • word .Y .Z .X +
  (-2*a ^ 2*d*my + 4*a*d*mx*my) • word .Y .Z .Y +
  (3*a ^ 2*d ^ 2 + 2*a ^ 2*d*mz - 2*a*d ^ 2*mx + 4*a*d*mx*mz) • word .Y .Z .Z +
  (-2*a*c*d*my - 4*c*d*mx*my) • word .Z .X .I +
  (6*a ^ 2*d*my + 4*a*d*mx*my - 4*c ^ 2*d*my - 2*d ^ 3*my - 4*d ^ 2*my*mz) • word .Z .X .X +
  (-3*a*d ^ 3 + 4*a*d ^ 2*mz - 4*a*d*my ^ 2 + 4*a*d*mz ^ 2) • word .Z .X .Y +
  (-4*a*d ^ 2*my) • word .Z .X .Z +
  (-5*a ^ 2*c*d + 4*c ^ 3*d + 2*c*d ^ 3 + 4*c*d ^ 2*mz + 4*c*d*mx ^ 2) • word .Z .Y .I +
  (-3*a ^ 3*d - 8*a ^ 2*d*mx + 4*a*c ^ 2*d - 3*a*d ^ 3 - 4*a*d*mx ^ 2 - 4*a*d*mz ^ 2 + 8*c ^ 2*d*mx) • word .Z .Y .X +
  (2*a ^ 2*d*my + 4*a*d*mx*my + 2*d ^ 3*my - 4*d ^ 2*my*mz) • word .Z .Y .Y +
  (a ^ 2*d ^ 2 - 2*a ^ 2*d*mz - 2*a*d ^ 2*mx + 4*a*d*mx*mz + 4*d ^ 2*my ^ 2) • word .Z .Y .Z +
  (8*a*d ^ 2*my - 4*a*d*my*mz + 4*d ^ 2*mx*my) • word .Z .Z .X +
  (4*a ^ 2*d ^ 2 - 8*a ^ 2*d*mz + 4*a*d ^ 2*mx - 8*a*d*mx*mz - 2*c ^ 2*d ^ 2 + 4*c ^ 2*d*mz) • word .Z .Z .Y +
  (4*a ^ 2*d*my + 8*a*d*mx*my - 4*c ^ 2*d*my) • word .Z .Z .Z

private noncomputable def opN2 (c a d mx my mz : ℂ) : Op (Fin 2) (Fin 3) :=
  opN2a c a d mx my mz + opN2b c a d mx my mz

private noncomputable def opS1 (c a d mx my mz : ℂ) : Op (Fin 2) (Fin 3) :=
  (-14*Complex.I*c*d ^ 2*my + 4*Complex.I*c*d*my*mz) • word .I .X .X +
  (12*Complex.I*c ^ 2*d ^ 2 + 4*Complex.I*c ^ 2*d*mz - 8*Complex.I*c ^ 2*mz ^ 2) • word .I .Y .I +
  (-6*Complex.I*a*c*d ^ 2 - 4*Complex.I*a*c*d*mz + 16*Complex.I*c*d ^ 2*mx) • word .I .Y .X +
  (2*Complex.I*c*d ^ 2*my - 4*Complex.I*c*d*my*mz) • word .I .Y .Y +
  (2*Complex.I*c*d ^ 3 + 12*Complex.I*c*d ^ 2*mz) • word .I .Y .Z +
  (4*Complex.I*c ^ 2*d*my + 8*Complex.I*c ^ 2*my*mz) • word .I .Z .I +
  (-6*Complex.I*a*c*d*my - 4*Complex.I*c*d*mx*my) • word .I .Z .X +
  (-8*Complex.I*c*d ^ 3 + 4*Complex.I*c*d*my ^ 2) • word .I .Z .Y +
  (-20*Complex.I*c*d ^ 2*my) • word .I .Z .Z +
  (20*Complex.I*c*d ^ 2*my) • word .X .X .I +
  (4*Complex.I*a*d ^ 2*my - 12*Complex.I*a*d*my*mz + 4*Complex.I*d ^ 2*mx*my) • word .X .X .X +
  (4*Complex.I*d ^ 4 - 8*Complex.I*d ^ 3*mz) • word .X .X .Y +
  (12*Complex.I*d ^ 3*my - 8*Complex.I*d ^ 2*my*mz) • word .X .X .Z +
  (6*Complex.I*a*c*d ^ 2 - 12*Complex.I*c*d ^ 2*mx) • word .X .Y .I +
  (-2*Complex.I*a ^ 2*d*mz + 2*Complex.I*a*d ^ 2*mx + 4*Complex.I*a*d*mx*mz - 12*Complex.I*c ^ 2*d ^ 2 - 4*Complex.I*d ^ 2*mx ^ 2) • word .X .Y .X +
  (4*Complex.I*a*d ^ 3 - 8*Complex.I*d ^ 3*mx) • word .X .Y .Z +
  (2*Complex.I*a*c*d*my - 4*Complex.I*c*d*mx*my) • word .X .Z .I +
  (-4*Complex.I*a ^ 2*d*my + 8*Complex.I*a*d*mx*my + 4*Complex.I*c ^ 2*d*my) • word .X .Z .X +
  (-4*Complex.I*a*d ^ 3 + 8*Complex.I*d ^ 3*mx) • word .X .Z .Y +
  (-4*Complex.I*a*d ^ 2*my + 8*Complex.I*d ^ 2*mx*my) • word .X .Z .Z +
  (-12*Complex.I*c ^ 2*d ^ 2 + 4*Complex.I*c ^ 2*d*mz + 8*Complex.I*c ^ 2*mz ^ 2) • word .Y .I .I +
  (-6*Complex.I*a*c*d ^ 2 - 12*Complex.I*c*d ^ 2*mx) • word .Y .X .I +
  (4*Complex.I*c*d ^ 2*my) • word .Y .Y .I +
  (-4*Complex.I*a*d ^ 2*my - 8*Complex.I*a*d*my*mz) • word .Y .Y .X +
  (-4*Complex.I*d ^ 4 - 8*Complex.I*d ^ 3*mz) • word .Y .Y .Y +
  (-4*Complex.I*d ^ 3*my - 8*Complex.I*d ^ 2*my*mz) • word .Y .Y .Z +
  (-6*Complex.I*c*d ^ 3 - 12*Complex.I*c*d ^ 2*mz + 4*Complex.I*c*d*my ^ 2) • word .Y .Z .I +
  (2*Complex.I*a*d ^ 2*mz + 4*Complex.I*a*d*mz ^ 2 - 2*Complex.I*d ^ 3*mx - 4*Complex.I*d ^ 2*mx*mz) • word .Y .Z .X +
  (-4*Complex.I*d ^ 4 - 8*Complex.I*d ^ 3*mz) • word .Y .Z .Z +
  (4*Complex.I*c ^ 2*d*my - 8*Complex.I*c ^ 2*my*mz) • word .Z .I .I +
  (2*Complex.I*a*c*d*my + 4*Complex.I*c*d*mx*my) • word .Z .X .I +
  (6*Complex.I*c*d ^ 3 - 12*Complex.I*c*d ^ 2*mz - 4*Complex.I*c*d*my ^ 2) • word .Z .Y .I +
  (8*Complex.I*a*d*my ^ 2) • word .Z .Y .X +
  (8*Complex.I*d ^ 3*my) • word .Z .Y .Y +
  (8*Complex.I*d ^ 2*my ^ 2) • word .Z .Y .Z +
  (24*Complex.I*c*d ^ 2*my) • word .Z .Z .I +
  (-4*Complex.I*a*d*my*mz + 4*Complex.I*d ^ 2*mx*my) • word .Z .Z .X +
  (8*Complex.I*d ^ 3*my) • word .Z .Z .Z

private noncomputable def opSH (c a d mx my mz : ℂ) : Op (Fin 2) (Fin 3) :=
  (12*Complex.I*c ^ 2*d ^ 2 + 4*Complex.I*c ^ 2*d*mz - 8*Complex.I*c ^ 2*mz ^ 2) • word .I .I .Y +
  (4*Complex.I*c ^ 2*d*my + 8*Complex.I*c ^ 2*my*mz) • word .I .I .Z +
  (6*Complex.I*c*d ^ 2*my + 4*Complex.I*c*d*my*mz) • word .I .X .X +
  (6*Complex.I*a*c*d ^ 2 - 12*Complex.I*c*d ^ 2*mx) • word .I .X .Y +
  (2*Complex.I*a*c*d*my - 4*Complex.I*c*d*mx*my) • word .I .X .Z +
  (8*Complex.I*c ^ 2*d*mz) • word .I .Y .I +
  (-12*Complex.I*a*c*d ^ 2 - 4*Complex.I*a*c*d*mz + 4*Complex.I*c*d ^ 2*mx) • word .I .Y .X +
  (6*Complex.I*c*d ^ 2*my - 4*Complex.I*c*d*my*mz) • word .I .Y .Y +
  (-4*Complex.I*c*d ^ 3 + 4*Complex.I*c*d*my ^ 2) • word .I .Y .Z +
  (8*Complex.I*c ^ 2*d*my) • word .I .Z .I +
  (-4*Complex.I*a*c*d*my) • word .I .Z .X +
  (-2*Complex.I*c*d ^ 3 - 12*Complex.I*c*d ^ 2*mz) • word .I .Z .Y +
  (4*Complex.I*c*d ^ 2*my) • word .I .Z .Z +
  (6*Complex.I*c*d ^ 2*my - 4*Complex.I*c*d*my*mz) • word .X .X .I +
  (8*Complex.I*a*d ^ 2*my) • word .X .X .X +
  (8*Complex.I*d ^ 4) • word .X .X .Y +
  (8*Complex.I*d ^ 3*my) • word .X .X .Z +
  (12*Complex.I*a*c*d ^ 2 - 4*Complex.I*a*c*d*mz + 4*Complex.I*c*d ^ 2*mx) • word .X .Y .I +
  (-4*Complex.I*a ^ 2*d*mz + 4*Complex.I*a*d ^ 2*mx + 4*Complex.I*d ^ 4 - 8*Complex.I*d ^ 3*mz + 8*Complex.I*d ^ 2*my ^ 2) • word .X .Y .X +
  (8*Complex.I*a*d*my*mz - 8*Complex.I*d ^ 2*mx*my) • word .X .Y .Y +
  (4*Complex.I*a*d ^ 3 - 8*Complex.I*a*d*my ^ 2 + 8*Complex.I*d ^ 3*mx) • word .X .Y .Z +
  (-4*Complex.I*a*c*d*my) • word .X .Z .I +
  (-8*Complex.I*a ^ 2*d*my + 8*Complex.I*c ^ 2*d*my + 8*Complex.I*d ^ 3*my) • word .X .Z .X +
  (-4*Complex.I*a*d ^ 3 + 2*Complex.I*a*d ^ 2*mz - 4*Complex.I*a*d*mz ^ 2 - 10*Complex.I*d ^ 3*mx + 4*Complex.I*d ^ 2*mx*mz) • word .X .Z .Y +
  (-8*Complex.I*a*d ^ 2*my + 4*Complex.I*a*d*my*mz - 4*Complex.I*d ^ 2*mx*my) • word .X .Z .Z +
  (-12*Complex.I*c ^ 2*d ^ 2 + 4*Complex.I*c ^ 2*d*mz + 8*Complex.I*c ^ 2*mz ^ 2) • word .Y .I .I +
  (-6*Complex.I*a*c*d ^ 2 - 12*Complex.I*c*d ^ 2*mx) • word .Y .X .I +
  (6*Complex.I*c*d ^ 2*my + 4*Complex.I*c*d*my*mz) • word .Y .Y .I +
  (-4*Complex.I*a*d ^ 2*my - 8*Complex.I*a*d*my*mz) • word .Y .Y .X +
  (-4*Complex.I*d ^ 4 - 8*Complex.I*d ^ 3*mz) • word .Y .Y .Y +
  (-4*Complex.I*d ^ 3*my - 8*Complex.I*d ^ 2*my*mz) • word .Y .Y .Z +
  (-6*Complex.I*c*d ^ 3 - 12*Complex.I*c*d ^ 2*mz) • word .Y .Z .I +
  (2*Complex.I*a*d ^ 2*mz + 4*Complex.I*a*d*mz ^ 2 - 2*Complex.I*d ^ 3*mx - 4*Complex.I*d ^ 2*mx*mz) • word .Y .Z .X +
  (-4*Complex.I*d ^ 4 - 8*Complex.I*d ^ 3*mz) • word .Y .Z .Z +
  (4*Complex.I*c ^ 2*d*my - 8*Complex.I*c ^ 2*my*mz) • word .Z .I .I +
  (2*Complex.I*a*c*d*my + 4*Complex.I*c*d*mx*my) • word .Z .X .I +
  (12*Complex.I*c*d ^ 3 - 4*Complex.I*c*d*my ^ 2) • word .Z .Y .I +
  (8*Complex.I*a*d*my ^ 2) • word .Z .Y .X +
  (8*Complex.I*d ^ 3*my) • word .Z .Y .Y +
  (8*Complex.I*d ^ 2*my ^ 2) • word .Z .Y .Z +
  (12*Complex.I*c*d ^ 2*my) • word .Z .Z .I +
  (-4*Complex.I*a*d*my*mz + 4*Complex.I*d ^ 2*mx*my) • word .Z .Z .X +
  (8*Complex.I*d ^ 3*my) • word .Z .Z .Z

private theorem lie_opTf_left (c a d mx my mz α : ℂ) :
    ⁅opTf c a d, leftBond (canonH0 c a d mx my mz α)⁆ = opM1 c a d mx my mz := by
  unfold opTf opM1 pairSum
  rw [leftBond_canonH0]
  simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    word_mul, Pauli.phase, Pauli.combine]
  match_scalars <;> ring

private theorem lie_opTf_H (c a d mx my mz α : ℂ) :
    ⁅opTf c a d, leftBond (canonH0 c a d mx my mz α) + rightBond (canonH0 c a d mx my mz α)⁆ =
      opMH c a d mx my mz := by
  unfold opTf opMH pairSum
  rw [leftBond_canonH0, rightBond_canonH0]
  simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    word_mul, Pauli.phase, Pauli.combine]
  match_scalars <;> ring

private theorem lie_opTf_C (c a d mx my mz α : ℂ) :
    ⁅opTf c a d, ⁅leftBond (canonH0 c a d mx my mz α), rightBond (canonH0 c a d mx my mz α)⁆⁆ =
      opMC c a d mx my mz := by
  unfold opTf opMC pairSum
  rw [lie_canonH0_eq]
  simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    word_mul, Pauli.phase, Pauli.combine]
  match_scalars
  all_goals ring_nf
  all_goals simp only [Complex.I_sq]
  all_goals ring

private theorem lie_opMH_left (c a d mx my mz α : ℂ) :
    ⁅opMH c a d mx my mz, leftBond (canonH0 c a d mx my mz α)⁆ = opN1 c a d mx my mz := by
  unfold opMH opN1 opN1a opN1b
  rw [leftBond_canonH0]
  simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    word_mul, Pauli.phase, Pauli.combine]
  match_scalars
  all_goals ring_nf
  all_goals simp only [Complex.I_sq]
  all_goals ring

private theorem lie_opMH_right (c a d mx my mz α : ℂ) :
    ⁅opMH c a d mx my mz, rightBond (canonH0 c a d mx my mz α)⁆ = opN2 c a d mx my mz := by
  unfold opMH opN2 opN2a opN2b
  rw [rightBond_canonH0]
  simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    word_mul, Pauli.phase, Pauli.combine]
  match_scalars
  all_goals ring_nf
  all_goals simp only [Complex.I_sq]
  all_goals ring

private theorem lie_opSf_left (c a d mx my mz α : ℂ) :
    ⁅opSf c a d mx my mz, leftBond (canonH0 c a d mx my mz α)⁆ = opS1 c a d mx my mz := by
  unfold opSf opS1 pairSum singleSum
  rw [leftBond_canonH0]
  simp only [Ring.lie_def, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    word_mul, Pauli.phase, Pauli.combine]
  match_scalars <;> ring

private theorem lie_opSf_H (c a d mx my mz α : ℂ) :
    ⁅opSf c a d mx my mz, leftBond (canonH0 c a d mx my mz α) + rightBond (canonH0 c a d mx my mz α)⁆ =
      opSH c a d mx my mz := by
  unfold opSf opSH pairSum singleSum
  rw [leftBond_canonH0, rightBond_canonH0]
  simp only [Ring.lie_def, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    word_mul, Pauli.phase, Pauli.combine]
  match_scalars <;> ring

private theorem trace_linOp_adj (T : Op (Fin 2) (Fin 3)) (h₀ E : Op (Fin 2) (Fin 2)) :
    (T * linOp h₀ E).trace =
      Complex.I * ((⁅T, leftBond h₀ + rightBond h₀⁆ * leftBond E).trace +
        (⁅T, leftBond h₀⁆ * rightBond E).trace) := by
  have h1 : linOp h₀ E =
      Complex.I • (⁅leftBond h₀ + rightBond h₀, leftBond E⁆ + ⁅leftBond h₀, rightBond E⁆) := by
    simp only [linOp, op_add_lie]; abel_nf
  rw [h1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_add, Matrix.trace_add,
    trace_mul_lie, trace_mul_lie]

private theorem trace_derivDcOp_adj (T : Op (Fin 2) (Fin 3)) (h₀ E : Op (Fin 2) (Fin 2)) :
    (T * derivDcOp h₀ E).trace =
      -(⁅T, ⁅leftBond h₀, rightBond h₀⁆⁆ * leftBond E).trace -
      (⁅T, ⁅leftBond h₀, rightBond h₀⁆⁆ * rightBond E).trace -
      (⁅⁅T, leftBond h₀ + rightBond h₀⁆, rightBond h₀⁆ * leftBond E).trace +
      (⁅⁅T, leftBond h₀ + rightBond h₀⁆, leftBond h₀⁆ * rightBond E).trace := by
  unfold derivDcOp
  rw [mul_add, Matrix.trace_add]
  have h1 : (T * ⁅leftBond E + rightBond E, ⁅leftBond h₀, rightBond h₀⁆⁆).trace =
      -(⁅T, ⁅leftBond h₀, rightBond h₀⁆⁆ * leftBond E).trace -
      (⁅T, ⁅leftBond h₀, rightBond h₀⁆⁆ * rightBond E).trace := by
    rw [op_lie_skew, Matrix.mul_neg, Matrix.trace_neg, trace_mul_lie, mul_add, Matrix.trace_add]
    ring
  have h2 : (T * ⁅leftBond h₀ + rightBond h₀,
      ⁅leftBond E, rightBond h₀⁆ + ⁅leftBond h₀, rightBond E⁆⁆).trace =
      -(⁅⁅T, leftBond h₀ + rightBond h₀⁆, rightBond h₀⁆ * leftBond E).trace +
      (⁅⁅T, leftBond h₀ + rightBond h₀⁆, leftBond h₀⁆ * rightBond E).trace := by
    rw [trace_mul_lie, mul_add, Matrix.trace_add,
      op_lie_skew (leftBond E) (rightBond h₀), Matrix.mul_neg, Matrix.trace_neg,
      trace_mul_lie, trace_mul_lie]
  rw [h1, h2]
  ring

private theorem trace_opTf_linOp_basis (c a d mx my mz α : ℂ) (p q : Pauli) :
    (opTf c a d * linOp (canonH0 c a d mx my mz α) (PauliWord.matrix ![p, q])).trace = 0 := by
  rw [trace_linOp_adj, lie_opTf_H, lie_opTf_left, leftBond_w2, rightBond_w2]
  unfold opMH opM1
  cases p <;> cases q <;>
    simp only [add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, trace_word_mul,
      reduceCtorEq, and_self, and_false, false_and, ↓reduceIte, smul_eq_mul, mul_zero,
      add_zero, zero_add]
  all_goals ring

private theorem trace_opTf_linOp (c a d mx my mz α : ℂ) (E : Op (Fin 2) (Fin 2)) :
    (opTf c a d * linOp (canonH0 c a d mx my mz α) E).trace = 0 := by
  have hmem : E ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix 2)) := by
    rw [PauliWord.span_all]; trivial
  induction hmem using Submodule.span_induction with
  | zero => simp [linOp, leftBond, rightBond, op_lie_zero]
  | add X Y _ _ hX hY =>
    have hadd : linOp (canonH0 c a d mx my mz α) (X + Y) =
        linOp (canonH0 c a d mx my mz α) X + linOp (canonH0 c a d mx my mz α) Y := by
      simp only [linOp, leftBond_add, rightBond_add, op_lie_add, smul_add]; abel
    rw [hadd, mul_add, Matrix.trace_add, hX, hY, add_zero]
  | smul r X _ hX =>
    have hsmul : linOp (canonH0 c a d mx my mz α) (r • X) =
        r • linOp (canonH0 c a d mx my mz α) X := by
      simp only [linOp, leftBond_smul, rightBond_smul, op_lie_smul, ← smul_add]
      rw [smul_comm]
    rw [hsmul, Matrix.mul_smul, Matrix.trace_smul, hX, smul_zero]
  | mem X hX =>
    obtain ⟨u, rfl⟩ := hX
    have hu : u = ![u 0, u 1] := by funext i; fin_cases i <;> rfl
    rw [hu]
    exact trace_opTf_linOp_basis c a d mx my mz α (u 0) (u 1)

private theorem trace_opTf_derivDc_eq_opSf_linOp_basis (c a d mx my mz α : ℂ) (p q : Pauli) :
    (opTf c a d * derivDcOp (canonH0 c a d mx my mz α) (PauliWord.matrix ![p, q])).trace =
    (opSf c a d mx my mz * linOp (canonH0 c a d mx my mz α) (PauliWord.matrix ![p, q])).trace := by
  rw [trace_derivDcOp_adj, trace_linOp_adj, lie_opTf_C, lie_opTf_H, lie_opMH_right, lie_opMH_left,
    lie_opSf_H, lie_opSf_left, leftBond_w2, rightBond_w2]
  unfold opMC opN1 opN1a opN1b opN2 opN2a opN2b opS1 opSH
  cases p <;> cases q <;>
    simp only [add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, trace_word_mul,
      reduceCtorEq, and_self, and_false, false_and, ↓reduceIte, smul_eq_mul, mul_zero,
      add_zero, zero_add]
  all_goals ring_nf
  all_goals simp only [Complex.I_sq]
  all_goals ring

private theorem trace_opTf_derivDc_eq_opSf_linOp (c a d mx my mz α : ℂ) (E : Op (Fin 2) (Fin 2)) :
    (opTf c a d * derivDcOp (canonH0 c a d mx my mz α) E).trace =
    (opSf c a d mx my mz * linOp (canonH0 c a d mx my mz α) E).trace := by
  have hmem : E ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix 2)) := by
    rw [PauliWord.span_all]; trivial
  induction hmem using Submodule.span_induction with
  | zero =>
    simp [derivDcOp, linOp, leftBond, rightBond, op_zero_lie, op_lie_zero]
  | add X Y _ _ hX hY =>
    have hD : derivDcOp (canonH0 c a d mx my mz α) (X + Y) =
        derivDcOp (canonH0 c a d mx my mz α) X + derivDcOp (canonH0 c a d mx my mz α) Y := by
      simp only [derivDcOp, leftBond_add, rightBond_add, op_add_lie, op_lie_add]; abel
    have hL : linOp (canonH0 c a d mx my mz α) (X + Y) =
        linOp (canonH0 c a d mx my mz α) X + linOp (canonH0 c a d mx my mz α) Y := by
      simp only [linOp, leftBond_add, rightBond_add, op_lie_add, smul_add]; abel
    rw [hD, hL, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, hX, hY]
  | smul r X _ hX =>
    have hD : derivDcOp (canonH0 c a d mx my mz α) (r • X) =
        r • derivDcOp (canonH0 c a d mx my mz α) X := by
      simp only [derivDcOp, leftBond_smul, rightBond_smul, op_smul_lie, op_lie_smul, ← smul_add]
    have hL : linOp (canonH0 c a d mx my mz α) (r • X) =
        r • linOp (canonH0 c a d mx my mz α) X := by
      simp only [linOp, leftBond_smul, rightBond_smul, op_lie_smul, ← smul_add]
      rw [smul_comm]
    rw [hD, hL, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, hX]
  | mem X hX =>
    obtain ⟨u, rfl⟩ := hX
    have hu : u = ![u 0, u 1] := by funext i; fin_cases i <;> rfl
    rw [hu]
    exact trace_opTf_derivDc_eq_opSf_linOp_basis c a d mx my mz α (u 0) (u 1)

private theorem trace_opSf_dcOp (c a d mx my mz α : ℂ) :
    (opSf c a d mx my mz * dcOp (canonH0 c a d mx my mz α)).trace =
      192 * c ^ 2 * a * d ^ 3 := by
  unfold dcOp opSf pairSum singleSum
  rw [lie_canonH0_eq, leftBond_canonH0, rightBond_canonH0]
  simp only [Ring.lie_def, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, word_mul,
    Pauli.phase, Pauli.combine, trace_word, reduceCtorEq, and_self, and_false, false_and,
    ↓reduceIte, smul_eq_mul, mul_zero, add_zero, zero_add, sub_zero]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-! ### Smooth calculus on finite matrices -/

private theorem real_smul_eq_complex_smul_mat {n : Type*} (r : ℝ) (A : Matrix n n ℂ) :
    r • A = (r : ℂ) • A := by
  ext s t; simp [Complex.real_smul]

private noncomputable def entryCLM (i j : Fin 3 → Fin 2) :
    Op (Fin 2) (Fin 3) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun r A => by simp [Complex.real_smul] }

private noncomputable def leftBondCLM : Op (Fin 2) (Fin 2) →L[ℝ] Op (Fin 2) (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := leftBond
      map_add' := leftBond_add
      map_smul' := fun r A => by
        simp only [RingHom.id_apply, real_smul_eq_complex_smul_mat, leftBond_smul] }

private noncomputable def rightBondCLM : Op (Fin 2) (Fin 2) →L[ℝ] Op (Fin 2) (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := rightBond
      map_add' := rightBond_add
      map_smul' := fun r A => by
        simp only [RingHom.id_apply, real_smul_eq_complex_smul_mat, rightBond_smul] }

private noncomputable def conjCLM (S T : Mat2) : Op (Fin 2) (Fin 2) →L[ℝ] Op (Fin 2) (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := conj S T
      map_add' := conj_add
      map_smul' := fun r A => by
        simp only [RingHom.id_apply, real_smul_eq_complex_smul_mat, conj_smul] }

private theorem entryDeriv_of_hasDerivAt {f : ℝ → Op (Fin 2) (Fin 3)} {f' : Op (Fin 2) (Fin 3)}
    (hf : HasDerivAt f f' 0) (i j : Fin 3 → Fin 2) :
    HasDerivAt (fun t => f t i j) (f' i j) 0 :=
  (entryCLM i j).hasFDerivAt.comp_hasDerivAt 0 hf

private theorem entryDeriv_add {f g : ℝ → Op (Fin 2) (Fin 3)} {f' g' : Op (Fin 2) (Fin 3)}
    (hf : ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) 0)
    (hg : ∀ i j, HasDerivAt (fun t => g t i j) (g' i j) 0) :
    ∀ i j, HasDerivAt (fun t => (f t + g t) i j) ((f' + g') i j) 0 :=
  fun i j => (hf i j).add (hg i j)

private theorem entryDeriv_smul (z : ℂ) {f : ℝ → Op (Fin 2) (Fin 3)} {f' : Op (Fin 2) (Fin 3)}
    (hf : ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) 0) :
    ∀ i j, HasDerivAt (fun t => (z • f t) i j) ((z • f') i j) 0 := fun i j => by
  have h : HasDerivAt (fun t => z * f t i j) (0 * f 0 i j + z * f' i j) 0 :=
    (hasDerivAt_const 0 z).mul (hf i j)
  simpa only [zero_mul, zero_add, Matrix.smul_apply, smul_eq_mul] using h

private theorem entryDeriv_mul {f g : ℝ → Op (Fin 2) (Fin 3)} {f' g' : Op (Fin 2) (Fin 3)}
    (hf : ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) 0)
    (hg : ∀ i j, HasDerivAt (fun t => g t i j) (g' i j) 0) :
    ∀ i j, HasDerivAt (fun t => (f t * g t) i j) ((f' * g 0 + f 0 * g') i j) 0 := fun i j => by
  have hsum : HasDerivAt (fun t => ∑ k, f t i k * g t k j)
      (∑ k, (f' i k * g 0 k j + f 0 i k * g' k j)) 0 :=
    HasDerivAt.fun_sum fun k _ => (hf i k).mul (hg k j)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

private theorem entryDeriv_lie {f g : ℝ → Op (Fin 2) (Fin 3)} {f' g' : Op (Fin 2) (Fin 3)}
    (hf : ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) 0)
    (hg : ∀ i j, HasDerivAt (fun t => g t i j) (g' i j) 0) :
    ∀ i j, HasDerivAt (fun t => ⁅f t, g t⁆ i j) ((⁅f', g 0⁆ + ⁅f 0, g'⁆) i j) 0 := fun i j => by
  have hfg := entryDeriv_mul hf hg i j
  have hgf := entryDeriv_mul hg hf i j
  have hsub : HasDerivAt (fun t => (f t * g t) i j + (-1 : ℂ) * (g t * f t) i j)
      ((f' * g 0 + f 0 * g') i j + (-1 : ℂ) * (g' * f 0 + g 0 * f') i j) 0 :=
    hfg.add (hgf.const_mul (-1 : ℂ))
  have hfn : (fun t => ⁅f t, g t⁆ i j) =
      (fun t => (f t * g t) i j + (-1 : ℂ) * (g t * f t) i j) := by
    funext t; simp only [Ring.lie_def, Matrix.sub_apply]; ring
  have hder : (⁅f', g 0⁆ + ⁅f 0, g'⁆) i j =
      (f' * g 0 + f 0 * g') i j + (-1 : ℂ) * (g' * f 0 + g 0 * f') i j := by
    simp only [Ring.lie_def, Matrix.add_apply, Matrix.sub_apply]; ring
  rw [hfn, hder]
  exact hsub

private theorem traceDeriv_of_entryDeriv (T : Op (Fin 2) (Fin 3))
    {f : ℝ → Op (Fin 2) (Fin 3)} {f' : Op (Fin 2) (Fin 3)}
    (hf : ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) 0) :
    HasDerivAt (fun t => (T * f t).trace) (T * f').trace 0 := by
  have hsum : HasDerivAt (fun t => ∑ i, ∑ k, T i k * f t k i)
      (∑ i, ∑ k, (0 * f 0 k i + T i k * f' k i)) 0 :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun k _ =>
      (hasDerivAt_const 0 (T i k)).mul (hf k i)
  simpa only [zero_mul, zero_add, Matrix.trace, Matrix.diag, Matrix.mul_apply] using hsum

private theorem hasDerivAt_trace_lhs (T : Op (Fin 2) (Fin 3))
    {g : ℝ → Op (Fin 2) (Fin 2)} {g1 g2 : Op (Fin 2) (Fin 2)}
    (hg1 : HasDerivAt g g1 0) (hg2 : HasDerivAt (deriv g) g2 0) :
    HasDerivAt
      (fun t =>
        (T * (⁅leftBond (g t) + rightBond (g t), ⁅leftBond (g t), rightBond (g t)⁆⁆ +
          Complex.I • (⁅leftBond (g t), leftBond (deriv g t)⁆ +
            ⁅leftBond (g t), rightBond (deriv g t)⁆ +
            ⁅rightBond (g t), leftBond (deriv g t)⁆))).trace)
      (T * (derivDcOp (g 0) g1 + linOp (g 0) g2)).trace 0 := by
  have hL1 : ∀ i j, HasDerivAt (fun t => leftBond (g t) i j) (leftBond g1 i j) 0 :=
    entryDeriv_of_hasDerivAt (leftBondCLM.hasFDerivAt.comp_hasDerivAt 0 hg1)
  have hR1 : ∀ i j, HasDerivAt (fun t => rightBond (g t) i j) (rightBond g1 i j) 0 :=
    entryDeriv_of_hasDerivAt (rightBondCLM.hasFDerivAt.comp_hasDerivAt 0 hg1)
  have hL2 : ∀ i j, HasDerivAt (fun t => leftBond (deriv g t) i j) (leftBond g2 i j) 0 :=
    entryDeriv_of_hasDerivAt (leftBondCLM.hasFDerivAt.comp_hasDerivAt 0 hg2)
  have hR2 : ∀ i j, HasDerivAt (fun t => rightBond (deriv g t) i j) (rightBond g2 i j) 0 :=
    entryDeriv_of_hasDerivAt (rightBondCLM.hasFDerivAt.comp_hasDerivAt 0 hg2)
  have hdc := entryDeriv_lie (entryDeriv_add hL1 hR1) (entryDeriv_lie hL1 hR1)
  have hlin_raw := entryDeriv_add (entryDeriv_add (entryDeriv_lie hL1 hL2) (entryDeriv_lie hL1 hR2))
    (entryDeriv_lie hR1 hL2)
  have hdg0 : deriv g 0 = g1 := hg1.deriv
  have hlin_simp :
      ((⁅leftBond g1, leftBond (deriv g 0)⁆ + ⁅leftBond (g 0), leftBond g2⁆) +
       (⁅leftBond g1, rightBond (deriv g 0)⁆ + ⁅leftBond (g 0), rightBond g2⁆) +
       (⁅rightBond g1, leftBond (deriv g 0)⁆ + ⁅rightBond (g 0), leftBond g2⁆)) =
      ⁅leftBond (g 0), leftBond g2⁆ + ⁅leftBond (g 0), rightBond g2⁆ +
        ⁅rightBond (g 0), leftBond g2⁆ := by
    rw [hdg0, op_lie_self, zero_add, op_lie_skew (rightBond g1) (leftBond g1)]
    abel
  have hlin : ∀ i j, HasDerivAt
      (fun t => (⁅leftBond (g t), leftBond (deriv g t)⁆ +
        ⁅leftBond (g t), rightBond (deriv g t)⁆ +
        ⁅rightBond (g t), leftBond (deriv g t)⁆) i j)
      ((⁅leftBond (g 0), leftBond g2⁆ + ⁅leftBond (g 0), rightBond g2⁆ +
        ⁅rightBond (g 0), leftBond g2⁆) i j) 0 := fun i j => by
    simpa only [hlin_simp] using hlin_raw i j
  have hIsmul := entryDeriv_smul Complex.I hlin
  exact traceDeriv_of_entryDeriv T (entryDeriv_add hdc hIsmul)

/-! ### Generating bond density characterization in canonical coordinates -/

private noncomputable def canonParam (c a d : ℝ) : Parameters :=
  ⟨Matrix.diagonal ![c, 0, 0], ![a, 0, d]⟩

private theorem canonParam_bondDensity (c a d : ℝ) :
    bondDensity (canonParam c a d) = (c : ℂ) • PauliWord.matrix ![.X, .X] := by
  have hv0 : (![c, (0 : ℝ), 0] : Fin 3 → ℝ) 0 = c := rfl
  have hv1 : (![c, (0 : ℝ), 0] : Fin 3 → ℝ) 1 = 0 := rfl
  have hv2 : (![c, (0 : ℝ), 0] : Fin 3 → ℝ) 2 = 0 := rfl
  simp only [bondDensity, canonParam, Fin.sum_univ_three, Matrix.diagonal_apply, ↓reduceIte,
    Fin.isValue, Fin.reduceEq, hv0, hv1, hv2, Complex.ofReal_zero, zero_smul, add_zero,
    SpinHalfNearestNeighbor.axis, Matrix.cons_val_zero, PauliWord.matrix]

private theorem embed_shift3_w2_0 (p q : Pauli) :
    Op.embed (Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3)) (PauliWord.matrix ![p, q]) =
      word p q .I := leftBond_w2 p q

private theorem embed_shift3_w2_1 (p q : Pauli) :
    Op.embed (Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3)) (PauliWord.matrix ![p, q]) =
      word .I p q := rightBond_w2 p q

private theorem embed_shift3_w2_2 (p q : Pauli) :
    Op.embed (Chain.shift (2 : Fin 3) (by decide : 2 ≤ 3)) (PauliWord.matrix ![p, q]) =
      word q .I p := by
  refine PauliWord.embed_matrix _ ![p, q] ![q, .I, p] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · exact absurd ⟨1, rfl⟩ hi
    · rfl
    · exact absurd ⟨0, rfl⟩ hi

private theorem op2_reconstruct (A : Op (Fin 2) (Fin 2)) :
    ∑ u : PauliWord 2, u.coeff A • u.matrix = A := by
  have hmem : A ∈ Chain.rangeLE (Fin 2) .periodic 2 2 := by
    have hshift : Op.embed (Chain.shift (0 : Fin 2) (le_rfl : 2 ≤ 2)) A = A := by
      ext s t
      have he : Chain.shift (0 : Fin 2) (le_rfl : 2 ≤ 2) = Function.Embedding.refl (Fin 2) := by
        ext i; fin_cases i <;> rfl
      rw [he, Op.embed_apply]
      have htr : ∀ i, (∀ a : Fin 2, Function.Embedding.refl (Fin 2) a ≠ i) → s i = t i :=
        fun i hi => absurd rfl (hi i)
      rw [ite_eq_left htr]
      congr 1
    rw [← hshift]
    exact Chain.embed_shift_mem_rangeLE le_rfl le_rfl (by simp [Boundary.starts]) A
  exact PauliWord.reconstruct hmem

private theorem coeff_word3 (a b c d e f : Pauli) :
    PauliWord.coeff ![a, b, c] (word d e f) = if a = d ∧ b = e ∧ c = f then 1 else 0 := by
  rw [word, PauliWord.coeff_matrix]
  have hiff : (![a, b, c] : PauliWord 3) = ![d, e, f] ↔ a = d ∧ b = e ∧ c = f := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  simp only [hiff]

private theorem canon_bondDensity_form {c a d : ℝ} {g0 : Op (Fin 2) (Fin 2)}
    (hgen : Chain.translationSum .periodic (by decide : 2 ≤ 3) g0 =
      hamiltonian .periodic (canonParam c a d) 3) :
    ∃ mx my mz α : ℂ, g0 = canonH0 c a d mx my mz α := by
  have hexp : g0 = ∑ u : PauliWord 2, u.coeff g0 • u.matrix := (op2_reconstruct g0).symm
  have hts : Chain.translationSum .periodic (by decide : 2 ≤ 3) g0 =
      ∑ u : PauliWord 2, u.coeff g0 •
        (word (u 0) (u 1) .I + word .I (u 0) (u 1) + word (u 1) .I (u 0)) := by
    conv_lhs => rw [hexp]
    simp only [Chain.translationSum, Boundary.starts, Fin.sum_univ_three,
      Op.embed_sum, Op.embed_smul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hu : u = ![u 0, u 1] := by funext i; fin_cases i <;> rfl
    have he0 : Op.embed (Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3)) u.matrix = word (u 0) (u 1) .I := by
      conv_lhs => rw [hu]; exact embed_shift3_w2_0 (u 0) (u 1)
    have he1 : Op.embed (Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3)) u.matrix = word .I (u 0) (u 1) := by
      conv_lhs => rw [hu]; exact embed_shift3_w2_1 (u 0) (u 1)
    have he2 : Op.embed (Chain.shift (2 : Fin 3) (by decide : 2 ≤ 3)) u.matrix = word (u 1) .I (u 0) := by
      conv_lhs => rw [hu]; exact embed_shift3_w2_2 (u 0) (u 1)
    rw [he0, he1, he2, ← smul_add, ← smul_add]
  have hham : hamiltonian .periodic (canonParam c a d) 3 =
      (c : ℂ) • (word .X .X .I + word .I .X .X + word .X .I .X) +
      (a : ℂ) • (word .X .I .I + word .I .X .I + word .I .I .X) +
      (d : ℂ) • (word .Z .I .I + word .I .Z .I + word .I .I .Z) := by
    unfold hamiltonian
    rw [dite_eq_left (by decide : 2 ≤ 3), canonParam_bondDensity]
    simp only [Chain.translationSum, Boundary.starts, Fin.sum_univ_three,
      Op.embed_smul, embed_shift3_w2_0, embed_shift3_w2_1, embed_shift3_w2_2]
    have hb0 : (canonParam c a d).b 0 = a := rfl
    have hb1 : (canonParam c a d).b 1 = 0 := rfl
    have hb2 : (canonParam c a d).b 2 = d := rfl
    have hsite (p : Pauli) (k : Fin 3) : Op.site p.matrix k =
        match k with
        | 0 => word p .I .I
        | 1 => word .I p .I
        | 2 => word .I .I p := by
      fin_cases k <;>
        (rw [Op.site, word, PauliWord.matrix, PauliString.toOp]; congr 1; funext i;
          fin_cases i <;> simp [Pauli.matrix])
    simp only [hb0, hb1, hb2, Complex.ofReal_zero, zero_smul, add_zero,
      SpinHalfNearestNeighbor.axis, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, hsite, ← smul_add]
    abel
  have hcoeff (w : PauliWord 3) :
      w.coeff (Chain.translationSum .periodic (by decide : 2 ≤ 3) g0) =
      w.coeff (hamiltonian .periodic (canonParam c a d) 3) := congrArg w.coeff hgen
  have coeff_sum_univ (f : PauliWord 2 → Op (Fin 2) (Fin 3)) (w : PauliWord 3) :
      w.coeff (∑ u : PauliWord 2, f u) = ∑ u : PauliWord 2, w.coeff (f u) := by
    classical
    have hfin : ∀ s : Finset (PauliWord 2), w.coeff (∑ u ∈ s, f u) = ∑ u ∈ s, w.coeff (f u) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => rw [Finset.sum_insert hx, PauliWord.coeff_add, ih, Finset.sum_insert hx]
    exact hfin Finset.univ
  have hpair (p q : Pauli) (hp : p ≠ .I) (hq : q ≠ .I) :
      PauliWord.coeff ![p, q] g0 = if p = .X ∧ q = .X then (c : ℂ) else 0 := by
    have h := hcoeff ![p, q, .I]
    rw [hts, hham, coeff_sum_univ] at h
    have hterm (u : PauliWord 2) :
        PauliWord.coeff ![p, q, .I]
          (u.coeff g0 • (word (u 0) (u 1) .I + word .I (u 0) (u 1) + word (u 1) .I (u 0))) =
        if u = ![p, q] then u.coeff g0 else 0 := by
      rw [PauliWord.coeff_smul, PauliWord.coeff_add, PauliWord.coeff_add,
        coeff_word3, coeff_word3, coeff_word3]
      have h1 : (p = u 0 ∧ q = u 1) ↔ u = ![p, q] := by
        constructor
        · rintro ⟨h0, h1⟩; funext i; fin_cases i
          · exact h0.symm
          · exact h1.symm
        · intro e; subst e; exact ⟨rfl, rfl⟩
      simp only [and_true, h1, hp, hq, false_and, and_false, ↓reduceIte, add_zero]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun u _ => hterm u] at h
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    rw [h]
    simp only [PauliWord.coeff_add, PauliWord.coeff_smul, coeff_word3]
    cases p <;> cases q <;> simp at hp hq ⊢
  have hsingle (p : Pauli) (hp : p ≠ .I) :
      PauliWord.coeff ![p, .I] g0 + PauliWord.coeff ![.I, p] g0 =
        if p = .X then (a : ℂ) else if p = .Z then (d : ℂ) else 0 := by
    have h := hcoeff ![p, .I, .I]
    rw [hts, hham, coeff_sum_univ] at h
    have hterm (u : PauliWord 2) :
        PauliWord.coeff ![p, .I, .I]
          (u.coeff g0 • (word (u 0) (u 1) .I + word .I (u 0) (u 1) + word (u 1) .I (u 0))) =
        (if u = ![p, .I] then u.coeff g0 else 0) + (if u = ![.I, p] then u.coeff g0 else 0) := by
      rw [PauliWord.coeff_smul, PauliWord.coeff_add, PauliWord.coeff_add,
        coeff_word3, coeff_word3, coeff_word3]
      have h1 : (p = u 0 ∧ Pauli.I = u 1) ↔ u = ![p, .I] := by
        constructor
        · rintro ⟨h0, h1⟩; funext i; fin_cases i
          · exact h0.symm
          · exact h1.symm
        · intro e; subst e; exact ⟨rfl, rfl⟩
      have h3 : (p = u 1 ∧ Pauli.I = u 0) ↔ u = ![.I, p] := by
        constructor
        · rintro ⟨h1, h0⟩; funext i; fin_cases i
          · exact h0.symm
          · exact h1.symm
        · intro e; subst e; exact ⟨rfl, rfl⟩
      simp only [and_true, true_and, h1, h3, hp, false_and, ↓reduceIte, add_zero, mul_add]
      congr 1 <;> split_ifs <;> simp
    rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_add_distrib] at h
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    rw [h]
    simp only [PauliWord.coeff_add, PauliWord.coeff_smul, coeff_word3]
    cases p <;> simp at hp ⊢
  let cx0 := PauliWord.coeff ![Pauli.X, .I] g0
  let cy0 := PauliWord.coeff ![Pauli.Y, .I] g0
  let cz0 := PauliWord.coeff ![Pauli.Z, .I] g0
  let c00 := PauliWord.coeff ![Pauli.I, .I] g0
  refine ⟨cx0 - (a : ℂ) / 2, cy0, cz0 - (d : ℂ) / 2, c00, ?_⟩
  have hXsum := hsingle .X (by decide)
  have hYsum := hsingle .Y (by decide)
  have hZsum := hsingle .Z (by decide)
  simp only [↓reduceIte, reduceCtorEq] at hXsum hYsum hZsum
  have hsum16 : g0 = ∑ p : Pauli, ∑ q : Pauli,
      PauliWord.coeff ![p, q] g0 • PauliWord.matrix ![p, q] := by
    conv_lhs => rw [hexp]
    let e : Pauli × Pauli ≃ PauliWord 2 :=
      { toFun := fun pq => ![pq.1, pq.2]
        invFun := fun u => (u 0, u 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun u => by funext i; fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => rfl
  rw [hsum16]
  have hp_eval : ∀ p : Pauli,
      ∑ q : Pauli, PauliWord.coeff ![p, q] g0 • PauliWord.matrix ![p, q] =
      PauliWord.coeff ![p, .I] g0 • PauliWord.matrix ![p, .I] +
      PauliWord.coeff ![p, .X] g0 • PauliWord.matrix ![p, .X] +
      PauliWord.coeff ![p, .Y] g0 • PauliWord.matrix ![p, .Y] +
      PauliWord.coeff ![p, .Z] g0 • PauliWord.matrix ![p, .Z] := fun p => by
    have huniv : (Finset.univ : Finset Pauli) = {.I, .X, .Y, .Z} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    abel
  have hp_outer : ∀ f : Pauli → Op (Fin 2) (Fin 2), ∑ p : Pauli, f p = f .I + f .X + f .Y + f .Z := by
    intro f
    have huniv : (Finset.univ : Finset Pauli) = {.I, .X, .Y, .Z} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    abel
  rw [hp_outer]
  simp only [hp_eval]
  rw [hpair .X .X (by decide) (by decide), hpair .X .Y (by decide) (by decide),
    hpair .X .Z (by decide) (by decide), hpair .Y .X (by decide) (by decide),
    hpair .Y .Y (by decide) (by decide), hpair .Y .Z (by decide) (by decide),
    hpair .Z .X (by decide) (by decide), hpair .Z .Y (by decide) (by decide),
    hpair .Z .Z (by decide) (by decide)]
  simp only [↓reduceIte, reduceCtorEq, and_self, and_false, false_and, zero_smul, add_zero]
  have hIX : PauliWord.coeff ![Pauli.I, .X] g0 = (a : ℂ) - cx0 := by
    linear_combination hXsum
  have hIY : PauliWord.coeff ![Pauli.I, .Y] g0 = -cy0 := by
    linear_combination hYsum
  have hIZ : PauliWord.coeff ![Pauli.I, .Z] g0 = (d : ℂ) - cz0 := by
    linear_combination hZsum
  rw [hIX, hIY, hIZ]
  unfold canonH0
  have e1 : (a : ℂ) / 2 + (cx0 - (a : ℂ) / 2) = cx0 := by ring
  have e2 : (a : ℂ) / 2 - (cx0 - (a : ℂ) / 2) = (a : ℂ) - cx0 := by ring
  have e3 : (d : ℂ) / 2 + (cz0 - (d : ℂ) / 2) = cz0 := by ring
  have e4 : (d : ℂ) / 2 - (cz0 - (d : ℂ) / 2) = (d : ℂ) - cz0 := by ring
  rw [e1, e2, e3, e4]
  dsimp only [cx0, cy0, cz0, c00]
  abel

/-! ### Conjugation of `LocalIdentity` and frame reduction of `isingMixed` -/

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

private def frameMatrix (x z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ![x, crossProduct z x, z] j i

private theorem oriented_frame_of_unit_pair {x z : Fin 3 → ℝ}
    (xx : x ⬝ᵥ x = 1) (zz : z ⬝ᵥ z = 1) (xz : x ⬝ᵥ z = 0) :
    let O := frameMatrix x z
    O.transpose * O = 1 ∧ O.col 1 = crossProduct (O.col 2) (O.col 0) := by
  let y := crossProduct z x
  have zx : z ⬝ᵥ x = 0 := by rwa [dotProduct_comm]
  have zy : z ⬝ᵥ y = 0 := dot_self_cross _ _
  have xy : x ⬝ᵥ y = 0 := dot_cross_self _ _
  have yz : y ⬝ᵥ z = 0 := by rwa [dotProduct_comm]
  have yx : y ⬝ᵥ x = 0 := by rwa [dotProduct_comm]
  have yy : y ⬝ᵥ y = 1 := by simp [y, cross_dot_cross, zz, xx, zx, xz]
  refine ⟨?_, ?_⟩
  · ext a b
    change dotProduct (![x, y, z] a) (![x, y, z] b) = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b
    fin_cases a <;> fin_cases b <;> simp [xx, xy, xz, yx, yy, yz, zx, zy, zz]
  · funext i; rfl

private theorem isingMixed_canon_frame {p : Parameters} (hp : isingMixed p) :
    ∃ (O : Matrix (Fin 3) (Fin 3) ℝ) (c a d : ℝ),
      O.transpose * O = 1 ∧ O.col 1 = crossProduct (O.col 2) (O.col 0) ∧
      c ≠ 0 ∧ a ≠ 0 ∧ d ≠ 0 ∧ coordinates p O = canonParam c a d := by
  obtain ⟨denom, β, v, w, hden, hβ, vv, ww, orth, hJ, hb⟩ := isingMixed_decompose hp
  have hv_ne : v ≠ 0 := fun h => by simp [h] at vv
  have hw_ne : w ≠ 0 := fun h => by simp [h] at ww
  obtain ⟨x, rv, hrv, hvx, xx⟩ := unit_direction v hv_ne
  obtain ⟨z, rw_, hrw, hwz, zz⟩ := unit_direction w hw_ne
  have xz : x ⬝ᵥ z = 0 := by
    rw [hvx, hwz, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at orth
    exact (mul_eq_zero.mp ((mul_eq_zero.mp orth).resolve_left hrv.ne')).resolve_left hrw.ne'
  let O := frameMatrix x z
  obtain ⟨horth, horient⟩ := oriented_frame_of_unit_pair xx zz xz
  have dots (i j : Fin 3) : O.col i ⬝ᵥ O.col j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) horth
  have hcol0 : O.col 0 = x := by funext k; rfl
  have hcol2 : O.col 2 = z := by funext k; rfl
  let c : ℝ := rv ^ 2 / denom
  let a : ℝ := β * rv
  refine ⟨O, c, a, rw_, horth, horient, div_ne_zero (pow_ne_zero 2 hrv.ne') hden,
    mul_ne_zero hβ hrv.ne', hrw.ne', ?_⟩
  unfold coordinates canonParam
  congr 1
  · ext i j
    have hentry : (O.transpose * p.J * O) i j = O.col i ⬝ᵥ p.J.mulVec (O.col j) := by
      rw [Matrix.mul_assoc]; rfl
    rw [hentry]
    have hmul (u : Fin 3 → ℝ) : p.J.mulVec u = ((v ⬝ᵥ u) / denom) • v := by
      funext k
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, hJ]
      ring
    rw [hmul, dotProduct_smul, smul_eq_mul, hvx, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul]
    have di : O.col i ⬝ᵥ x = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 := by
      simpa [hcol0] using dots i 0
    have dj : x ⬝ᵥ O.col j = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 j := by
      simpa [hcol0] using dots 0 j
    rw [di, dj]
    fin_cases i <;> fin_cases j <;> simp [c, Matrix.diagonal, Matrix.one_apply, sq]; ring
  · funext i
    change O.col i ⬝ᵥ p.b = ![a, 0, rw_] i
    have hbv : p.b = (β * rv) • x + rw_ • z := by
      funext k
      simp only [hb, hvx, hwz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hbv, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have di0 : O.col i ⬝ᵥ x = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 := by
      simpa [hcol0] using dots i 0
    have di2 : O.col i ⬝ᵥ z = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 := by
      simpa [hcol2] using dots i 2
    rw [di0, di2]
    fin_cases i <;> simp [a, Matrix.one_apply]

/-! ### Main exclusion theorem -/

private noncomputable def isingMixedWitness : Parameters :=
  ⟨Matrix.diagonal ![1, 0, 0], ![1, 0, 1]⟩

private theorem isingMixedWitness_mem : isingMixed isingMixedWitness := by
  have hsym : symmetricExchange isingMixedWitness := by
    change isingMixedWitness.J.IsSymm
    ext i j; fin_cases i <;> fin_cases j <;> simp [isingMixedWitness]
  have hrank : isingMixedWitness.J.rank = 1 := by
    have hset : (Finset.univ.filter fun i : Fin 3 => ![(1 : ℝ), 0, 0] i ≠ 0) = {0} := by
      ext i; fin_cases i <;> simp
    rw [show isingMixedWitness.J = Matrix.diagonal ![(1 : ℝ), 0, 0] from rfl,
      Matrix.rank_diagonal, Fintype.card_subtype, hset]
    decide
  refine ⟨hsym, hrank, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    have h2 := congrFun hv 2
    simp [isingMixedWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h2
  · intro hperp
    have h0 := hperp ![1, 0, 0]
    simp [isingMixedWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0

/-- The periodic mixed-field Ising subdomain fails `ParametrizedReshetikhinCondition`. -/
public theorem periodicIsingMixed :
    Tasks.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition.periodic.isingMixed where
  nonempty := ⟨isingMixedWitness, isingMixedWitness_mem⟩
  applicable p _ :=
    ⟨le_rfl, fun M => ⟨max 2 M, le_max_left 2 M, le_max_right 2 M⟩,
      fieldBondDensity p, fieldBondDensity_isBondDensity p⟩
  satisfies p hp := by
    obtain ⟨O, c, a, d, orth, orient, hc, ha, hd, hcoord⟩ := isingMixed_canon_frame hp
    obtain ⟨S, T, inv, hham⟩ := hamiltonian_in_frame p O orth orient
    rintro ⟨ε, hε, h, hsmooth, _, hbond, hloc⟩
    let g : ℝ → Op (Fin 2) (Fin 2) := fun t => conj S T (h t)
    have hgsmooth : ContDiffOn ℝ ∞ g (Set.Ioo (-ε) ε) :=
      (conjCLM S T).contDiff.comp_contDiffOn hsmooth
    have h0mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε, hε⟩
    have hderiv_g (t : ℝ) (ht : t ∈ Set.Ioo (-ε) ε) : deriv g t = conj S T (deriv h t) := by
      have hdiff : DifferentiableAt ℝ h t :=
        (hsmooth.differentiableOn (by simp) t ht).differentiableAt
          (IsOpen.mem_nhds isOpen_Ioo ht)
      exact ((conjCLM S T).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv
    have hgloc (t : ℝ) (ht : t ∈ Set.Ioo (-ε) ε) : ∃ K, LocalIdentity (g t) (deriv g t) K := by
      obtain ⟨K, hK⟩ := hloc t ht
      refine ⟨conj S T K, ?_⟩
      rw [hderiv_g t ht]
      exact conj_localIdentity inv hK
    have hg0_gen : Chain.translationSum .periodic (by decide : 2 ≤ 3) (g 0) =
        hamiltonian .periodic (canonParam c a d) 3 := by
      let h0 : Op (Fin 2) (Fin 2) := h 0
      have h3 : Chain.translationSum .periodic (by decide : 2 ≤ 3) h0 = hamiltonian .periodic p 3 :=
        hbond.2 3 (show 3 ∈ (periodic.family p).sizes from by change 2 ≤ 3; decide) (by decide)
      have hconj3 : conj S T (Chain.translationSum .periodic (by decide : 2 ≤ 3) h0) =
          conj S T (hamiltonian .periodic p 3) := congrArg (conj S T) h3
      rw [hham .periodic 3, hcoord] at hconj3
      rw [← hconj3]
      unfold Chain.translationSum
      rw [conj_sum]
      exact Finset.sum_congr rfl fun j _ => (conj_embed inv _ _).symm
    obtain ⟨mx, my, mz, α, hg0⟩ := canon_bondDensity_form hg0_gen
    have hg1 : HasDerivAt g (deriv g 0) 0 :=
      ((hgsmooth.differentiableOn (by simp) 0 h0mem).differentiableAt
        (IsOpen.mem_nhds isOpen_Ioo h0mem)).hasDerivAt
    have hdg_smooth : ContDiffOn ℝ 1 (deriv g) (Set.Ioo (-ε) ε) :=
      ContDiffOn.deriv_of_isOpen hgsmooth isOpen_Ioo (by simp)
    have hg2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
      ((hdg_smooth.differentiableOn (by simp) 0 h0mem).differentiableAt
        (IsOpen.mem_nhds isOpen_Ioo h0mem)).hasDerivAt
    let Tf := opTf (c : ℂ) (a : ℂ) (d : ℂ)
    let Sf := opSf (c : ℂ) (a : ℂ) (d : ℂ) mx my mz
    let phiTf : ℝ → ℂ := fun t =>
      (Tf * (⁅leftBond (g t) + rightBond (g t), ⁅leftBond (g t), rightBond (g t)⁆⁆ +
        Complex.I • (⁅leftBond (g t), leftBond (deriv g t)⁆ +
          ⁅leftBond (g t), rightBond (deriv g t)⁆ +
          ⁅rightBond (g t), leftBond (deriv g t)⁆))).trace
    have hphiTf_zero : ∀ t ∈ Set.Ioo (-ε) ε, phiTf t = 0 := fun t ht => by
      obtain ⟨K, hK⟩ := hgloc t ht
      change (Tf * _).trace = 0
      rw [hK]
      exact trace_opTf_diff (c : ℂ) (a : ℂ) (d : ℂ) K
    have hphiTf_deriv : HasDerivAt phiTf
        (Tf * (derivDcOp (g 0) (deriv g 0) + linOp (g 0) (deriv (deriv g) 0))).trace 0 :=
      hasDerivAt_trace_lhs Tf hg1 hg2
    have hphiTf_deriv_zero :
        (Tf * (derivDcOp (g 0) (deriv g 0) + linOp (g 0) (deriv (deriv g) 0))).trace = 0 := by
      have hev : phiTf =ᶠ[nhds 0] fun _ => (0 : ℂ) :=
        Filter.eventuallyEq_of_mem (IsOpen.mem_nhds isOpen_Ioo h0mem) hphiTf_zero
      have h0d : deriv phiTf 0 = 0 := by rw [hev.deriv_eq, deriv_const]
      rw [← hphiTf_deriv.deriv, h0d]
    have hphiSf_zero : (Sf * (dcOp (g 0) + linOp (g 0) (deriv g 0))).trace = 0 := by
      obtain ⟨K, hK⟩ := hgloc 0 h0mem
      rw [show dcOp (g 0) + linOp (g 0) (deriv g 0) = rightBond K - leftBond K from hK]
      exact trace_opSf_diff (c : ℂ) (a : ℂ) (d : ℂ) mx my mz K
    rw [hg0, mul_add, Matrix.trace_add,
      trace_opTf_linOp (c : ℂ) (a : ℂ) (d : ℂ) mx my mz α, add_zero,
      trace_opTf_derivDc_eq_opSf_linOp (c : ℂ) (a : ℂ) (d : ℂ) mx my mz α] at hphiTf_deriv_zero
    rw [hg0, mul_add, Matrix.trace_add, hphiTf_deriv_zero, add_zero,
      trace_opSf_dcOp (c : ℂ) (a : ℂ) (d : ℂ) mx my mz α] at hphiSf_zero
    have hne : (192 : ℂ) * (c : ℂ) ^ 2 * (a : ℂ) * (d : ℂ) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc)))
        (Complex.ofReal_ne_zero.mpr ha))
        (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hd))
    exact hne hphiSf_zero

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ParametrizedReshetikhinCondition
