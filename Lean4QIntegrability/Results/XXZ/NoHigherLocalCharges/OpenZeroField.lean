module

public import Lean4QIntegrability.Tasks.XXZ.NoHigherLocalCharges
import Lean4QIntegrability.Criteria.NoHigherLocalCharges.Examples
import Lean4QIntegrability.Models.XXZ.Lemmas
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Density
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The zero-field open free-end XXZ chain fails `NoHigherLocalCharges` at every real
anisotropy `Δ`.

For every chain length `N ≥ 4`, the Grabowski–Mathieu even charge of range four

`Q_N(Δ) = ∑_{j=0}^{N-4} [h_j, [h_{j+1}, h_{j+2}]] + ∑_{j=0}^{N-3} u_j + ∑_{j=0}^{N-2} v_j`
`         - K_0 - K_{N-2}`

commutes with the open-chain Hamiltonian `H_N = ∑_{j=0}^{N-2} h_j`, where
* `h_j = X_j X_{j+1} + Y_j Y_{j+1} + Δ Z_j Z_{j+1}`,
* `K_j = 4 (1 + Δ²) (X_j X_{j+1} + Y_j Y_{j+1}) + 8 Δ Z_j Z_{j+1}` is the Reshetikhin witness,
* `u_j = -4 Δ (X_j I_{j+1} X_{j+2} + Y_j I_{j+1} Y_{j+2} + Z_j I_{j+1} Z_{j+2})`, and
* `v_j = 4 Δ (1 - Δ²) Z_j Z_{j+1}`.

Conservation follows from four local identities (2-, 3-, 4-, and 5-site) that telescope all
interior `[h_j, K_{j+1}]` and `[h_{j+1}, K_j]` terms down to `[h_1, K_0] + [h_{N-3}, K_{N-2}]`,
cancelling `-[H_N, K_0 + K_{N-2}]`. Moreover `Q_N(Δ)` has `X_0 Z_1 Z_2 X_3` coefficient `4 ≠ 0`
independent of `Δ`, so `Q_N(Δ) ∈ rangeLE .openFree N 4 \ rangeLE .openFree N 2`, while the
interaction range of `H_N` is `2`. -/

namespace Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges

open Lean4QIntegrability.XXZ
open ZeroField (bondPair density witness word word_mul leftBond_add leftBond_smul rightBond_add
  rightBond_smul leftBond_bondPair rightBond_bondPair leftBond_density rightBond_density
  density_localIdentity embed_shift_word embed_bondPair)
open ReshetikhinCondition (leftBond rightBond LocalIdentity)

/-! ### Associative-algebra commutator and Pauli-coefficient helpers -/

private theorem op_add_lie {n : Type*} [Fintype n] (A B C : Matrix n n ℂ) :
    ⁅A + B, C⁆ = ⁅A, C⁆ + ⁅B, C⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]; abel

private theorem op_lie_add {n : Type*} [Fintype n] (A B C : Matrix n n ℂ) :
    ⁅A, B + C⁆ = ⁅A, B⁆ + ⁅A, C⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]; abel

private theorem op_sub_lie {n : Type*} [Fintype n] (A B C : Matrix n n ℂ) :
    ⁅A - B, C⁆ = ⁅A, C⁆ - ⁅B, C⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub]; abel

private theorem op_lie_sub {n : Type*} [Fintype n] (A B C : Matrix n n ℂ) :
    ⁅A, B - C⁆ = ⁅A, B⁆ - ⁅A, C⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub]; abel

private theorem op_neg_lie {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    ⁅-A, B⁆ = -⁅A, B⁆ := by
  simp only [Ring.lie_def, neg_mul, mul_neg]; abel

private theorem op_lie_neg {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    ⁅A, -B⁆ = -⁅A, B⁆ := by
  simp only [Ring.lie_def, neg_mul, mul_neg]; abel

private theorem op_smul_lie {n : Type*} [Fintype n] (r : ℂ) (A B : Matrix n n ℂ) :
    ⁅r • A, B⁆ = r • ⁅A, B⁆ := by
  simp only [Ring.lie_def, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

private theorem op_lie_smul {n : Type*} [Fintype n] (r : ℂ) (A B : Matrix n n ℂ) :
    ⁅A, r • B⁆ = r • ⁅A, B⁆ := by
  simp only [Ring.lie_def, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

private theorem op_zero_lie {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    ⁅(0 : Matrix n n ℂ), A⁆ = 0 := by
  simp [Ring.lie_def]

private theorem op_lie_zero {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    ⁅A, (0 : Matrix n n ℂ)⁆ = 0 := by
  simp [Ring.lie_def]

private theorem op_lie_skew {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    -⁅B, A⁆ = ⁅A, B⁆ := by
  simp only [Ring.lie_def]; abel

private theorem op_lie_lie {n : Type*} [Fintype n] (A B C : Matrix n n ℂ) :
    ⁅A, ⁅B, C⁆⁆ = ⁅⁅A, B⁆, C⁆ + ⁅B, ⁅A, C⁆⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, Matrix.mul_assoc]; abel

private theorem op_sum_lie {α n : Type*} [Fintype n]
    (s : Finset α) (f : α → Matrix n n ℂ) (B : Matrix n n ℂ) :
    ⁅∑ i ∈ s, f i, B⁆ = ∑ i ∈ s, ⁅f i, B⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private theorem op_lie_sum {α n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (s : Finset α) (f : α → Matrix n n ℂ) :
    ⁅A, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅A, f i⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private theorem coeff_sub {N : ℕ} (w : PauliWord N) (A B : Op (Fin 2) (Fin N)) :
    w.coeff (A - B) = w.coeff A - w.coeff B := by
  have h := w.coeff_add (A - B) B
  rw [sub_add_cancel] at h
  linear_combination -h

private theorem coeff_sum {α : Type*} {N : ℕ} (w : PauliWord N)
    (s : Finset α) (f : α → Op (Fin 2) (Fin N)) :
    w.coeff (∑ i ∈ s, f i) = ∑ i ∈ s, w.coeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, PauliWord.coeff_add, ih, Finset.sum_insert ha]


/-! ### Four-site Pauli strings and local densities -/

private abbrev w4 (a b c d : Pauli) : Op (Fin 2) (Fin 4) :=
  PauliWord.matrix ![a, b, c, d]

private theorem w4_mul (a b c d a' b' c' d' : Pauli) :
    w4 a b c d * w4 a' b' c' d' =
      (a.phase a' * b.phase b' * c.phase c' * d.phase d') •
        w4 (a.combine a') (b.combine b') (c.combine c') (d.combine d') := by
  have combined : PauliWord.combine ![a, b, c, d] ![a', b', c', d'] =
      ![a.combine a', b.combine b', c.combine c', d.combine d'] := by
    funext i; fin_cases i <;> rfl
  have phases : PauliWord.phase ![a, b, c, d] ![a', b', c', d'] =
      a.phase a' * b.phase b' * c.phase c' * d.phase d' := by
    simp [PauliWord.phase, Fin.prod_univ_four]
  rw [w4, w4, PauliWord.matrix_mul, combined, phases, w4]

private noncomputable def e4 (s : Fin 4) (A : Op (Fin 2) (Fin 2)) : Op (Fin 2) (Fin 4) :=
  Op.embed (Chain.shift s (by decide : 2 ≤ 4)) A

private noncomputable def e4_3 (s : Fin 4) (A : Op (Fin 2) (Fin 3)) : Op (Fin 2) (Fin 4) :=
  Op.embed (Chain.shift s (by decide : 3 ≤ 4)) A

private theorem e4_bondPair_0 (a : Pauli) : e4 0 (bondPair a) = w4 a a .I .I := by
  refine PauliWord.embed_matrix _ (fun _ => a) ![a, a, .I, .I] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · exact absurd ⟨0, rfl⟩ hi
    · exact absurd ⟨1, rfl⟩ hi
    · rfl
    · rfl

private theorem e4_bondPair_1 (a : Pauli) : e4 1 (bondPair a) = w4 .I a a .I := by
  refine PauliWord.embed_matrix _ (fun _ => a) ![.I, a, a, .I] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · rfl
    · exact absurd ⟨0, rfl⟩ hi
    · exact absurd ⟨1, rfl⟩ hi
    · rfl

private theorem e4_bondPair_2 (a : Pauli) : e4 2 (bondPair a) = w4 .I .I a a := by
  refine PauliWord.embed_matrix _ (fun _ => a) ![.I, .I, a, a] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · rfl
    · rfl
    · exact absurd ⟨0, rfl⟩ hi
    · exact absurd ⟨1, rfl⟩ hi

private theorem e4_3_word_0 (a b c : Pauli) : e4_3 0 (word a b c) = w4 a b c .I := by
  refine PauliWord.embed_matrix _ ![a, b, c] ![a, b, c, .I] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · exact absurd ⟨0, rfl⟩ hi
    · exact absurd ⟨1, rfl⟩ hi
    · exact absurd ⟨2, rfl⟩ hi
    · rfl

private theorem e4_3_word_1 (a b c : Pauli) : e4_3 1 (word a b c) = w4 .I a b c := by
  refine PauliWord.embed_matrix _ ![a, b, c] ![.I, a, b, c] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · rfl
    · exact absurd ⟨0, rfl⟩ hi
    · exact absurd ⟨1, rfl⟩ hi
    · exact absurd ⟨2, rfl⟩ hi

private theorem e4_add (s : Fin 4) (A B : Op (Fin 2) (Fin 2)) :
    e4 s (A + B) = e4 s A + e4 s B := Op.embed_add _ A B

private theorem e4_smul (s : Fin 4) (r : ℂ) (A : Op (Fin 2) (Fin 2)) :
    e4 s (r • A) = r • e4 s A := Op.embed_smul _ r A

private theorem e4_3_add (s : Fin 4) (A B : Op (Fin 2) (Fin 3)) :
    e4_3 s (A + B) = e4_3 s A + e4_3 s B := Op.embed_add _ A B

private theorem e4_3_smul (s : Fin 4) (r : ℂ) (A : Op (Fin 2) (Fin 3)) :
    e4_3 s (r • A) = r • e4_3 s A := Op.embed_smul _ r A

private theorem e4_density_0 (Δ : ℝ) :
    e4 0 (density Δ) = w4 .X .X .I .I + w4 .Y .Y .I .I + (Δ : ℂ) • w4 .Z .Z .I .I := by
  simp only [density, e4_add, e4_smul, e4_bondPair_0]

private theorem e4_density_1 (Δ : ℝ) :
    e4 1 (density Δ) = w4 .I .X .X .I + w4 .I .Y .Y .I + (Δ : ℂ) • w4 .I .Z .Z .I := by
  simp only [density, e4_add, e4_smul, e4_bondPair_1]

private theorem e4_density_2 (Δ : ℝ) :
    e4 2 (density Δ) = w4 .I .I .X .X + w4 .I .I .Y .Y + (Δ : ℂ) • w4 .I .I .Z .Z := by
  simp only [density, e4_add, e4_smul, e4_bondPair_2]

private noncomputable def vDensity (Δ : ℝ) : Op (Fin 2) (Fin 2) :=
  (4 * (Δ : ℂ) * (1 - (Δ : ℂ) ^ 2)) • bondPair .Z

private noncomputable def uDensity (Δ : ℝ) : Op (Fin 2) (Fin 3) :=
  (-4 * (Δ : ℂ)) • (word .X .I .X + word .Y .I .Y + word .Z .I .Z)

private noncomputable def tDensity (Δ : ℝ) : Op (Fin 2) (Fin 4) :=
  ⁅e4 0 (density Δ), ⁅e4 1 (density Δ), e4 2 (density Δ)⁆⁆

/-! ### Local identities on 2, 3, and 4 sites -/

private theorem bondPair_comm (a b : Pauli) : ⁅bondPair a, bondPair b⁆ = 0 := by
  have hmul (x y : Pauli) :
      bondPair x * bondPair y = (x.phase y * x.phase y) • bondPair (x.combine y) := by
    have hc : PauliWord.combine (fun _ : Fin 2 => x) (fun _ : Fin 2 => y) =
        fun _ : Fin 2 => x.combine y := by funext i; rfl
    have hp : PauliWord.phase (fun _ : Fin 2 => x) (fun _ : Fin 2 => y) =
        x.phase y * x.phase y := by simp [PauliWord.phase, sq]
    rw [bondPair, bondPair, PauliWord.matrix_mul, hc, hp, bondPair]
  rw [Ring.lie_def, hmul, hmul]
  cases a <;> cases b <;> simp [Pauli.phase, Pauli.combine]

private theorem local2_v (Δ : ℝ) : ⁅density Δ, vDensity Δ⁆ = 0 := by
  simp only [density, vDensity, op_add_lie, op_smul_lie, op_lie_smul, bondPair_comm, smul_zero, add_zero]

private theorem local2_K (Δ : ℝ) : ⁅density Δ, witness Δ⁆ = 0 := by
  simp only [density, witness, op_add_lie, op_lie_add, op_smul_lie, op_lie_smul, bondPair_comm, smul_zero,
    add_zero]

/-- Three-site local identity:
`[h_0 + h_1, u_0] + [h_0, v_1] + [h_1, v_0] = [h_1, K_0] + [h_0, K_1]`. -/
private theorem local3 (Δ : ℝ) :
    ⁅leftBond (density Δ) + rightBond (density Δ), uDensity Δ⁆ +
      ⁅leftBond (density Δ), rightBond (vDensity Δ)⁆ +
      ⁅rightBond (density Δ), leftBond (vDensity Δ)⁆ =
    ⁅rightBond (density Δ), leftBond (witness Δ)⁆ +
      ⁅leftBond (density Δ), rightBond (witness Δ)⁆ := by
  have hvL : leftBond (vDensity Δ) = (4 * (Δ : ℂ) * (1 - (Δ : ℂ) ^ 2)) • word .Z .Z .I := by
    simp only [vDensity, leftBond_smul, leftBond_bondPair]
  have hvR : rightBond (vDensity Δ) = (4 * (Δ : ℂ) * (1 - (Δ : ℂ) ^ 2)) • word .I .Z .Z := by
    simp only [vDensity, rightBond_smul, rightBond_bondPair]
  have hKL : leftBond (witness Δ) =
      (4 * (1 + (Δ : ℂ) ^ 2)) • (word .X .X .I + word .Y .Y .I) +
        (8 * (Δ : ℂ)) • word .Z .Z .I := by
    simp only [witness, leftBond_add, leftBond_smul, leftBond_bondPair]
  have hKR : rightBond (witness Δ) =
      (4 * (1 + (Δ : ℂ) ^ 2)) • (word .I .X .X + word .I .Y .Y) +
        (8 * (Δ : ℂ)) • word .I .Z .Z := by
    simp only [witness, rightBond_add, rightBond_smul, rightBond_bondPair]
  rw [leftBond_density, rightBond_density, uDensity, hvL, hvR, hKL, hKR]
  simp only [Ring.lie_def, mul_add, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    word_mul, Pauli.phase, Pauli.combine]
  match_scalars <;> ring

/-- Explicit 12-term Pauli expansion of `tDensity Δ = [h_0, [h_1, h_2]]`. -/
private theorem tDensity_eq (Δ : ℝ) :
    tDensity Δ =
      (4 : ℂ) • (w4 .X .Z .Z .X + w4 .Y .Z .Z .Y) +
      (4 * (Δ : ℂ)) • (w4 .X .Y .Y .X + w4 .Y .X .X .Y -
        w4 .X .Y .X .Y - w4 .Y .X .Y .X -
        w4 .X .Z .X .Z - w4 .Y .Z .Y .Z -
        w4 .Z .X .Z .X - w4 .Z .Y .Z .Y) +
      (4 * (Δ : ℂ) ^ 2) • (w4 .Z .X .X .Z + w4 .Z .Y .Y .Z) := by
  have h12 : ⁅e4 1 (density Δ), e4 2 (density Δ)⁆ =
      (2 * Complex.I) • (w4 .I .X .Z .Y - w4 .I .Y .Z .X +
        (Δ : ℂ) • (w4 .I .Y .X .Z - w4 .I .X .Y .Z + w4 .I .Z .Y .X - w4 .I .Z .X .Y)) := by
    rw [e4_density_1, e4_density_2]
    simp only [Ring.lie_def, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, w4_mul,
      Pauli.phase, Pauli.combine]
    module
  rw [tDensity, h12, e4_density_0]
  simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    w4_mul, Pauli.phase, Pauli.combine]
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- Middle-bond commutator `[h_1, t_0] = [h_0, u_1] + [h_2, u_0]` on four sites. -/
private theorem local4_middle (Δ : ℝ) :
    ⁅e4 1 (density Δ), tDensity Δ⁆ =
      ⁅e4 0 (density Δ), e4_3 1 (uDensity Δ)⁆ + ⁅e4 2 (density Δ), e4_3 0 (uDensity Δ)⁆ := by
  have hu0 : e4_3 0 (uDensity Δ) =
      (-4 * (Δ : ℂ)) • (w4 .X .I .X .I + w4 .Y .I .Y .I + w4 .Z .I .Z .I) := by
    simp only [uDensity, e4_3_smul, e4_3_add, e4_3_word_0]
  have hu1 : e4_3 1 (uDensity Δ) =
      (-4 * (Δ : ℂ)) • (w4 .I .X .I .X + w4 .I .Y .I .Y + w4 .I .Z .I .Z) := by
    simp only [uDensity, e4_3_smul, e4_3_add, e4_3_word_1]
  rw [tDensity_eq, e4_density_0, e4_density_1, e4_density_2, hu0, hu1]
  simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    w4_mul, Pauli.phase, Pauli.combine]
  match_scalars <;> ring

/-! ### Embedding shifts and commutativity of disjoint supports -/

private theorem embed_embed_shift {l m N : ℕ} (hlm : l ≤ m) (hmN : m ≤ N)
    (j : Fin N) (s : Fin m) (hs : s.val + l ≤ m) (A : Op (Fin 2) (Fin l)) :
    Op.embed (Chain.shift j hmN) (Op.embed (Chain.shift s hlm) A) =
      Op.embed (Chain.shift (Chain.offset j s.val) (hlm.trans hmN)) A := by
  have heq : (Chain.shift s hlm).trans (Chain.shift j hmN) =
      Chain.shift (Chain.offset j s.val) (hlm.trans hmN) := by
    ext a
    have ha := a.isLt
    simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + a.val < m),
      Nat.add_assoc]
  rw [Op.embed_embed, heq]

private theorem embed_lie {m N : ℕ} (e : Fin m ↪ Fin N) (A B : Op (Fin 2) (Fin m)) :
    Op.embed e ⁅A, B⁆ = ⁅Op.embed e A, Op.embed e B⁆ := by
  simp only [Ring.lie_def, Op.embed_sub, Op.embed_mul]

/-- Operators embedded on disjoint open intervals commute. -/
private theorem lie_embed_disjoint {m₁ m₂ N : ℕ} {h₁ : m₁ ≤ N} {h₂ : m₂ ≤ N}
    {i j : Fin N} (hi : i.val + m₁ ≤ N) (hj : j.val + m₂ ≤ N)
    (hdisj : i.val + m₁ ≤ j.val ∨ j.val + m₂ ≤ i.val)
    (A : Op (Fin 2) (Fin m₁)) (B : Op (Fin 2) (Fin m₂)) :
    ⁅Op.embed (Chain.shift i h₁) A, Op.embed (Chain.shift j h₂) B⁆ = 0 := by
  have hmemA : A ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix m₁)) := by
    rw [PauliWord.span_all]; trivial
  have hmemB : B ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix m₂)) := by
    rw [PauliWord.span_all]; trivial
  induction hmemA using Submodule.span_induction with
  | zero => rw [Op.embed_zero, op_zero_lie]
  | add X Y _ _ hX hY => rw [Op.embed_add, op_add_lie, hX, hY, add_zero]
  | smul r X _ hX => rw [Op.embed_smul, op_smul_lie, hX, smul_zero]
  | mem X hX =>
    obtain ⟨u, rfl⟩ := hX
    induction hmemB using Submodule.span_induction with
    | zero => rw [Op.embed_zero, op_lie_zero]
    | add Y Z _ _ hY hZ => rw [Op.embed_add, op_lie_add, hY, hZ, add_zero]
    | smul r Y _ hY => rw [Op.embed_smul, op_lie_smul, hY, smul_zero]
    | mem Y hY =>
      obtain ⟨v, rfl⟩ := hY
      rw [embed_shift_word, embed_shift_word, Ring.lie_def, PauliWord.matrix_mul,
        PauliWord.matrix_mul]
      have hsite (k : Fin N) : placed i u k = .I ∨ placed j v k = .I := by
        rw [placed_on_interval i u hi, placed_on_interval j v hj]
        by_cases hk1 : i.val ≤ k.val ∧ k.val < i.val + m₁
        · right
          have hk2 : ¬ (j.val ≤ k.val ∧ k.val < j.val + m₂) := by omega
          exact dite_eq_right fun h => absurd h hk2
        · left
          exact dite_eq_right fun h => absurd h hk1
      have hcomb : (placed i u).combine (placed j v) = (placed j v).combine (placed i u) := by
        funext k
        simp only [PauliWord.combine]
        rcases hsite k with h | h <;> rw [h] <;> cases (placed j v k) <;> cases (placed i u k) <;> rfl
      have hph : (placed i u).phase (placed j v) = (placed j v).phase (placed i u) := by
        simp only [PauliWord.phase]
        refine Finset.prod_congr rfl fun k _ => ?_
        rcases hsite k with h | h <;> rw [h] <;> cases (placed j v k) <;> cases (placed i u k) <;> rfl
      rw [hcomb, hph, sub_self]

/-- Full four-site telescoping identity:
`[h_0 + h_1 + h_2, t_0] + [h_0, u_1] + [h_2, u_0] = -[h_0, K_1] - [h_2, K_1]`. -/
private theorem local4 (Δ : ℝ) :
    ⁅e4 0 (density Δ) + e4 1 (density Δ) + e4 2 (density Δ), tDensity Δ⁆ +
      ⁅e4 0 (density Δ), e4_3 1 (uDensity Δ)⁆ +
      ⁅e4 2 (density Δ), e4_3 0 (uDensity Δ)⁆ =
    -⁅e4 0 (density Δ), e4 1 (witness Δ)⁆ - ⁅e4 2 (density Δ), e4 1 (witness Δ)⁆ := by
  set h0 := e4 0 (density Δ)
  set h1 := e4 1 (density Δ)
  set h2 := e4 2 (density Δ)
  set K0 := e4 0 (witness Δ)
  set K1 := e4 1 (witness Δ)
  set K2 := e4 2 (witness Δ)
  have h02 : ⁅h0, h2⁆ = 0 :=
    lie_embed_disjoint (by decide) (by decide) (Or.inl (by decide)) _ _
  have h0K2 : ⁅h0, K2⁆ = 0 :=
    lie_embed_disjoint (by decide) (by decide) (Or.inl (by decide)) _ _
  have hK02 : ⁅K0, h2⁆ = 0 :=
    lie_embed_disjoint (by decide) (by decide) (Or.inl (by decide)) _ _
  have hresh01 : ⁅h0 + h1, ⁅h0, h1⁆⁆ = K1 - K0 := by
    have h := congrArg (Op.embed (Chain.shift (0 : Fin 4) (by decide : 3 ≤ 4)))
      (density_localIdentity Δ)
    simp only [Op.embed_sub, embed_lie, Op.embed_add, leftBond, rightBond,
      embed_embed_shift (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) (0 : Fin 4) 0 (by decide),
      embed_embed_shift (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) (0 : Fin 4) 1 (by decide)] at h
    exact h
  have hresh12 : ⁅h1 + h2, ⁅h1, h2⁆⁆ = K2 - K1 := by
    have h := congrArg (Op.embed (Chain.shift (1 : Fin 4) (by decide : 3 ≤ 4)))
      (density_localIdentity Δ)
    simp only [Op.embed_sub, embed_lie, Op.embed_add, leftBond, rightBond,
      embed_embed_shift (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) (1 : Fin 4) 0 (by decide),
      embed_embed_shift (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) (1 : Fin 4) 1 (by decide)] at h
    exact h
  -- Rewrite t0 = [h0, [h1, h2]] = [[h0, h1], h2]
  have ht_alt : tDensity Δ = ⁅⁅h0, h1⁆, h2⁆ := by
    change ⁅h0, ⁅h1, h2⁆⁆ = ⁅⁅h0, h1⁆, h2⁆
    have hj := op_lie_lie h0 h1 h2
    rw [h02, op_lie_zero, add_zero] at hj
    exact hj
  -- Equation 1: [h1 + h2, t0] = -[[h0, h1], [h1, h2]] - [h0, K1]
  have heq1 : ⁅h1 + h2, tDensity Δ⁆ = -⁅⁅h0, h1⁆, ⁅h1, h2⁆⁆ - ⁅h0, K1⁆ := by
    change ⁅h1 + h2, ⁅h0, ⁅h1, h2⁆⁆⁆ = _
    rw [op_lie_lie, hresh12, op_lie_sub, h0K2, zero_sub]
    have h12_0 : ⁅h1 + h2, h0⁆ = -⁅h0, h1⁆ := by
      rw [op_add_lie, ← op_lie_skew h2 h0, h02, neg_zero, add_zero, ← op_lie_skew h1 h0]
    rw [h12_0, op_neg_lie]
    abel
  -- Equation 2: [h0 + h1, t0] = [[h0, h1], [h1, h2]] - [h2, K1]
  have heq2 : ⁅h0 + h1, tDensity Δ⁆ = ⁅⁅h0, h1⁆, ⁅h1, h2⁆⁆ - ⁅h2, K1⁆ := by
    rw [ht_alt, op_lie_lie, hresh01, op_sub_lie, hK02, sub_zero]
    have h01_2 : ⁅h0 + h1, h2⁆ = ⁅h1, h2⁆ := by rw [op_add_lie, h02, zero_add]
    rw [h01_2, ← op_lie_skew K1 h2]
    abel
  -- Sum equations 1 and 2: [h0 + h1 + h2, t0] + [h1, t0] = -[h0, K1] - [h2, K1]
  have hsum : ⁅h0 + h1 + h2, tDensity Δ⁆ + ⁅h1, tDensity Δ⁆ = -⁅h0, K1⁆ - ⁅h2, K1⁆ := by
    calc
      ⁅h0 + h1 + h2, tDensity Δ⁆ + ⁅h1, tDensity Δ⁆
          = ⁅h0 + h1, tDensity Δ⁆ + ⁅h1 + h2, tDensity Δ⁆ := by
            simp only [op_add_lie]; abel
      _ = (⁅⁅h0, h1⁆, ⁅h1, h2⁆⁆ - ⁅h2, K1⁆) + (-⁅⁅h0, h1⁆, ⁅h1, h2⁆⁆ - ⁅h0, K1⁆) := by
            rw [heq2, heq1]
      _ = -⁅h0, K1⁆ - ⁅h2, K1⁆ := by abel
  rw [local4_middle Δ] at hsum
  simpa only [add_assoc] using hsum

/-! ### Open-chain Hamiltonian, charge, and conservation for `N ≥ 4` -/

private theorem hamiltonian_open_eq {p : XXZ.Parameters} (hp : XXZ.zeroField p) {N : ℕ}
    (h₂ : 2 ≤ N) :
    XXZ.hamiltonian .openFree p N = Chain.translationSum .openFree h₂ (density p.Δ) := by
  have field : ∀ N (j : Fin N), p.h N j = 0 := hp
  simp only [Chain.translationSum, density, Op.embed_add, Op.embed_smul, embed_bondPair]
  simp [XXZ.hamiltonian, field, Chain.productSum, Finset.sum_add_distrib, Finset.smul_sum]

private noncomputable def openCharge (Δ : ℝ) {N : ℕ} (h₄ : 4 ≤ N) : Op (Fin 2) (Fin N) :=
  Chain.translationSum .openFree h₄ (tDensity Δ) +
    Chain.translationSum .openFree (by omega : 3 ≤ N) (uDensity Δ) +
    Chain.translationSum .openFree (by omega : 2 ≤ N) (vDensity Δ) -
    Op.embed (Chain.shift ⟨0, by omega⟩ (by omega : 2 ≤ N)) (witness Δ) -
    Op.embed (Chain.shift ⟨N - 2, by omega⟩ (by omega : 2 ≤ N)) (witness Δ)

private theorem openCharge_mem_rangeLE (Δ : ℝ) {N : ℕ} (h₄ : 4 ≤ N) :
    openCharge Δ h₄ ∈ Chain.rangeLE (Fin 2) .openFree N 4 := by
  unfold openCharge
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_
  · exact Chain.translationSum_mem_rangeLE h₄ le_rfl _
  · exact Chain.translationSum_mem_rangeLE (by omega : 3 ≤ N) (by decide) _
  · exact Chain.translationSum_mem_rangeLE (by omega : 2 ≤ N) (by decide) _
  · exact Chain.embed_shift_mem_rangeLE (by omega : 2 ≤ N) (by decide)
      (by simp [Boundary.starts]; omega) _
  · exact Chain.embed_shift_mem_rangeLE (by omega : 2 ≤ N) (by decide)
      (by simp [Boundary.starts]; omega) _

/-- Rewrite an open-chain `translationSum` over `Boundary.starts .openFree N m` as a `Finset.range`
sum over `0 ≤ k < N + 1 - m`. -/
private theorem translationSum_openFree_eq_range {m N : ℕ} (hm : 1 ≤ m) (hN : m ≤ N)
    (A : Op (Fin 2) (Fin m)) :
    Chain.translationSum .openFree hN A =
      ∑ k ∈ Finset.range (N + 1 - m),
        if hk : k < N then Op.embed (Chain.shift ⟨k, hk⟩ hN) A else 0 := by
  unfold Chain.translationSum
  symm
  refine Finset.sum_nbij' (fun k => if hk : k < N then ⟨k, hk⟩ else ⟨0, by omega⟩)
    (fun j => j.val) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    have hkN : k < N := by omega
    simp [Boundary.starts, hkN]
    omega
  · intro j hj
    simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Finset.mem_range]; omega
  · intro k hk
    rw [Finset.mem_range] at hk
    have hkN : k < N := by omega
    simp [hkN]
  · intro j _
    simp [j.isLt]
  · intro k hk
    rw [Finset.mem_range] at hk
    have hkN : k < N := by omega
    simp [hkN]

/-- Conservation `[H_N, Q_N(Δ)] = 0` on every open free-end chain of length `N ≥ 4`. -/
private theorem commute_openCharge {N : ℕ} (h₄ : 4 ≤ N) (Δ : ℝ) :
    Commute (Chain.translationSum .openFree (by omega : 2 ≤ N) (density Δ))
      (openCharge Δ h₄) := by
  rw [commute_iff_eq]
  apply sub_eq_zero.mp
  change ⁅Chain.translationSum .openFree (by omega : 2 ≤ N) (density Δ), openCharge Δ h₄⁆ = 0
  have h₂ : 2 ≤ N := by omega
  have h₃ : 3 ≤ N := by omega
  -- Indexed local operators on `ℕ` (zero outside valid bounds)
  let hh : ℕ → Op (Fin 2) (Fin N) := fun k =>
    if hk : k + 2 ≤ N then Op.embed (Chain.shift ⟨k, by omega⟩ h₂) (density Δ) else 0
  let KK : ℕ → Op (Fin 2) (Fin N) := fun k =>
    if hk : k + 2 ≤ N then Op.embed (Chain.shift ⟨k, by omega⟩ h₂) (witness Δ) else 0
  let vv : ℕ → Op (Fin 2) (Fin N) := fun k =>
    if hk : k + 2 ≤ N then Op.embed (Chain.shift ⟨k, by omega⟩ h₂) (vDensity Δ) else 0
  let uu : ℕ → Op (Fin 2) (Fin N) := fun k =>
    if hk : k + 3 ≤ N then Op.embed (Chain.shift ⟨k, by omega⟩ h₃) (uDensity Δ) else 0
  let tt : ℕ → Op (Fin 2) (Fin N) := fun k =>
    if hk : k + 4 ≤ N then Op.embed (Chain.shift ⟨k, by omega⟩ h₄) (tDensity Δ) else 0
  -- Express H and the pieces of Q as range sums
  have hH : Chain.translationSum .openFree h₂ (density Δ) =
      ∑ i ∈ Finset.range (N - 1), hh i := by
    rw [translationSum_openFree_eq_range (by decide) h₂, show N + 1 - 2 = N - 1 by omega]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hi2 : i + 2 ≤ N := by omega
    have hiN : i < N := by omega
    simp [hh, hi2, hiN]
  have hT : Chain.translationSum .openFree h₄ (tDensity Δ) =
      ∑ j ∈ Finset.range (N - 3), tt j := by
    rw [translationSum_openFree_eq_range (by decide) h₄, show N + 1 - 4 = N - 3 by omega]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hj4 : j + 4 ≤ N := by omega
    have hjN : j < N := by omega
    simp [tt, hj4, hjN]
  have hU : Chain.translationSum .openFree h₃ (uDensity Δ) =
      ∑ j ∈ Finset.range (N - 2), uu j := by
    rw [translationSum_openFree_eq_range (by decide) h₃, show N + 1 - 3 = N - 2 by omega]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hj3 : j + 3 ≤ N := by omega
    have hjN : j < N := by omega
    simp [uu, hj3, hjN]
  have hV : Chain.translationSum .openFree h₂ (vDensity Δ) =
      ∑ j ∈ Finset.range (N - 1), vv j := by
    rw [translationSum_openFree_eq_range (by decide) h₂, show N + 1 - 2 = N - 1 by omega]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hj2 : j + 2 ≤ N := by omega
    have hjN : j < N := by omega
    simp [vv, hj2, hjN]
  have hK0 : Op.embed (Chain.shift ⟨0, by omega⟩ h₂) (witness Δ) = KK 0 := by
    simp [KK, show 0 + 2 ≤ N by omega]
  have hKN : Op.embed (Chain.shift ⟨N - 2, by omega⟩ h₂) (witness Δ) = KK (N - 2) := by
    simp [KK, show N - 2 + 2 ≤ N by omega]
  -- Helper lemmas for `hh`, `KK`, `vv`, `uu`, `tt`
  have hhh_disj {i j : ℕ} (hd : i + 2 ≤ j ∨ j + 2 ≤ i) : ⁅hh i, hh j⁆ = 0 := by
    by_cases hi : i + 2 ≤ N <;> by_cases hj : j + 2 ≤ N
    · simp only [hh, hi, hj, ↓reduceDIte]
      exact lie_embed_disjoint hi hj hd _ _
    · simp [hh, hj, op_lie_zero]
    · simp [hh, hi, op_zero_lie]
    · simp [hh, hi, op_zero_lie]
  have hhK_disj {i j : ℕ} (hd : i + 2 ≤ j ∨ j + 2 ≤ i) : ⁅hh i, KK j⁆ = 0 := by
    by_cases hi : i + 2 ≤ N <;> by_cases hj : j + 2 ≤ N
    · simp only [hh, KK, hi, hj, ↓reduceDIte]
      exact lie_embed_disjoint hi hj hd _ _
    · simp [KK, hj, op_lie_zero]
    · simp [hh, hi, op_zero_lie]
    · simp [hh, hi, op_zero_lie]
  have hhv_disj {i j : ℕ} (hd : i + 2 ≤ j ∨ j + 2 ≤ i) : ⁅hh i, vv j⁆ = 0 := by
    by_cases hi : i + 2 ≤ N <;> by_cases hj : j + 2 ≤ N
    · simp only [hh, vv, hi, hj, ↓reduceDIte]
      exact lie_embed_disjoint hi hj hd _ _
    · simp [vv, hj, op_lie_zero]
    · simp [hh, hi, op_zero_lie]
    · simp [hh, hi, op_zero_lie]
  have hhu_disj {i j : ℕ} (hd : i + 2 ≤ j ∨ j + 3 ≤ i) : ⁅hh i, uu j⁆ = 0 := by
    by_cases hi : i + 2 ≤ N <;> by_cases hj : j + 3 ≤ N
    · simp only [hh, uu, hi, hj, ↓reduceDIte]
      exact lie_embed_disjoint hi hj hd _ _
    · simp [uu, hj, op_lie_zero]
    · simp [hh, hi, op_zero_lie]
    · simp [hh, hi, op_zero_lie]
  have hht_disj {i j : ℕ} (hd : i + 2 ≤ j ∨ j + 4 ≤ i) : ⁅hh i, tt j⁆ = 0 := by
    by_cases hi : i + 2 ≤ N <;> by_cases hj : j + 4 ≤ N
    · simp only [hh, tt, hi, hj, ↓reduceDIte]
      exact lie_embed_disjoint hi hj hd _ _
    · simp [tt, hj, op_lie_zero]
    · simp [hh, hi, op_zero_lie]
    · simp [hh, hi, op_zero_lie]
  have hhv_self (i : ℕ) : ⁅hh i, vv i⁆ = 0 := by
    by_cases hi : i + 2 ≤ N
    · simp only [hh, vv, hi, ↓reduceDIte, ← embed_lie, local2_v, Op.embed_zero]
    · simp [hh, hi, op_zero_lie]
  have hhK_self (i : ℕ) : ⁅hh i, KK i⁆ = 0 := by
    by_cases hi : i + 2 ≤ N
    · simp only [hh, KK, hi, ↓reduceDIte, ← embed_lie, local2_K, Op.embed_zero]
    · simp [hh, hi, op_zero_lie]
  have ht_def {j : ℕ} (hj : j + 4 ≤ N) : tt j = ⁅hh j, ⁅hh (j + 1), hh (j + 2)⁆⁆ := by
    have h0 : j + 2 ≤ N := by omega
    have h1 : j + 1 + 2 ≤ N := by omega
    have h2 : j + 2 + 2 ≤ N := by omega
    simp only [tt, hh, hj, h0, h1, ↓reduceDIte, tDensity, embed_lie, e4]
    have hoff0 : Chain.offset (⟨j, by omega⟩ : Fin N) (0 : Fin 4).val = (⟨j, by omega⟩ : Fin N) := by
      apply Fin.ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : j < N)]
    have hoff1 : Chain.offset (⟨j, by omega⟩ : Fin N) (1 : Fin 4).val = (⟨j + 1, by omega⟩ : Fin N) := by
      apply Fin.ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : j + 1 < N)]
    have hoff2 : Chain.offset (⟨j, by omega⟩ : Fin N) (2 : Fin 4).val = (⟨j + 2, by omega⟩ : Fin N) := by
      apply Fin.ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : j + 2 < N)]
    rw [embed_embed_shift (by decide : 2 ≤ 4) h₄ (⟨j, by omega⟩ : Fin N) 0 (by decide),
      embed_embed_shift (by decide : 2 ≤ 4) h₄ (⟨j, by omega⟩ : Fin N) 1 (by decide),
      embed_embed_shift (by decide : 2 ≤ 4) h₄ (⟨j, by omega⟩ : Fin N) 2 (by decide),
      hoff0, hoff1, hoff2]
  -- 5-site Jacobi cancellation
  have h5 {j : ℕ} (hj : j + 5 ≤ N) : ⁅hh j, tt (j + 1)⁆ + ⁅hh (j + 3), tt j⁆ = 0 := by
    rw [ht_def (by omega : j + 1 + 4 ≤ N), ht_def (by omega : j + 4 ≤ N)]
    have h02 : ⁅hh j, hh (j + 2)⁆ = 0 := hhh_disj (Or.inl (by omega))
    have h03 : ⁅hh j, hh (j + 3)⁆ = 0 := hhh_disj (Or.inl (by omega))
    have h13 : ⁅hh (j + 1), hh (j + 3)⁆ = 0 := hhh_disj (Or.inl (by omega))
    have h30 : ⁅hh (j + 3), hh j⁆ = 0 := by rw [← op_lie_skew, h03, neg_zero]
    have h31 : ⁅hh (j + 3), hh (j + 1)⁆ = 0 := by rw [← op_lie_skew, h13, neg_zero]
    have h2 : ⁅hh (j + 3), ⁅hh (j + 1), hh (j + 2)⁆⁆ =
        -⁅hh (j + 1), ⁅hh (j + 2), hh (j + 3)⁆⁆ := by
      rw [op_lie_lie, h31, op_zero_lie, zero_add, ← op_lie_skew (hh (j + 3)) (hh (j + 2)),
        op_lie_neg]
    have h1 : ⁅hh (j + 3), ⁅hh j, ⁅hh (j + 1), hh (j + 2)⁆⁆⁆ =
        -⁅hh j, ⁅hh (j + 1), ⁅hh (j + 2), hh (j + 3)⁆⁆⁆ := by
      rw [op_lie_lie, h30, op_zero_lie, zero_add, h2, op_lie_neg]
    rw [show j + 1 + 1 = j + 2 by omega, show j + 1 + 2 = j + 3 by omega, h1, add_neg_cancel]
  -- Embedded 3-site identity
  have h3_emb {j : ℕ} (hj : j + 3 ≤ N) :
      ⁅hh j + hh (j + 1), uu j⁆ + ⁅hh j, vv (j + 1)⁆ + ⁅hh (j + 1), vv j⁆ =
        ⁅hh (j + 1), KK j⁆ + ⁅hh j, KK (j + 1)⁆ := by
    have h0 : j + 2 ≤ N := by omega
    have h1 : j + 1 + 2 ≤ N := by omega
    have hoff0 : Chain.offset (⟨j, by omega⟩ : Fin N) (0 : Fin 3).val = (⟨j, by omega⟩ : Fin N) := by
      apply Fin.ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : j < N)]
    have hoff1 : Chain.offset (⟨j, by omega⟩ : Fin N) (1 : Fin 3).val = (⟨j + 1, by omega⟩ : Fin N) := by
      apply Fin.ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : j + 1 < N)]
    have h := congrArg (Op.embed (Chain.shift (⟨j, by omega⟩ : Fin N) h₃)) (local3 Δ)
    simp only [Op.embed_add, embed_lie, leftBond, rightBond,
      embed_embed_shift (by decide : 2 ≤ 3) h₃ (⟨j, by omega⟩ : Fin N) 0 (by decide),
      embed_embed_shift (by decide : 2 ≤ 3) h₃ (⟨j, by omega⟩ : Fin N) 1 (by decide)] at h
    rw [hoff0, hoff1] at h
    simpa only [hh, KK, vv, uu, h0, h1, hj, ↓reduceDIte] using h
  -- Embedded 4-site identity
  have h4_emb {j : ℕ} (hj : j + 4 ≤ N) :
      ⁅hh j + hh (j + 1) + hh (j + 2), tt j⁆ + ⁅hh j, uu (j + 1)⁆ + ⁅hh (j + 2), uu j⁆ =
        -⁅hh j, KK (j + 1)⁆ - ⁅hh (j + 2), KK (j + 1)⁆ := by
    have h0 : j + 2 ≤ N := by omega
    have h1 : j + 1 + 2 ≤ N := by omega
    have h2 : j + 2 + 2 ≤ N := by omega
    have hu0 : j + 3 ≤ N := by omega
    have hu1 : j + 1 + 3 ≤ N := by omega
    have hoff0 : Chain.offset (⟨j, by omega⟩ : Fin N) (0 : Fin 4).val = (⟨j, by omega⟩ : Fin N) := by
      apply Fin.ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : j < N)]
    have hoff1 : Chain.offset (⟨j, by omega⟩ : Fin N) (1 : Fin 4).val = (⟨j + 1, by omega⟩ : Fin N) := by
      apply Fin.ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : j + 1 < N)]
    have hoff2 : Chain.offset (⟨j, by omega⟩ : Fin N) (2 : Fin 4).val = (⟨j + 2, by omega⟩ : Fin N) := by
      apply Fin.ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : j + 2 < N)]
    have h := congrArg (Op.embed (Chain.shift (⟨j, by omega⟩ : Fin N) h₄)) (local4 Δ)
    simp only [Op.embed_add, Op.embed_sub, Op.embed_neg, embed_lie, e4, e4_3,
      embed_embed_shift (by decide : 2 ≤ 4) h₄ (⟨j, by omega⟩ : Fin N) 0 (by decide),
      embed_embed_shift (by decide : 2 ≤ 4) h₄ (⟨j, by omega⟩ : Fin N) 1 (by decide),
      embed_embed_shift (by decide : 2 ≤ 4) h₄ (⟨j, by omega⟩ : Fin N) 2 (by decide),
      embed_embed_shift (by decide : 3 ≤ 4) h₄ (⟨j, by omega⟩ : Fin N) 0 (by decide),
      embed_embed_shift (by decide : 3 ≤ 4) h₄ (⟨j, by omega⟩ : Fin N) 1 (by decide)] at h
    rw [hoff0, hoff1, hoff2] at h
    simpa only [hh, KK, uu, tt, h0, h1, h2, hu0, hu1, hj, ↓reduceDIte] using h
  -- Evaluate [H, K_0] and [H, K_{N-2}]
  have hHK0 : ⁅∑ i ∈ Finset.range (N - 1), hh i, KK 0⁆ = ⁅hh 1, KK 0⁆ := by
    rw [op_sum_lie, Finset.sum_eq_single 1]
    · intro i _ hi
      by_cases hi0 : i = 0
      · subst hi0; exact hhK_self 0
      · exact hhK_disj (Or.inr (by omega))
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  have hHKN : ⁅∑ i ∈ Finset.range (N - 1), hh i, KK (N - 2)⁆ = ⁅hh (N - 3), KK (N - 2)⁆ := by
    rw [op_sum_lie, Finset.sum_eq_single (N - 3)]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      by_cases hiN : i = N - 2
      · subst hiN; exact hhK_self (N - 2)
      · exact hhK_disj (Or.inl (by omega))
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  -- Evaluate [H, ∑ v_j]
  have hHV : ⁅∑ i ∈ Finset.range (N - 1), hh i, ∑ j ∈ Finset.range (N - 1), vv j⁆ =
      ∑ j ∈ Finset.range (N - 2), (⁅hh j, vv (j + 1)⁆ + ⁅hh (j + 1), vv j⁆) := by
    rw [op_lie_sum]
    have heach (j : ℕ) (hj : j ∈ Finset.range (N - 1)) :
        ⁅∑ i ∈ Finset.range (N - 1), hh i, vv j⁆ =
          (if 0 < j then ⁅hh (j - 1), vv j⁆ else 0) +
          (if j + 1 < N - 1 then ⁅hh (j + 1), vv j⁆ else 0) := by
      rw [op_sum_lie]
      rw [Finset.mem_range] at hj
      have hsplit : ∑ i ∈ Finset.range (N - 1), ⁅hh i, vv j⁆ =
          (∑ i ∈ (Finset.range (N - 1)).filter (fun i => i + 1 = j ∨ i = j + 1), ⁅hh i, vv j⁆) +
          (∑ i ∈ (Finset.range (N - 1)).filter (fun i => ¬ (i + 1 = j ∨ i = j + 1)), ⁅hh i, vv j⁆) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit]
      have hzero : ∑ i ∈ (Finset.range (N - 1)).filter (fun i => ¬ (i + 1 = j ∨ i = j + 1)),
          ⁅hh i, vv j⁆ = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        by_cases hij : i = j
        · subst hij; exact hhv_self i
        · exact hhv_disj (by omega)
      rw [hzero, add_zero]
      have hfilt : (Finset.range (N - 1)).filter (fun i => i + 1 = j ∨ i = j + 1) =
          (if 0 < j then {j - 1} else ∅) ∪ (if j + 1 < N - 1 then {j + 1} else ∅) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
        split_ifs <;> simp <;> omega
      rw [hfilt, Finset.sum_union]
      · split_ifs <;> simp
      · split_ifs <;> simp
    rw [Finset.sum_congr rfl heach, Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.range (N - 1), (if 0 < j then ⁅hh (j - 1), vv j⁆ else 0) =
        ∑ j ∈ Finset.range (N - 2), ⁅hh j, vv (j + 1)⁆ := by
      rw [show N - 1 = (N - 2) + 1 by omega, Finset.sum_range_succ']
      simp
    have h2 : ∑ j ∈ Finset.range (N - 1), (if j + 1 < N - 1 then ⁅hh (j + 1), vv j⁆ else 0) =
        ∑ j ∈ Finset.range (N - 2), ⁅hh (j + 1), vv j⁆ := by
      rw [show N - 1 = (N - 2) + 1 by omega, Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [ite_eq_left (by omega)]
    rw [h1, h2, Finset.sum_add_distrib]
  -- Evaluate [H, ∑ u_j]
  have hHU : ⁅∑ i ∈ Finset.range (N - 1), hh i, ∑ j ∈ Finset.range (N - 2), uu j⁆ =
      (∑ j ∈ Finset.range (N - 2), ⁅hh j + hh (j + 1), uu j⁆) +
      (∑ j ∈ Finset.range (N - 3), (⁅hh j, uu (j + 1)⁆ + ⁅hh (j + 2), uu j⁆)) := by
    rw [op_lie_sum]
    have heach (j : ℕ) (hj : j ∈ Finset.range (N - 2)) :
        ⁅∑ i ∈ Finset.range (N - 1), hh i, uu j⁆ =
          ⁅hh j + hh (j + 1), uu j⁆ +
          (if 0 < j then ⁅hh (j - 1), uu j⁆ else 0) +
          (if j + 2 < N - 1 then ⁅hh (j + 2), uu j⁆ else 0) := by
      rw [op_sum_lie]
      rw [Finset.mem_range] at hj
      have hsplit : ∑ i ∈ Finset.range (N - 1), ⁅hh i, uu j⁆ =
          (∑ i ∈ (Finset.range (N - 1)).filter
            (fun i => i = j ∨ i = j + 1 ∨ i + 1 = j ∨ i = j + 2), ⁅hh i, uu j⁆) +
          (∑ i ∈ (Finset.range (N - 1)).filter
            (fun i => ¬ (i = j ∨ i = j + 1 ∨ i + 1 = j ∨ i = j + 2)), ⁅hh i, uu j⁆) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit]
      have hzero : ∑ i ∈ (Finset.range (N - 1)).filter
          (fun i => ¬ (i = j ∨ i = j + 1 ∨ i + 1 = j ∨ i = j + 2)), ⁅hh i, uu j⁆ = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        exact hhu_disj (by omega)
      rw [hzero, add_zero]
      have hfilt : (Finset.range (N - 1)).filter
          (fun i => i = j ∨ i = j + 1 ∨ i + 1 = j ∨ i = j + 2) =
          ({j, j + 1} ∪ (if 0 < j then {j - 1} else ∅)) ∪
            (if j + 2 < N - 1 then {j + 2} else ∅) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        split_ifs <;> simp <;> omega
      rw [hfilt, Finset.sum_union, Finset.sum_union, Finset.sum_pair (by omega : j ≠ j + 1),
        ← op_add_lie]
      · split_ifs <;> simp
      · split_ifs <;> simp
        omega
      · split_ifs <;> simp
        omega
    rw [Finset.sum_congr rfl heach, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.range (N - 2), (if 0 < j then ⁅hh (j - 1), uu j⁆ else 0) =
        ∑ j ∈ Finset.range (N - 3), ⁅hh j, uu (j + 1)⁆ := by
      rw [show N - 2 = (N - 3) + 1 by omega, Finset.sum_range_succ']
      simp
    have h2 : ∑ j ∈ Finset.range (N - 2), (if j + 2 < N - 1 then ⁅hh (j + 2), uu j⁆ else 0) =
        ∑ j ∈ Finset.range (N - 3), ⁅hh (j + 2), uu j⁆ := by
      rw [show N - 2 = (N - 3) + 1 by omega, Finset.sum_range_succ]
      simp only [show ¬ (N - 3 + 2 < N - 1) by omega, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [ite_eq_left (by omega)]
    rw [h1, h2, add_assoc, ← Finset.sum_add_distrib]
  -- Evaluate [H, ∑ t_j]
  have hHT : ⁅∑ i ∈ Finset.range (N - 1), hh i, ∑ j ∈ Finset.range (N - 3), tt j⁆ =
      ∑ j ∈ Finset.range (N - 3), ⁅hh j + hh (j + 1) + hh (j + 2), tt j⁆ := by
    rw [op_lie_sum]
    have heach (j : ℕ) (hj : j ∈ Finset.range (N - 3)) :
        ⁅∑ i ∈ Finset.range (N - 1), hh i, tt j⁆ =
          ⁅hh j + hh (j + 1) + hh (j + 2), tt j⁆ +
          (if 0 < j then ⁅hh (j - 1), tt j⁆ else 0) +
          (if j + 3 < N - 1 then ⁅hh (j + 3), tt j⁆ else 0) := by
      rw [op_sum_lie]
      rw [Finset.mem_range] at hj
      have hsplit : ∑ i ∈ Finset.range (N - 1), ⁅hh i, tt j⁆ =
          (∑ i ∈ (Finset.range (N - 1)).filter
            (fun i => i = j ∨ i = j + 1 ∨ i = j + 2 ∨ i + 1 = j ∨ i = j + 3), ⁅hh i, tt j⁆) +
          (∑ i ∈ (Finset.range (N - 1)).filter
            (fun i => ¬ (i = j ∨ i = j + 1 ∨ i = j + 2 ∨ i + 1 = j ∨ i = j + 3)), ⁅hh i, tt j⁆) :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      rw [hsplit]
      have hzero : ∑ i ∈ (Finset.range (N - 1)).filter
          (fun i => ¬ (i = j ∨ i = j + 1 ∨ i = j + 2 ∨ i + 1 = j ∨ i = j + 3)), ⁅hh i, tt j⁆ = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        exact hht_disj (by omega)
      rw [hzero, add_zero]
      have hfilt : (Finset.range (N - 1)).filter
          (fun i => i = j ∨ i = j + 1 ∨ i = j + 2 ∨ i + 1 = j ∨ i = j + 3) =
          (({j, j + 1, j + 2} : Finset ℕ) ∪ (if 0 < j then {j - 1} else ∅)) ∪
            (if j + 3 < N - 1 then {j + 3} else ∅) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        split_ifs <;> simp <;> omega
      rw [hfilt, Finset.sum_union, Finset.sum_union]
      · have h3sum : ∑ i ∈ ({j, j + 1, j + 2} : Finset ℕ), ⁅hh i, tt j⁆ =
            ⁅hh j + hh (j + 1) + hh (j + 2), tt j⁆ := by
          rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega : j + 1 ≠ j + 2)]
          simp only [op_add_lie]; abel
        rw [h3sum]
        split_ifs <;> simp
      · split_ifs <;> simp
        omega
      · split_ifs <;> simp
        omega
    rw [Finset.sum_congr rfl heach, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hcancel :
        (∑ j ∈ Finset.range (N - 3), if 0 < j then ⁅hh (j - 1), tt j⁆ else 0) +
        (∑ j ∈ Finset.range (N - 3), if j + 3 < N - 1 then ⁅hh (j + 3), tt j⁆ else 0) = 0 := by
      have h1 : ∑ j ∈ Finset.range (N - 3), (if 0 < j then ⁅hh (j - 1), tt j⁆ else 0) =
          ∑ j ∈ Finset.range (N - 4), ⁅hh j, tt (j + 1)⁆ := by
        rw [show N - 3 = (N - 4) + 1 by omega, Finset.sum_range_succ']
        simp
      have h2 : ∑ j ∈ Finset.range (N - 3), (if j + 3 < N - 1 then ⁅hh (j + 3), tt j⁆ else 0) =
          ∑ j ∈ Finset.range (N - 4), ⁅hh (j + 3), tt j⁆ := by
        rw [show N - 3 = (N - 4) + 1 by omega, Finset.sum_range_succ]
        simp only [show ¬ (N - 4 + 3 < N - 1) by omega, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [ite_eq_left (by omega)]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      exact h5 (by omega)
    rw [add_assoc, hcancel, add_zero]
  -- Assemble all pieces and telescope the `K` boundary terms!
  rw [openCharge, hH, hT, hU, hV, hK0, hKN]
  simp only [op_lie_sub, op_lie_add, hHT, hHU, hHV, hHK0, hHKN]
  have hS3 :
      (∑ j ∈ Finset.range (N - 2), ⁅hh j + hh (j + 1), uu j⁆) +
      (∑ j ∈ Finset.range (N - 2), (⁅hh j, vv (j + 1)⁆ + ⁅hh (j + 1), vv j⁆)) =
      (∑ j ∈ Finset.range (N - 2), ⁅hh (j + 1), KK j⁆) +
      (∑ j ∈ Finset.range (N - 2), ⁅hh j, KK (j + 1)⁆) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simpa only [add_assoc] using h3_emb (by omega : j + 3 ≤ N)
  have hS4 :
      (∑ j ∈ Finset.range (N - 3), ⁅hh j + hh (j + 1) + hh (j + 2), tt j⁆) +
      (∑ j ∈ Finset.range (N - 3), (⁅hh j, uu (j + 1)⁆ + ⁅hh (j + 2), uu j⁆)) =
      -(∑ j ∈ Finset.range (N - 3), ⁅hh j, KK (j + 1)⁆) -
      (∑ j ∈ Finset.range (N - 3), ⁅hh (j + 2), KK (j + 1)⁆) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simpa only [add_assoc, sub_eq_add_neg] using h4_emb (by omega : j + 4 ≤ N)
  have htel1 :
      (∑ j ∈ Finset.range (N - 2), ⁅hh j, KK (j + 1)⁆) -
      (∑ j ∈ Finset.range (N - 3), ⁅hh j, KK (j + 1)⁆) = ⁅hh (N - 3), KK (N - 2)⁆ := by
    rw [show N - 2 = (N - 3) + 1 by omega, Finset.sum_range_succ,
      show N - 3 + 1 = N - 2 by omega]
    abel
  have htel2 :
      (∑ j ∈ Finset.range (N - 2), ⁅hh (j + 1), KK j⁆) -
      (∑ j ∈ Finset.range (N - 3), ⁅hh (j + 2), KK (j + 1)⁆) = ⁅hh 1, KK 0⁆ := by
    rw [show N - 2 = (N - 3) + 1 by omega, Finset.sum_range_succ']
    simp only [Nat.zero_add]
    abel
  calc
    (∑ j ∈ Finset.range (N - 3), ⁅hh j + hh (j + 1) + hh (j + 2), tt j⁆) +
        ((∑ j ∈ Finset.range (N - 2), ⁅hh j + hh (j + 1), uu j⁆) +
          ∑ j ∈ Finset.range (N - 3), (⁅hh j, uu (j + 1)⁆ + ⁅hh (j + 2), uu j⁆)) +
        (∑ j ∈ Finset.range (N - 2), (⁅hh j, vv (j + 1)⁆ + ⁅hh (j + 1), vv j⁆)) -
        ⁅hh 1, KK 0⁆ - ⁅hh (N - 3), KK (N - 2)⁆
      = ((∑ j ∈ Finset.range (N - 3), ⁅hh j + hh (j + 1) + hh (j + 2), tt j⁆) +
          ∑ j ∈ Finset.range (N - 3), (⁅hh j, uu (j + 1)⁆ + ⁅hh (j + 2), uu j⁆)) +
        ((∑ j ∈ Finset.range (N - 2), ⁅hh j + hh (j + 1), uu j⁆) +
          ∑ j ∈ Finset.range (N - 2), (⁅hh j, vv (j + 1)⁆ + ⁅hh (j + 1), vv j⁆)) -
        ⁅hh 1, KK 0⁆ - ⁅hh (N - 3), KK (N - 2)⁆ := by abel
    _ = (-(∑ j ∈ Finset.range (N - 3), ⁅hh j, KK (j + 1)⁆) -
          ∑ j ∈ Finset.range (N - 3), ⁅hh (j + 2), KK (j + 1)⁆) +
        ((∑ j ∈ Finset.range (N - 2), ⁅hh (j + 1), KK j⁆) +
          ∑ j ∈ Finset.range (N - 2), ⁅hh j, KK (j + 1)⁆) -
        ⁅hh 1, KK 0⁆ - ⁅hh (N - 3), KK (N - 2)⁆ := by rw [hS4, hS3]
    _ = ((∑ j ∈ Finset.range (N - 2), ⁅hh j, KK (j + 1)⁆) -
          ∑ j ∈ Finset.range (N - 3), ⁅hh j, KK (j + 1)⁆) +
        ((∑ j ∈ Finset.range (N - 2), ⁅hh (j + 1), KK j⁆) -
          ∑ j ∈ Finset.range (N - 3), ⁅hh (j + 2), KK (j + 1)⁆) -
        ⁅hh 1, KK 0⁆ - ⁅hh (N - 3), KK (N - 2)⁆ := by abel
    _ = ⁅hh (N - 3), KK (N - 2)⁆ + ⁅hh 1, KK 0⁆ - ⁅hh 1, KK 0⁆ - ⁅hh (N - 3), KK (N - 2)⁆ := by
        rw [htel1, htel2]
    _ = 0 := by abel

/-! ### Pauli lower bounds for interaction range `2` and charge range `> 2` -/

/-- A Pauli word with at least `k + 1` active sites cannot lie within a cyclic interval of length `k`. -/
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

/-- The open-interval word `X_0 Z_1 Z_2 X_3` on `N ≥ 4` sites does not fit in any cyclic
interval of length `2`. -/
private theorem target4_not_within_two {N : ℕ} (h₄ : 4 ≤ N) :
    ¬ (placed (⟨0, by omega⟩ : Fin N) ![Pauli.X, .Z, .Z, .X]).Within 2 := by
  let w : PauliWord N := placed (⟨0, by omega⟩ : Fin N) ![Pauli.X, .Z, .Z, .X]
  change ¬ w.Within 2
  apply not_within_of_active_card
  let s : Finset (Fin N) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
  have hsub : s ⊆ Finset.univ.filter fun i : Fin N => w i ≠ .I := by
    intro i hi
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
    rcases hi with rfl | rfl | rfl | rfl
    · rw [placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by omega)]; simp
    · rw [placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by omega)]; simp
    · rw [placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by omega)]; simp
    · rw [placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by omega)]; simp
  have hcard : s.card = 4 := by
    dsimp [s]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp [Fin.ext_iff]
  have hle := Finset.card_le_card hsub
  omega

/-- No open-interval placed word of length `m ≤ 3` can equal `X_0 Z_1 Z_2 X_3`. -/
private theorem target4_ne_placed_short {m N : ℕ} (h₄ : 4 ≤ N) (hm : m ≤ 3)
    {j : Fin N} (hj : j.val + m ≤ N) (v : PauliWord m) :
    placed ⟨0, by omega⟩ ![Pauli.X, .Z, .Z, .X] ≠ placed j v := by
  intro heq
  have h0 := congrFun heq ⟨0, by omega⟩
  rw [placed_on_interval ⟨0, by omega⟩ _ (by omega), placed_on_interval j v hj] at h0
  simp only [Nat.zero_le, Nat.lt_of_lt_of_le (by decide : 0 < 4) le_rfl, and_self, ↓reduceDIte,
    Nat.sub_zero] at h0
  have hj0 : j.val = 0 := by
    by_contra hne
    have hfalse : ¬ (j.val ≤ 0 ∧ 0 < j.val + m) := by omega
    rw [dite_eq_right fun h => absurd h hfalse] at h0
    exact (by decide : Pauli.X ≠ .I) h0
  have h3 := congrFun heq ⟨3, by omega⟩
  rw [placed_on_interval ⟨0, by omega⟩ _ (by omega), placed_on_interval j v hj] at h3
  simp only [Nat.zero_le, show 3 < 0 + 4 by decide, and_self, ↓reduceDIte, Nat.sub_zero] at h3
  have hfalse : ¬ (j.val ≤ 3 ∧ 3 < j.val + m) := by omega
  rw [dite_eq_right fun h => absurd h hfalse] at h3
  exact (by decide : Pauli.X ≠ .I) h3

/-- For `j ≠ 0` with `j + 4 ≤ N`, `placed j v` has `I` at site `0` and hence cannot equal
`X_0 Z_1 Z_2 X_3`. -/
private theorem target4_ne_placed_pos {N : ℕ} (h₄ : 4 ≤ N)
    {j : Fin N} (hj : j.val + 4 ≤ N) (hpos : j.val ≠ 0) (v : PauliWord 4) :
    placed ⟨0, by omega⟩ ![Pauli.X, .Z, .Z, .X] ≠ placed j v := by
  intro heq
  have h0 := congrFun heq ⟨0, by omega⟩
  rw [placed_on_interval ⟨0, by omega⟩ _ (by omega), placed_on_interval j v hj] at h0
  simp only [Nat.zero_le, show 0 < 0 + 4 by decide, and_self, ↓reduceDIte, Nat.sub_zero] at h0
  have hfalse : ¬ (j.val ≤ 0 ∧ 0 < j.val + 4) := by omega
  rw [dite_eq_right fun h => absurd h hfalse] at h0
  exact (by decide : Pauli.X ≠ .I) h0

/-- Any embedded operator on `m ≤ 3` sites inside an open interval has zero `X_0 Z_1 Z_2 X_3`
coefficient. -/
private theorem coeff_target4_embed_short {m N : ℕ} (h₄ : 4 ≤ N) (hm : m ≤ 3)
    {j : Fin N} (hj : j.val + m ≤ N) (A : Op (Fin 2) (Fin m)) :
    (placed ⟨0, by omega⟩ ![Pauli.X, .Z, .Z, .X]).coeff
      (Op.embed (Chain.shift j (by omega : m ≤ N)) A) = 0 := by
  have hmem : A ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix m)) := by
    rw [PauliWord.span_all]; trivial
  induction hmem using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨v, rfl⟩ := hB
    rw [embed_shift_word, PauliWord.coeff_matrix,
      ite_eq_right (target4_ne_placed_short h₄ hm hj v)]
  | zero => rw [Op.embed_zero, PauliWord.coeff_zero]
  | add B C _ _ hB hC => rw [Op.embed_add, PauliWord.coeff_add, hB, hC, add_zero]
  | smul r B _ hB => rw [Op.embed_smul, PauliWord.coeff_smul, hB, mul_zero]

private theorem coeff_target4_embed_pos {N : ℕ} (h₄ : 4 ≤ N)
    {j : Fin N} (hj : j.val + 4 ≤ N) (hpos : j.val ≠ 0) (A : Op (Fin 2) (Fin 4)) :
    (placed ⟨0, by omega⟩ ![Pauli.X, .Z, .Z, .X]).coeff (Op.embed (Chain.shift j h₄) A) = 0 := by
  have hmem : A ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix 4)) := by
    rw [PauliWord.span_all]; trivial
  induction hmem using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨v, rfl⟩ := hB
    rw [embed_shift_word, PauliWord.coeff_matrix,
      ite_eq_right (target4_ne_placed_pos h₄ hj hpos v)]
  | zero => rw [Op.embed_zero, PauliWord.coeff_zero]
  | add B C _ _ hB hC => rw [Op.embed_add, PauliWord.coeff_add, hB, hC, add_zero]
  | smul r B _ hB => rw [Op.embed_smul, PauliWord.coeff_smul, hB, mul_zero]

private theorem coeff_target4_openCharge {N : ℕ} (h₄ : 4 ≤ N) (Δ : ℝ) :
    (placed ⟨0, by omega⟩ ![Pauli.X, .Z, .Z, .X]).coeff (openCharge Δ h₄) = 4 := by
  let t4 : PauliWord N := placed ⟨0, by omega⟩ ![Pauli.X, .Z, .Z, .X]
  change t4.coeff (openCharge Δ h₄) = 4
  unfold openCharge
  rw [coeff_sub, coeff_sub, PauliWord.coeff_add, PauliWord.coeff_add]
  have hU0 : t4.coeff (Chain.translationSum .openFree (by omega : 3 ≤ N) (uDensity Δ)) = 0 := by
    rw [Chain.translationSum, coeff_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact coeff_target4_embed_short h₄ (by decide) hj _
  have hV0 : t4.coeff (Chain.translationSum .openFree (by omega : 2 ≤ N) (vDensity Δ)) = 0 := by
    rw [Chain.translationSum, coeff_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact coeff_target4_embed_short h₄ (by decide) hj _
  have hK0 : t4.coeff (Op.embed (Chain.shift ⟨0, by omega⟩ (by omega : 2 ≤ N)) (witness Δ)) = 0 :=
    coeff_target4_embed_short h₄ (by decide) (j := (⟨0, by omega⟩ : Fin N)) (by change 0 + 2 ≤ N; omega) _
  have hKN : t4.coeff (Op.embed (Chain.shift ⟨N - 2, by omega⟩ (by omega : 2 ≤ N)) (witness Δ)) = 0 :=
    coeff_target4_embed_short h₄ (by decide) (j := (⟨N - 2, by omega⟩ : Fin N)) (by change N - 2 + 2 ≤ N; omega) _
  have hT : t4.coeff (Chain.translationSum .openFree h₄ (tDensity Δ)) = 4 := by
    rw [Chain.translationSum, coeff_sum, Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)]
    · rw [tDensity_eq]
      have hcw (a b c d : Pauli) :
          t4.coeff (Op.embed (Chain.shift ⟨0, by omega⟩ h₄) (w4 a b c d)) =
            if ![Pauli.X, .Z, .Z, .X] = ![a, b, c, d] then 1 else 0 := by
        rw [w4, embed_shift_word, PauliWord.coeff_matrix]
        by_cases h : ![Pauli.X, .Z, .Z, .X] = ![a, b, c, d]
        · simp [t4, h]
        · have hne : t4 ≠ placed ⟨0, by omega⟩ ![a, b, c, d] := by
            intro heq
            exact h (funext fun k => by
              have hk := congrFun heq ⟨k.val, by omega⟩
              dsimp only [t4] at hk
              rw [placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by change 0 + 4 ≤ N; omega),
                placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by change 0 + 4 ≤ N; omega)] at hk
              simpa [k.isLt] using hk)
          simp [h, hne]
      simp only [Op.embed_add, Op.embed_sub, Op.embed_smul, PauliWord.coeff_add,
        coeff_sub, PauliWord.coeff_smul, hcw]
      norm_num
    · intro j hj hne
      simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact coeff_target4_embed_pos h₄ hj (fun hv => hne (Fin.ext hv)) _
    · intro hnot
      exact absurd (by simp [Boundary.starts]; omega) hnot
  rw [hT, hU0, hV0, hK0, hKN]
  ring

private theorem openCharge_not_mem_range_two {N : ℕ} (h₄ : 4 ≤ N) (Δ : ℝ) :
    openCharge Δ h₄ ∉ Chain.rangeLE (Fin 2) .openFree N 2 := by
  intro hmem
  have hz := PauliWord.coeff_eq_zero_of_not_within hmem
    (placed ⟨0, by omega⟩ ![Pauli.X, .Z, .Z, .X]) (target4_not_within_two h₄)
  rw [coeff_target4_openCharge h₄ Δ] at hz
  norm_num at hz

private theorem openHamiltonian_not_mem_range_one {p : XXZ.Parameters} (hp : XXZ.zeroField p)
    {N : ℕ} (h₂ : 2 ≤ N) :
    XXZ.hamiltonian .openFree p N ∉ Chain.rangeLE (Fin 2) .openFree N 1 := by
  let t2 : PauliWord N := placed ⟨0, by omega⟩ ![Pauli.X, .X]
  have hnotWithin : ¬ t2.Within 1 := by
    apply not_within_of_active_card
    let s : Finset (Fin N) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hsub : s ⊆ Finset.univ.filter fun i : Fin N => t2 i ≠ .I := by
      intro i hi
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, t2]
      rcases hi with rfl | rfl
      · rw [placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by omega)]; simp
      · rw [placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by omega)]; simp
    have hcard : s.card = 2 := by
      dsimp [s]; rw [Finset.card_pair]; simp [Fin.ext_iff]
    have hle := Finset.card_le_card hsub
    omega
  intro hmem
  have hz := PauliWord.coeff_eq_zero_of_not_within hmem t2 hnotWithin
  rw [hamiltonian_open_eq hp h₂, Chain.translationSum, coeff_sum] at hz
  have h1 : (∑ j ∈ Boundary.starts .openFree N 2,
      t2.coeff (Op.embed (Chain.shift j h₂) (density p.Δ))) = 1 := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)]
    · simp only [density, bondPair, Op.embed_add, Op.embed_smul, embed_shift_word,
        PauliWord.coeff_add, PauliWord.coeff_smul, PauliWord.coeff_matrix]
      have hX : t2 = placed (⟨0, by omega⟩ : Fin N) (fun _ : Fin 2 => Pauli.X) := by
        dsimp only [t2]; congr 1; funext k; fin_cases k <;> rfl
      have hY : t2 ≠ placed (⟨0, by omega⟩ : Fin N) (fun _ : Fin 2 => Pauli.Y) := by
        intro heq
        have h0 := congrFun heq ⟨0, by omega⟩
        dsimp only [t2] at h0
        rw [placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by change 0 + 2 ≤ N; omega),
          placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by change 0 + 2 ≤ N; omega)] at h0
        simp at h0
      have hZ : t2 ≠ placed (⟨0, by omega⟩ : Fin N) (fun _ : Fin 2 => Pauli.Z) := by
        intro heq
        have h0 := congrFun heq ⟨0, by omega⟩
        dsimp only [t2] at h0
        rw [placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by change 0 + 2 ≤ N; omega),
          placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by change 0 + 2 ≤ N; omega)] at h0
        simp at h0
      rw [ite_eq_left hX, ite_eq_right hY, ite_eq_right hZ]; ring
    · intro j hj hne
      simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hpos : j.val ≠ 0 := fun hv => hne (Fin.ext hv)
      have hne_pair (a : Pauli) : t2 ≠ placed j (fun _ : Fin 2 => a) := by
        intro heq
        have h0 := congrFun heq ⟨0, by omega⟩
        dsimp only [t2] at h0
        rw [placed_on_interval (⟨0, by omega⟩ : Fin N) _ (by change 0 + 2 ≤ N; omega),
          placed_on_interval j _ hj] at h0
        simp only [Nat.zero_le, show 0 < 0 + 2 by decide, and_self, ↓reduceDIte, Nat.sub_zero] at h0
        have hfalse : ¬ (j.val ≤ 0 ∧ 0 < j.val + 2) := by omega
        rw [dite_eq_right fun h => absurd h hfalse] at h0
        exact (by decide : Pauli.X ≠ .I) h0
      simp only [density, bondPair, Op.embed_add, Op.embed_smul, embed_shift_word,
        PauliWord.coeff_add, PauliWord.coeff_smul, PauliWord.coeff_matrix, hne_pair, ↓reduceIte,
        mul_zero, add_zero]
    · intro hnot
      exact absurd (by simp [Boundary.starts]; omega) hnot
  rw [h1] at hz
  norm_num at hz

/-! ### Interaction range and main theorem -/

private theorem openInteractionRange {p : XXZ.Parameters} (hp : XXZ.zeroField p) :
    Lean4QIntegrability.NoHigherLocalCharges.IsInteractionRange (XXZ.openFree.family p) 2 := by
  refine ⟨⟨0, fun N _ _ => XXZ.hamiltonian_mem_rangeLE .openFree p N⟩, ?_⟩
  rintro t ⟨M, eventually⟩
  by_contra small
  have size : 1 ≤ max M 2 := by omega
  have mem : XXZ.hamiltonian .openFree p (max M 2) ∈
      Chain.rangeLE (Fin 2) .openFree (max M 2) t :=
    eventually (max M 2) size (le_max_left M 2)
  exact openHamiltonian_not_mem_range_one hp (le_max_right M 2)
    (Chain.rangeLE_mono (by omega : t ≤ 1) mem)

/-- The zero-field open free-end XXZ chain fails `NoHigherLocalCharges` at every real
anisotropy: its interaction range is `2`, and every chain of length `N ≥ 4` carries the
Grabowski–Mathieu conserved charge `openCharge p.Δ` of range `≤ 4` outside `rangeLE 2`. -/
public theorem openFreeZeroField : Tasks.XXZ.NoHigherLocalCharges.openFree.zeroField where
  nonempty := ⟨⟨0, fun _ _ => 0⟩, fun _ _ => rfl⟩
  applicable p _ :=
    ⟨le_rfl, fun M => ⟨M + 1, Nat.le_add_left 1 M, Nat.le_add_right M 1⟩,
      fun N _ => XXZ.hamiltonian_isHermitian .openFree p N,
      2, 0, fun N _ _ => XXZ.hamiltonian_mem_rangeLE .openFree p N⟩
  satisfies p hp := by
    apply Lean4QIntegrability.NoHigherLocalCharges.not_of_cofinal_charges
      (openInteractionRange hp) (by decide : 2 < 4)
    intro B
    have h₄ : 4 ≤ max B 4 := le_max_right B 4
    have h₂ : 2 ≤ max B 4 := by omega
    refine ⟨max B 4, (by decide : 1 ≤ 4).trans h₄, le_max_left B 4, openCharge p.Δ h₄,
      ⟨openCharge_mem_rangeLE p.Δ h₄, ?_⟩, openCharge_not_mem_range_two h₄ p.Δ⟩
    change Commute (XXZ.hamiltonian .openFree p (max B 4)) (openCharge p.Δ h₄)
    rw [hamiltonian_open_eq hp h₂]
    exact commute_openCharge h₄ p.Δ

end Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges
