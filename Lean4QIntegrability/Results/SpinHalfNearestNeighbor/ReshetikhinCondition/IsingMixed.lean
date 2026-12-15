module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition
import Lean4QIntegrability.Knowledge.Pauli.Locality
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.HokkyoDensity
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable.StrictPart
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Coordinate-free exclusion of `ReshetikhinCondition` on the periodic mixed-field Ising
subdomain (`isingMixed`) of `SpinHalfNearestNeighbor`.

For any `p` with `isingMixed p`, write the symmetric rank-one exchange as `J k l = c * u k * u l`
(`c ≠ 0`, `u ≠ 0`) and decompose the field as `b = a • u + v` with `a ≠ 0`, `v ≠ 0`, and
`u · v = 0`. Let `S = u · σ` and `V = v · σ`.

Every generating bond density `h` of `periodic.family p` decomposes as
`h = c • (S ⊗ S) + M₀ ⊗ I + I ⊗ M₁ + γ • I` with `M₀ + M₁ = a • S + V`.
Pairing `[h₁₂ + h₂₃, [h₁₂, h₂₃]]` with the three-site test operator
`T = (S ⊗ V - V ⊗ S) ⊗ I + I ⊗ (S ⊗ V - V ⊗ S)` annihilates every two-site difference
`K₂₃ - K₁₂` yet evaluates to `32 * c * a * ‖u‖⁴ * ‖v‖² ≠ 0`, contradicting any local
Reshetikhin identity. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity LocalIdentity leftBond rightBond)
open GeneralizedReshetikhinCondition (strictPart)
open NoHigherLocalCharges.RankTwoDifferentKernels (hokkyoDensity hokkyoDensity_isBondDensity)
open NotApplicable (strictPart_eq_bondDensity ezOuter ezOuter_isSymm ezOuter_rank)

/-! ### Two-site and three-site tensor helpers -/

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

private noncomputable def t2 (A B : Mat2) : Op (Fin 2) (Fin 2) :=
  Op.tensor ![A, B]

private noncomputable def t3 (A B C : Mat2) : Op (Fin 2) (Fin 3) :=
  Op.tensor ![A, B, C]

private theorem t2_one : t2 1 1 = (1 : Op (Fin 2) (Fin 2)) := by
  ext s t
  simp only [t2, Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.one_apply, funext_iff, Fin.forall_fin_two]
  by_cases h0 : s 0 = t 0 <;> by_cases h1 : s 1 = t 1 <;> simp [h0, h1]

private theorem t3_one : t3 1 1 1 = (1 : Op (Fin 2) (Fin 3)) := by
  rw [← PauliWord.identity_matrix 3, PauliWord.matrix, PauliString.toOp, t3]
  congr 1; funext i; fin_cases i <;> rfl

private theorem t3_mul (A₁ B₁ C₁ A₂ B₂ C₂ : Mat2) :
    t3 A₁ B₁ C₁ * t3 A₂ B₂ C₂ = t3 (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  rw [t3, t3, t3, Op.tensor_mul]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem t3_add_fst (A₁ A₂ B C : Mat2) :
    t3 (A₁ + A₂) B C = t3 A₁ B C + t3 A₂ B C := by
  ext s t
  simp [t3, Op.tensor_apply, Fin.prod_univ_three]
  ring

private theorem t3_sub_fst (A₁ A₂ B C : Mat2) :
    t3 (A₁ - A₂) B C = t3 A₁ B C - t3 A₂ B C := by
  ext s t
  simp [t3, Op.tensor_apply, Fin.prod_univ_three]
  ring

private theorem t3_smul_fst (r : ℂ) (A B C : Mat2) :
    t3 (r • A) B C = r • t3 A B C := by
  ext s t
  simp [t3, Op.tensor_apply, Fin.prod_univ_three]
  ring

private theorem t3_add_snd (A B₁ B₂ C : Mat2) :
    t3 A (B₁ + B₂) C = t3 A B₁ C + t3 A B₂ C := by
  ext s t
  simp [t3, Op.tensor_apply, Fin.prod_univ_three]
  ring

private theorem t3_sub_snd (A B₁ B₂ C : Mat2) :
    t3 A (B₁ - B₂) C = t3 A B₁ C - t3 A B₂ C := by
  ext s t
  simp [t3, Op.tensor_apply, Fin.prod_univ_three]
  ring

private theorem t3_smul_snd (r : ℂ) (A B C : Mat2) :
    t3 A (r • B) C = r • t3 A B C := by
  ext s t
  simp [t3, Op.tensor_apply, Fin.prod_univ_three]
  ring

private theorem t3_add_thd (A B C₁ C₂ : Mat2) :
    t3 A B (C₁ + C₂) = t3 A B C₁ + t3 A B C₂ := by
  ext s t
  simp [t3, Op.tensor_apply, Fin.prod_univ_three]
  ring

private theorem t3_sub_thd (A B C₁ C₂ : Mat2) :
    t3 A B (C₁ - C₂) = t3 A B C₁ - t3 A B C₂ := by
  ext s t
  simp [t3, Op.tensor_apply, Fin.prod_univ_three]
  ring

private theorem t3_smul_thd (r : ℂ) (A B C : Mat2) :
    t3 A B (r • C) = r • t3 A B C := by
  ext s t
  simp [t3, Op.tensor_apply, Fin.prod_univ_three]
  ring

private theorem trace_t3 (A B C : Mat2) :
    (t3 A B C).trace = A.trace * B.trace * C.trace := by
  have h := (Fintype.prod_sum (fun (i : Fin 3) (x : Fin 2) => (![A, B, C] i) x x)).symm
  simpa [Matrix.trace, Matrix.diag, t3, Op.tensor_apply, Fin.prod_univ_three] using h

private theorem trace_one_mat2 : (1 : Mat2).trace = 2 := by
  simp [Matrix.trace]

private theorem leftBond_t2 (A B : Mat2) : leftBond (t2 A B) = t3 A B 1 := by
  ext s t
  simp only [leftBond, t2, t3, Op.embed_apply, Op.tensor_apply, Function.comp_apply,
    Fin.prod_univ_two, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  have h0 : Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3) 0 = 0 := by decide
  have h1 : Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3) 1 = 1 := by decide
  rw [h0, h1]
  split_ifs with h
  · have h2 : s 2 = t 2 := h 2 fun a => by match a with | 0 => decide | 1 => decide
    simp [h2]
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    match i with
    | 0 => exact absurd h0 (hi 0)
    | 1 => exact absurd h1 (hi 1)
    | 2 => simp [hne]

private theorem rightBond_t2 (A B : Mat2) : rightBond (t2 A B) = t3 1 A B := by
  ext s t
  simp only [rightBond, t2, t3, Op.embed_apply, Op.tensor_apply, Function.comp_apply,
    Fin.prod_univ_two, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  have h0 : Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3) 0 = 1 := by decide
  have h1 : Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3) 1 = 2 := by decide
  rw [h0, h1]
  split_ifs with h
  · have h0' : s 0 = t 0 := h 0 fun a => by match a with | 0 => decide | 1 => decide
    rw [h0', Matrix.one_apply_eq]; simp
  · push Not at h
    obtain ⟨i, hi, hne⟩ := h
    match i with
    | 0 => simp [hne]
    | 1 => exact absurd h0 (hi 0)
    | 2 => exact absurd h1 (hi 1)

private theorem site0_eq_t2 (A : Mat2) : Op.site A (0 : Fin 2) = t2 A 1 := by
  rw [Op.site, t2]; congr 1; funext i; fin_cases i <;> rfl

private theorem site1_eq_t2 (A : Mat2) : Op.site A (1 : Fin 2) = t2 1 A := by
  rw [Op.site, t2]; congr 1; funext i; fin_cases i <;> rfl

private theorem leftBond_one : leftBond (1 : Op (Fin 2) (Fin 2)) = (1 : Op (Fin 2) (Fin 3)) := by
  rw [← t2_one, leftBond_t2, t3_one]

private theorem rightBond_one : rightBond (1 : Op (Fin 2) (Fin 2)) = (1 : Op (Fin 2) (Fin 3)) := by
  rw [← t2_one, rightBond_t2, t3_one]

private theorem leftBond_add (A B : Op (Fin 2) (Fin 2)) :
    leftBond (A + B) = leftBond A + leftBond B := Op.embed_add _ A B

private theorem rightBond_add (A B : Op (Fin 2) (Fin 2)) :
    rightBond (A + B) = rightBond A + rightBond B := Op.embed_add _ A B

private theorem leftBond_smul (r : ℂ) (A : Op (Fin 2) (Fin 2)) :
    leftBond (r • A) = r • leftBond A := Op.embed_smul _ r A

private theorem rightBond_smul (r : ℂ) (A : Op (Fin 2) (Fin 2)) :
    rightBond (r • A) = r • rightBond A := Op.embed_smul _ r A


private theorem op_add_lie {n : Type*} [Fintype n] (A B C : Matrix n n ℂ) :
    ⁅A + B, C⁆ = ⁅A, C⁆ + ⁅B, C⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]; abel

private theorem op_lie_add {n : Type*} [Fintype n] (A B C : Matrix n n ℂ) :
    ⁅A, B + C⁆ = ⁅A, B⁆ + ⁅A, C⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]; abel

private theorem op_sub_lie {n : Type*} [Fintype n] (A B C : Matrix n n ℂ) :
    ⁅A - B, C⁆ = ⁅A, C⁆ - ⁅B, C⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub]; abel

private theorem op_smul_lie {n : Type*} [Fintype n] (r : ℂ) (A B : Matrix n n ℂ) :
    ⁅r • A, B⁆ = r • ⁅A, B⁆ := by
  simp only [Ring.lie_def, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

private theorem op_lie_smul {n : Type*} [Fintype n] (r : ℂ) (A B : Matrix n n ℂ) :
    ⁅A, r • B⁆ = r • ⁅A, B⁆ := by
  simp only [Ring.lie_def, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

private theorem op_lie_self {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    ⁅A, A⁆ = 0 := by
  simp [Ring.lie_def]

private theorem trace_mul_lie {n : Type*} [Fintype n]
    (A B C : Matrix n n ℂ) : (A * ⁅B, C⁆).trace = (⁅A, B⁆ * C).trace := by
  simp only [Ring.lie_def, mul_sub, sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
  congr 1
  rw [Matrix.trace_mul_comm A (C * B), Matrix.mul_assoc, Matrix.trace_mul_comm C (B * A),
    Matrix.mul_assoc]

/-! ### Commutator lemmas on three sites -/

private theorem lie_t3_fst (A₁ A₂ B C : Mat2) :
    ⁅t3 A₁ B C, t3 A₂ 1 1⁆ = t3 ⁅A₁, A₂⁆ B C := by
  rw [Ring.lie_def, Ring.lie_def, t3_mul, t3_mul, mul_one, one_mul, mul_one, one_mul, t3_sub_fst]

private theorem lie_t3_snd (A B₁ B₂ C : Mat2) :
    ⁅t3 A B₁ C, t3 1 B₂ 1⁆ = t3 A ⁅B₁, B₂⁆ C := by
  rw [Ring.lie_def, Ring.lie_def, t3_mul, t3_mul, mul_one, one_mul, mul_one, one_mul, t3_sub_snd]

private theorem lie_t3_thd (A B C₁ C₂ : Mat2) :
    ⁅t3 A B C₁, t3 1 1 C₂⁆ = t3 A B ⁅C₁, C₂⁆ := by
  rw [Ring.lie_def, Ring.lie_def, t3_mul, t3_mul, mul_one, one_mul, mul_one, one_mul, t3_sub_thd]

private theorem lie_t3_left_right (A B₁ B₂ C : Mat2) :
    ⁅t3 A B₁ 1, t3 1 B₂ C⁆ = t3 A ⁅B₁, B₂⁆ C := by
  rw [Ring.lie_def, Ring.lie_def, t3_mul, t3_mul, mul_one, one_mul, mul_one, one_mul, t3_sub_snd]

private theorem lie_t3_right_left (A B₁ B₂ C : Mat2) :
    ⁅t3 1 B₁ C, t3 A B₂ 1⁆ = t3 A ⁅B₁, B₂⁆ C := by
  rw [Ring.lie_def, Ring.lie_def, t3_mul, t3_mul, mul_one, one_mul, mul_one, one_mul, t3_sub_snd]

private theorem lie_t3_disjoint02 (A C : Mat2) : ⁅t3 A 1 1, t3 1 1 C⁆ = 0 := by
  simp only [Ring.lie_def, t3_mul, mul_one, one_mul, sub_self]

private theorem lie_t3_disjoint012 (A B C : Mat2) : ⁅t3 A 1 1, t3 1 B C⁆ = 0 := by
  simp only [Ring.lie_def, t3_mul, mul_one, one_mul, sub_self]

private theorem lie_t3_disjoint01_2 (A B C : Mat2) : ⁅t3 A B 1, t3 1 1 C⁆ = 0 := by
  simp only [Ring.lie_def, t3_mul, mul_one, one_mul, sub_self]

private theorem trace_lie_eq_zero (A B : Mat2) : (⁅A, B⁆).trace = 0 := by
  rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-! ### Abstract Clifford-pair trace obstruction -/

private noncomputable def testOp (S V : Mat2) : Op (Fin 2) (Fin 3) :=
  t3 S V 1 - t3 V S 1 + t3 1 S V - t3 1 V S

/-- Pairing `testOp S V` with any `rightBond K - leftBond K` vanishes when `S` and `V` are
traceless. -/
private theorem trace_testOp_telescope {S V : Mat2} (hS : S.trace = 0) (hV : V.trace = 0)
    (K : Op (Fin 2) (Fin 2)) :
    (testOp S V * (rightBond K - leftBond K)).trace = 0 := by
  have hmem : K ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix 2)) := by
    rw [PauliWord.span_all]; trivial
  induction hmem using Submodule.span_induction with
  | mem A h =>
    obtain ⟨w, rfl⟩ := h
    have hw : w.matrix = t2 (w 0).matrix (w 1).matrix := by
      rw [PauliWord.matrix, PauliString.toOp, t2]
      congr 1; funext i; fin_cases i <;> rfl
    rw [hw, rightBond_t2, leftBond_t2]
    set X : Mat2 := (w 0).matrix
    set Y : Mat2 := (w 1).matrix
    simp only [testOp, mul_sub, sub_mul, add_mul, t3_mul, mul_one, one_mul,
      Matrix.trace_sub, Matrix.trace_add, trace_t3, hS, hV, trace_one_mat2]
    ring
  | zero => simp [leftBond, rightBond]
  | add A B _ _ ha hb =>
    rw [rightBond_add, leftBond_add, show rightBond A + rightBond B - (leftBond A + leftBond B) =
      (rightBond A - leftBond A) + (rightBond B - leftBond B) by abel,
      mul_add, Matrix.trace_add, ha, hb, add_zero]
  | smul r A _ ha =>
    rw [rightBond_smul, leftBond_smul, ← smul_sub, Matrix.mul_smul, Matrix.trace_smul, ha,
      smul_zero]

/-- Main coordinate-free algebraic obstruction: for traceless anticommuting `S, V` with
`S² = u2 • 1`, `V² = v2 • 1`, and any two-site decomposition
`h = c • (S ⊗ S) + M₀ ⊗ 1 + 1 ⊗ M₁ + γ • 1` with `M₀ + M₁ = a • S + V`, the trace pairing
`tr(testOp S V * [h₁₂ + h₂₃, [h₁₂, h₂₃]])` equals `32 * c * a * u2² * v2`, independently of
the gauge choice `(M₀, M₁, γ)`. -/
private theorem trace_testOp_reshetikhin {c a γ u2 v2 : ℂ} {S V M₀ M₁ : Mat2}
    (hS : S.trace = 0) (hV : V.trace = 0)
    (hS2 : S * S = u2 • 1) (hV2 : V * V = v2 • 1) (hanti : S * V + V * S = 0)
    (hsum : M₀ + M₁ = a • S + V) :
    let h : Op (Fin 2) (Fin 2) := c • t2 S S + t2 M₀ 1 + t2 1 M₁ + γ • 1
    (testOp S V * ⁅leftBond h + rightBond h, ⁅leftBond h, rightBond h⁆⁆).trace =
      32 * c * a * u2 ^ 2 * v2 := by
  intro h
  set W : Mat2 := S * V
  have hVS : V * S = -W := eq_neg_of_add_eq_zero_right hanti
  have hSV_lie : ⁅S, V⁆ = (2 : ℂ) • W := by
    rw [Ring.lie_def, hVS, sub_neg_eq_add, two_smul]
  have hVS_lie : ⁅V, S⁆ = -(2 : ℂ) • W := by
    rw [Ring.lie_def, hVS]; simp only [neg_smul, two_smul]; abel
  have hSW : S * W = u2 • V := by
    dsimp [W]; rw [← Matrix.mul_assoc, hS2, smul_mul_assoc, one_mul]
  have hWS : W * S = -(u2 • V) := by
    dsimp [W]; rw [Matrix.mul_assoc, hVS, Matrix.mul_neg, ← Matrix.mul_assoc, hS2,
      smul_mul_assoc, one_mul]
  have hSW_lie : ⁅S, W⁆ = (2 * u2) • V := by
    rw [Ring.lie_def, hSW, hWS, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  have hWS_lie : ⁅W, S⁆ = (-2 * u2) • V := by
    rw [Ring.lie_def, hWS, hSW]
    rw [show -(u2 • V) - u2 • V = (-2 * u2) • V by
      rw [neg_mul, neg_smul, mul_smul, two_smul]; abel]
  have htrW : W.trace = 0 := by
    have h1 : (S * V).trace = (V * S).trace := Matrix.trace_mul_comm S V
    rw [hVS, Matrix.trace_neg] at h1
    change W.trace = -W.trace at h1
    linear_combination h1 / 2
  have htrVS : (V * S).trace = 0 := by rw [hVS, Matrix.trace_neg, htrW, neg_zero]
  have htrS2 : (S * S).trace = 2 * u2 := by
    rw [hS2, Matrix.trace_smul, trace_one_mat2, smul_eq_mul, mul_comm]
  have htrV2 : (V * V).trace = 2 * v2 := by
    rw [hV2, Matrix.trace_smul, trace_one_mat2, smul_eq_mul, mul_comm]
  have htrWS : (W * S).trace = 0 := by
    rw [hWS, Matrix.trace_neg, Matrix.trace_smul, hV, smul_zero, neg_zero]
  -- Expand leftBond h and rightBond h
  have hL : leftBond h = c • t3 S S 1 + t3 M₀ 1 1 + t3 1 M₁ 1 + γ • 1 := by
    simp only [h, leftBond_add, leftBond_smul, leftBond_t2, leftBond_one]
  have hR : rightBond h = c • t3 1 S S + t3 1 M₀ 1 + t3 1 1 M₁ + γ • 1 := by
    simp only [h, rightBond_add, rightBond_smul, rightBond_t2, rightBond_one]
  -- Simplify [L, R] = P1 + P2 + P3
  set P1 : Op (Fin 2) (Fin 3) := c • t3 S ⁅S, M₀⁆ 1
  set P2 : Op (Fin 2) (Fin 3) := c • t3 1 ⁅M₁, S⁆ S
  set P3 : Op (Fin 2) (Fin 3) := t3 1 ⁅M₁, M₀⁆ 1
  have hLR : ⁅leftBond h, rightBond h⁆ = P1 + P2 + P3 := by
    rw [hL, hR]
    have h1l (X : Op (Fin 2) (Fin 3)) : ⁅(1 : Op (Fin 2) (Fin 3)), X⁆ = 0 := by
      simp [Ring.lie_def]
    have h1r (X : Op (Fin 2) (Fin 3)) : ⁅X, (1 : Op (Fin 2) (Fin 3))⁆ = 0 := by
      simp [Ring.lie_def]
    simp only [op_add_lie, op_lie_add, op_smul_lie, op_lie_smul, h1l, h1r, smul_zero, add_zero]
    have hSS : ⁅t3 S S 1, t3 1 S S⁆ = 0 := by
      rw [lie_t3_left_right, op_lie_self]; ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]
    have hSM0 : ⁅t3 S S 1, t3 1 M₀ 1⁆ = t3 S ⁅S, M₀⁆ 1 := lie_t3_snd S S M₀ 1
    have hSM1 : ⁅t3 S S 1, t3 1 1 M₁⁆ = 0 := lie_t3_disjoint01_2 S S M₁
    have hM0S : ⁅t3 M₀ 1 1, t3 1 S S⁆ = 0 := lie_t3_disjoint012 M₀ S S
    have hM0M0 : ⁅t3 M₀ 1 1, t3 1 M₀ 1⁆ = 0 := lie_t3_disjoint012 M₀ M₀ 1
    have hM0M1 : ⁅t3 M₀ 1 1, t3 1 1 M₁⁆ = 0 := lie_t3_disjoint02 M₀ M₁
    have hM1S : ⁅t3 1 M₁ 1, t3 1 S S⁆ = t3 1 ⁅M₁, S⁆ S := by
      rw [Ring.lie_def, Ring.lie_def, t3_mul, t3_mul, one_mul, mul_one, one_mul, ← t3_sub_snd]
    have hM1M0 : ⁅t3 1 M₁ 1, t3 1 M₀ 1⁆ = t3 1 ⁅M₁, M₀⁆ 1 := lie_t3_snd 1 M₁ M₀ 1
    have hM1M1 : ⁅t3 1 M₁ 1, t3 1 1 M₁⁆ = 0 := lie_t3_disjoint01_2 1 M₁ M₁
    rw [hSS, hSM0, hSM1, hM0S, hM0M0, hM0M1, hM1S, hM1M0, hM1M1]
    dsimp only [P1, P2, P3]
    simp only [smul_zero, add_zero, zero_add]
    abel
  -- Simplify L + R = ex + f0 + f1 + f2 + (2γ) • 1
  set ex : Op (Fin 2) (Fin 3) := c • (t3 S S 1 + t3 1 S S)
  set f0 : Op (Fin 2) (Fin 3) := t3 M₀ 1 1
  set f1 : Op (Fin 2) (Fin 3) := t3 1 (a • S + V) 1
  set f2 : Op (Fin 2) (Fin 3) := t3 1 1 M₁
  have hLpR : leftBond h + rightBond h = ex + f0 + f1 + f2 + (2 * γ) • 1 := by
    rw [hL, hR]
    have hf1 : t3 1 M₁ 1 + t3 1 M₀ 1 = f1 := by
      rw [← t3_add_snd, add_comm M₁ M₀, hsum]
    have h2g : γ • (1 : Op (Fin 2) (Fin 3)) + γ • 1 = (2 * γ) • 1 := by
      rw [← add_smul]; ring_nf
    calc
      (c • t3 S S 1 + t3 M₀ 1 1 + t3 1 M₁ 1 + γ • 1) +
        (c • t3 1 S S + t3 1 M₀ 1 + t3 1 1 M₁ + γ • 1)
          = (c • t3 S S 1 + c • t3 1 S S) + t3 M₀ 1 1 + (t3 1 M₁ 1 + t3 1 M₀ 1) + t3 1 1 M₁ +
            (γ • 1 + γ • 1) := by abel
      _ = ex + f0 + f1 + f2 + (2 * γ) • 1 := by rw [← smul_add, hf1, h2g]
  -- Move bracket onto testOp via trace cyclicity
  rw [trace_mul_lie, hLpR, hLR]
  have hT1 : ⁅testOp S V, (2 * γ) • (1 : Op (Fin 2) (Fin 3))⁆ = 0 := by
    rw [Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, sub_self]
  simp only [op_lie_add, hT1, add_zero, add_mul, Matrix.trace_add]
  -- Piece 1: [T, ex] = (2 * c * u2) • (t3 W 1 1 - t3 1 1 W), orthogonal to P1 + P2 + P3
  have hTex : ⁅testOp S V, ex⁆ = (2 * c * u2) • (t3 W 1 1 - t3 1 1 W) := by
    dsimp [testOp, ex]
    rw [op_lie_smul]
    simp only [op_sub_lie, op_add_lie, op_lie_add]
    have h1 : ⁅t3 S V 1, t3 S S 1⁆ = -(2 * u2) • t3 1 W 1 := by
      rw [Ring.lie_def, t3_mul, t3_mul, hS2, one_mul, ← t3_sub_snd, t3_smul_fst]
      rw [show V * S - S * V = -(2 : ℂ) • W by rw [hVS]; simp [two_smul]; abel]
      rw [t3_smul_snd, smul_smul]; ring_nf
    have h2 : ⁅t3 V S 1, t3 S S 1⁆ = -(2 * u2) • t3 W 1 1 := by
      rw [Ring.lie_def, t3_mul, t3_mul, hS2, one_mul, ← t3_sub_fst, t3_smul_snd]
      rw [show V * S - S * V = -(2 : ℂ) • W by rw [hVS]; simp [two_smul]; abel]
      rw [t3_smul_fst, smul_smul]; ring_nf
    have h3 : ⁅t3 1 S V, t3 S S 1⁆ = 0 := by
      rw [lie_t3_right_left, op_lie_self]; ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]
    have h4 : ⁅t3 1 V S, t3 S S 1⁆ = (-2 : ℂ) • t3 S W S := by
      rw [lie_t3_right_left, hVS_lie, t3_smul_snd]
    have h5 : ⁅t3 S V 1, t3 1 S S⁆ = (-2 : ℂ) • t3 S W S := by
      rw [lie_t3_left_right, hVS_lie, t3_smul_snd]
    have h6 : ⁅t3 V S 1, t3 1 S S⁆ = 0 := by
      rw [lie_t3_left_right, op_lie_self]; ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]
    have h7 : ⁅t3 1 S V, t3 1 S S⁆ = -(2 * u2) • t3 1 1 W := by
      rw [Ring.lie_def, t3_mul, t3_mul, hS2, one_mul, ← t3_sub_thd, t3_smul_snd]
      rw [show V * S - S * V = -(2 : ℂ) • W by rw [hVS]; simp [two_smul]; abel]
      rw [t3_smul_thd, smul_smul]; ring_nf
    have h8 : ⁅t3 1 V S, t3 1 S S⁆ = -(2 * u2) • t3 1 W 1 := by
      rw [Ring.lie_def, t3_mul, t3_mul, hS2, one_mul, ← t3_sub_snd, t3_smul_thd]
      rw [show V * S - S * V = -(2 : ℂ) • W by rw [hVS]; simp [two_smul]; abel]
      rw [t3_smul_snd, smul_smul]; ring_nf
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    simp only [sub_zero, neg_smul, sub_neg_eq_add, add_zero]
    rw [show (-((2 * u2) • t3 1 W 1) + (2 * u2) • t3 W 1 1 + (2 : ℂ) • t3 S W S) +
        (-((2 : ℂ) • t3 S W S) + -((2 * u2) • t3 1 1 W) + (2 * u2) • t3 1 W 1) =
        (2 * u2) • (t3 W 1 1 - t3 1 1 W) by
      rw [smul_sub]; abel]
    rw [smul_smul]; ring_nf
  have htr_ex : (⁅testOp S V, ex⁆ * (P1 + P2 + P3)).trace = 0 := by
    rw [hTex]
    simp only [P1, P2, P3, mul_add, Matrix.mul_smul, Matrix.smul_mul, sub_mul, t3_mul,
      one_mul, mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, trace_t3,
      htrW, htrWS, hS, trace_lie_eq_zero, trace_one_mat2]
    ring
  -- Piece 2: [T, f0] = t3 [S, M₀] V 1 - t3 [V, M₀] S 1, orthogonal to P1 + P2 + P3
  have hTf0 : ⁅testOp S V, f0⁆ = t3 ⁅S, M₀⁆ V 1 - t3 ⁅V, M₀⁆ S 1 := by
    dsimp [testOp, f0]
    simp only [op_sub_lie, op_add_lie, lie_t3_fst]
    have h1M0 : ⁅(1 : Mat2), M₀⁆ = 0 := by simp [Ring.lie_def]
    have hz1 : t3 (0 : Mat2) S V = 0 := by ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]
    have hz2 : t3 (0 : Mat2) V S = 0 := by ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]
    rw [h1M0, hz1, hz2, add_zero, sub_zero]
  have htr_S_lie : (⁅S, M₀⁆ * S).trace = 0 := by
    rw [Ring.lie_def, sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.trace_mul_comm S (M₀ * S),
      Matrix.mul_assoc, sub_self]
  have htr_S_lie' : (S * ⁅S, M₀⁆).trace = 0 := by
    rw [Matrix.trace_mul_comm, htr_S_lie]
  have htr_f0 : (⁅testOp S V, f0⁆ * (P1 + P2 + P3)).trace = 0 := by
    rw [hTf0]
    simp only [P1, P2, P3, mul_add, Matrix.mul_smul, sub_mul, t3_mul, one_mul, mul_one,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, trace_t3,
      htr_S_lie, htr_S_lie', hS, trace_lie_eq_zero, trace_one_mat2]
    ring
  -- Piece 3: [T, f2] = t3 1 S [V, M₁] - t3 1 V [S, M₁], orthogonal to P1 + P2 + P3
  have hTf2 : ⁅testOp S V, f2⁆ = t3 1 S ⁅V, M₁⁆ - t3 1 V ⁅S, M₁⁆ := by
    dsimp [testOp, f2]
    simp only [op_sub_lie, op_add_lie, lie_t3_thd]
    have h1M1 : ⁅(1 : Mat2), M₁⁆ = 0 := by simp [Ring.lie_def]
    have hz1 : t3 S V (0 : Mat2) = 0 := by ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]
    have hz2 : t3 V S (0 : Mat2) = 0 := by ext s t; simp [t3, Op.tensor_apply, Fin.prod_univ_three]
    rw [h1M1, hz1, hz2, sub_zero, zero_add]
  have htr_M1S : (⁅M₁, S⁆ * S).trace = 0 := by
    rw [Ring.lie_def, sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm S (M₁ * S), Matrix.mul_assoc, sub_self]
  have htr_S_M1S : (S * ⁅M₁, S⁆).trace = 0 := by
    rw [Matrix.trace_mul_comm, htr_M1S]
  have htr_SM1_S : (⁅S, M₁⁆ * S).trace = 0 := by
    rw [Ring.lie_def, sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.trace_mul_comm S (M₁ * S),
      Matrix.mul_assoc, sub_self]
  have htr_f2 : (⁅testOp S V, f2⁆ * (P1 + P2 + P3)).trace = 0 := by
    rw [hTf2]
    simp only [P1, P2, P3, mul_add, Matrix.mul_smul, sub_mul, t3_mul, one_mul, mul_one,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, trace_t3,
      htr_S_M1S, htr_SM1_S, hS, trace_lie_eq_zero, trace_one_mat2]
    ring
  -- Piece 4: [T, f1] gives the nonzero invariant 32 * c * a * u2² * v2
  have hTf1 : ⁅testOp S V, f1⁆ =
      (-2 * a) • t3 S W 1 - (2 : ℂ) • t3 V W 1 + (2 : ℂ) • t3 1 W V + (2 * a) • t3 1 W S := by
    dsimp [testOp, f1]
    simp only [op_sub_lie, op_add_lie, lie_t3_snd]
    have hV_aSV : ⁅V, a • S + V⁆ = (-2 * a) • W := by
      rw [op_lie_add, op_lie_smul, op_lie_self, add_zero, hVS_lie, smul_smul]; ring_nf
    have hS_aSV : ⁅S, a • S + V⁆ = (2 : ℂ) • W := by
      rw [op_lie_add, op_lie_smul, op_lie_self, smul_zero, zero_add, hSV_lie]
    rw [hV_aSV, hS_aSV, t3_smul_snd, t3_smul_snd, t3_smul_snd, t3_smul_snd]
    simp only [neg_mul, neg_smul, sub_neg_eq_add]
  have htr_W_SM0 : (W * ⁅S, M₀⁆).trace = (-2 * u2) * (V * M₀).trace := by
    rw [trace_mul_lie, hWS_lie, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have htr_W_M1S : (W * ⁅M₁, S⁆).trace = (2 * u2) * (V * M₁).trace := by
    have hcyc : (W * ⁅M₁, S⁆).trace = (⁅S, W⁆ * M₁).trace := by
      simp only [Ring.lie_def, mul_sub, sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm W (M₁ * S), Matrix.mul_assoc, Matrix.trace_mul_comm M₁ (S * W),
        Matrix.mul_assoc, Matrix.trace_mul_comm W (S * M₁)]
    rw [hcyc, hSW_lie, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have htr_f1 : (⁅testOp S V, f1⁆ * (P1 + P2 + P3)).trace = 32 * c * a * u2 ^ 2 * v2 := by
    rw [hTf1]
    simp only [P1, P2, P3, mul_add, add_mul, sub_mul, Matrix.mul_smul, Matrix.smul_mul, t3_mul,
      one_mul, mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, trace_t3,
      htrS2, htrVS, hS, hV, trace_one_mat2,
      htr_W_SM0, htr_W_M1S, smul_eq_mul]
    have hVsum : (V * M₀).trace + (V * M₁).trace = 2 * v2 := by
      rw [← Matrix.trace_add, ← mul_add, hsum, mul_add, Matrix.mul_smul, Matrix.trace_add,
        Matrix.trace_smul, htrVS, htrV2, smul_zero, zero_add]
    linear_combination (16 * c * a * u2 ^ 2) * hVsum
  rw [htr_ex, htr_f0, htr_f1, htr_f2]
  ring

/-! ### Extracting `h = bondDensity p + M₀ ⊗ 1 + 1 ⊗ M₁ + γ • 1` with `M₀ + M₁ = b · σ` -/

private noncomputable def axisMat (u : Fin 3 → ℝ) : Mat2 :=
  ∑ α, (u α : ℂ) • (axis α).matrix

private theorem trace_axis (α : Fin 3) : (axis α).matrix.trace = 0 := by
  fin_cases α <;> simp [axis, Pauli.matrix, Matrix.trace, Fin.sum_univ_two]

private theorem trace_axisMat (u : Fin 3 → ℝ) : (axisMat u).trace = 0 := by
  simp [axisMat, Matrix.trace_sum, Matrix.trace_smul, trace_axis]

private theorem axisMat_mul_add_swap (u v : Fin 3 → ℝ) :
    axisMat u * axisMat v + axisMat v * axisMat u = ((2 * dotProduct u v : ℝ) : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisMat, axis, Pauli.matrix, dotProduct, Fin.sum_univ_three]
  · linear_combination (-2 * (u 1 : ℂ) * (v 1 : ℂ)) * Complex.I_sq
  · ring
  · ring
  · linear_combination (-2 * (u 1 : ℂ) * (v 1 : ℂ)) * Complex.I_sq

private theorem axisMat_sq (u : Fin 3 → ℝ) :
    axisMat u * axisMat u = ((dotProduct u u : ℝ) : ℂ) • 1 := by
  have h := axisMat_mul_add_swap u u
  have h2 : (2 : ℂ) • (axisMat u * axisMat u) =
      (2 : ℂ) • (((dotProduct u u : ℝ) : ℂ) • (1 : Mat2)) := by
    rw [two_smul, h, smul_smul]; push_cast; rfl
  exact smul_right_injective Mat2 (two_ne_zero : (2 : ℂ) ≠ 0) h2

private theorem mat2_eq_zero_of_traces {R : Mat2}
    (htr : R.trace = 0) (hpauli : ∀ α : Fin 3, ((axis α).matrix * R).trace = 0) : R = 0 := by
  have h0 : R 0 0 + R 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have hX : R 1 0 + R 0 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two, axis, Pauli.matrix, Matrix.vecMul, dotProduct] using hpauli 0
  have hY : -(Complex.I * R 1 0) + Complex.I * R 0 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two, axis, Pauli.matrix, Matrix.vecMul, dotProduct] using hpauli 1
  have hZ : R 0 0 + -R 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two, axis, Pauli.matrix, Matrix.vecMul, dotProduct] using hpauli 2
  ext i j
  match i, j with
  | 0, 0 => simp only [Matrix.zero_apply]; linear_combination (h0 + hZ) / 2
  | 0, 1 =>
    simp only [Matrix.zero_apply]
    linear_combination (hX - Complex.I * hY) / 2 - (R 1 0 / 2) * Complex.I_sq +
      (R 0 1 / 2) * Complex.I_sq
  | 1, 0 =>
    simp only [Matrix.zero_apply]
    linear_combination (hX + Complex.I * hY) / 2 - (R 0 1 / 2) * Complex.I_sq +
      (R 1 0 / 2) * Complex.I_sq
  | 1, 1 => simp only [Matrix.zero_apply]; linear_combination (h0 - hZ) / 2

private theorem firstSite_zeeman_eq (p : Parameters) :
    NoHigherLocalCharges.XXZAxialField.firstSite
      (NoHigherLocalCharges.XXZAxialField.zeeman
        (NoHigherLocalCharges.XXZAxialField.fieldVector p)) = t2 (axisMat p.b) 1 := by
  rw [NoHigherLocalCharges.XXZAxialField.firstSite_zeeman]
  ext s t
  simp only [axisMat, t2, NoHigherLocalCharges.XXZAxialField.pair,
    NoHigherLocalCharges.XXZAxialField.fieldVector, PauliString.toOp, Op.tensor_apply,
    Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Fin.prod_univ_two, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  have hI : Pauli.I.matrix = (1 : Mat2) := rfl
  rw [hI]
  ring

private theorem embed_shift_three_t2 (j : Fin 3) (A B : Mat2) :
    Op.embed (Chain.shift j (by decide : 2 ≤ 3)) (t2 A B) =
      match j with
      | 0 => t3 A B 1
      | 1 => t3 1 A B
      | 2 => t3 B 1 A := by
  match j with
  | 0 => exact leftBond_t2 A B
  | 1 => exact rightBond_t2 A B
  | 2 =>
    ext s t
    simp only [t2, t3, Op.embed_apply, Op.tensor_apply, Function.comp_apply,
      Fin.prod_univ_two, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    have h0 : Chain.shift (2 : Fin 3) (by decide : 2 ≤ 3) 0 = 2 := by decide
    have h1 : Chain.shift (2 : Fin 3) (by decide : 2 ≤ 3) 1 = 0 := by decide
    rw [h0, h1]
    split_ifs with h
    · have h1' : s 1 = t 1 := h 1 fun a => by match a with | 0 => decide | 1 => decide
      rw [h1', Matrix.one_apply_eq]
      simp [Matrix.vecHead, Matrix.vecTail, mul_comm]
    · push Not at h
      obtain ⟨i, hi, hne⟩ := h
      match i with
      | 0 => exact absurd h1 (hi 1)
      | 1 => simp [hne]
      | 2 => exact absurd h0 (hi 0)

private theorem bondDensity_decomp (p : Parameters) {h : Op (Fin 2) (Fin 2)}
    (hdens : IsBondDensity (periodic.family p) h) :
    ∃ M₀ M₁ : Mat2, ∃ γ : ℂ,
      M₀ + M₁ = axisMat p.b ∧
      h = bondDensity p + t2 M₀ 1 + t2 1 M₁ + γ • 1 := by
  let tr₂ : Mat2 := Matrix.of fun x y => ∑ z, h ![x, z] ![y, z]
  let tr₁ : Mat2 := Matrix.of fun x y => ∑ z, h ![z, x] ![z, y]
  let M₀ : Mat2 := (2 : ℂ)⁻¹ • (tr₂ - (tr₂.trace / 2) • 1)
  let M₁ : Mat2 := (2 : ℂ)⁻¹ • (tr₁ - (tr₁.trace / 2) • 1)
  let γ : ℂ := (tr₂.trace + tr₁.trace - h.trace) / 4
  have hM₀_tr : M₀.trace = 0 := by
    simp only [M₀, Matrix.trace_smul, Matrix.trace_sub, trace_one_mat2, smul_eq_mul]
    ring
  have hM₁_tr : M₁.trace = 0 := by
    simp only [M₁, Matrix.trace_smul, Matrix.trace_sub, trace_one_mat2, smul_eq_mul]
    ring
  have h1_t2 : (1 : Op (Fin 2) (Fin 2)) = t2 1 1 := t2_one.symm
  have hM₀_eq : t2 M₀ 1 = (2 : ℂ)⁻¹ • Op.site tr₂ 0 - (tr₂.trace / 4) • (1 : Op (Fin 2) (Fin 2)) := by
    rw [site0_eq_t2, h1_t2]
    ext s t
    simp only [M₀, t2, Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hM₁_eq : t2 1 M₁ = (2 : ℂ)⁻¹ • Op.site tr₁ 1 - (tr₁.trace / 4) • (1 : Op (Fin 2) (Fin 2)) := by
    rw [site1_eq_t2, h1_t2]
    ext s t
    simp only [M₁, t2, Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hsp : strictPart h = bondDensity p := strictPart_eq_bondDensity p hdens
  have hdecomp : h = bondDensity p + t2 M₀ 1 + t2 1 M₁ + γ • 1 := by
    rw [← hsp, hM₀_eq, hM₁_eq]
    change h = (h - (2 : ℂ)⁻¹ • Op.site tr₂ 0 - (2 : ℂ)⁻¹ • Op.site tr₁ 1 +
        (h.trace / (2 : ℂ) ^ 2) • 1) +
      ((2 : ℂ)⁻¹ • Op.site tr₂ 0 - (tr₂.trace / 4) • 1) +
      ((2 : ℂ)⁻¹ • Op.site tr₁ 1 - (tr₁.trace / 4) • 1) +
      ((tr₂.trace + tr₁.trace - h.trace) / 4) • 1
    ext s t
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  -- Compare N = 3 translation sums to get M₀ + M₁ = axisMat p.b
  have h3 : Chain.translationSum .periodic (by decide : 2 ≤ 3) h =
      Chain.translationSum .periodic (by decide : 2 ≤ 3) (hokkyoDensity p) :=
    (hdens.2 3 (by change 2 ≤ 3; decide) (by decide)).trans
      ((hokkyoDensity_isBondDensity p).2 3 (by change 2 ≤ 3; decide) (by decide)).symm
  have hdiff : h - hokkyoDensity p = t2 (M₀ - axisMat p.b) 1 + t2 1 M₁ + γ • 1 := by
    rw [hdecomp, hokkyoDensity, firstSite_zeeman_eq]
    ext s t
    simp only [t2, Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hsum0 : Chain.translationSum .periodic (by decide : 2 ≤ 3) (h - hokkyoDensity p) = 0 := by
    simp only [Chain.translationSum, Op.embed_sub, Finset.sum_sub_distrib, sub_eq_zero]
    exact h3
  set R : Mat2 := M₀ + M₁ - axisMat p.b
  have hR_sum : t3 R 1 1 + t3 1 R 1 + t3 1 1 R + (3 * γ) • t3 1 1 1 = 0 := by
    rw [hdiff] at hsum0
    simp only [Chain.translationSum, Boundary.starts, Fin.sum_univ_three, Op.embed_add,
      Op.embed_smul, h1_t2, embed_shift_three_t2] at hsum0
    have hR1 : t3 (M₀ - axisMat p.b) 1 1 + t3 M₁ 1 1 = t3 R 1 1 := by
      rw [← t3_add_fst]; congr 1; dsimp [R]; abel
    have hR2 : t3 1 (M₀ - axisMat p.b) 1 + t3 1 M₁ 1 = t3 1 R 1 := by
      rw [← t3_add_snd]; congr 1; dsimp [R]; abel
    have hR3 : t3 1 1 (M₀ - axisMat p.b) + t3 1 1 M₁ = t3 1 1 R := by
      rw [← t3_add_thd]; congr 1; dsimp [R]; abel
    have h3g : γ • t3 1 1 1 + γ • t3 1 1 1 + γ • t3 1 1 1 = (3 * γ) • t3 1 1 1 := by
      rw [← add_smul, ← add_smul]; ring_nf
    calc
      t3 R 1 1 + t3 1 R 1 + t3 1 1 R + (3 * γ) • t3 1 1 1
          = (t3 (M₀ - axisMat p.b) 1 1 + t3 1 M₁ 1 + γ • t3 1 1 1) +
            (t3 1 (M₀ - axisMat p.b) 1 + t3 1 1 M₁ + γ • t3 1 1 1) +
            (t3 1 1 (M₀ - axisMat p.b) + t3 M₁ 1 1 + γ • t3 1 1 1) := by
            rw [← hR1, ← hR2, ← hR3, ← h3g]; abel
      _ = 0 := hsum0
  have hR_tr : R.trace = 0 := by
    simp only [R, Matrix.trace_sub, Matrix.trace_add, hM₀_tr, hM₁_tr, trace_axisMat, add_zero, sub_zero]
  have hR_pauli (α : Fin 3) : ((axis α).matrix * R).trace = 0 := by
    have hmul := congrArg (fun X => (t3 (axis α).matrix 1 1 * X).trace) hR_sum
    simp only [mul_add, Matrix.mul_smul, t3_mul, mul_one, one_mul, Matrix.trace_add,
      Matrix.trace_smul, mul_zero, Matrix.trace_zero, trace_t3, trace_axis, hR_tr,
      trace_one_mat2] at hmul
    linear_combination hmul / 4
  have hR0 : R = 0 := mat2_eq_zero_of_traces hR_tr hR_pauli
  exact ⟨M₀, M₁, γ, sub_eq_zero.mp hR0, hdecomp⟩

/-! ### Main theorem on `isingMixed` -/

private theorem isingMixed_nonempty : ∃ p : Parameters, isingMixed p := by
  let p : Parameters := ⟨ezOuter, ![1, 0, 1]⟩
  refine ⟨p, ezOuter_isSymm, ezOuter_rank, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    have h0 := congrFun hv 0
    simp [p, ezOuter, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply] at h0
  · intro hperp
    have h := hperp ![0, 0, 1]
    simp [p, ezOuter, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_three] at h

public theorem periodicIsingMixed :
    Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition.periodic.isingMixed where
  nonempty := isingMixed_nonempty
  applicable (p : Parameters) _ :=
    ⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      hokkyoDensity p, hokkyoDensity_isBondDensity p⟩
  satisfies (p : Parameters) hp := by
    rcases hp with ⟨hsymm, hrank, hnotIn, hnotPerp⟩
    have sym : ∀ i j, p.J i j = p.J j i := symmetric_iff_entries.mp hsymm
    have minors := rank_le_one_iff_minors.mp hrank.le
    obtain ⟨i, j, entry⟩ := rank_pos_iff_entry.mp (by omega : 0 < p.J.rank)
    have hdiag : p.J i i ≠ 0 := by
      intro zero
      have e := minors i j i j
      rw [zero, zero_mul, sym j i] at e
      exact entry (mul_self_eq_zero.mp e.symm)
    let c : ℝ := 1 / p.J i i
    let u : Fin 3 → ℝ := fun k => p.J i k
    have hc : c ≠ 0 := one_div_ne_zero hdiag
    have hJ (k l : Fin 3) : p.J k l = c * u k * u l := by
      have e := minors i k i l
      rw [sym k i] at e
      dsimp [c, u]
      field_simp
      linear_combination e
    have hu2_pos : 0 < dotProduct u u := by
      have hui : u i ≠ 0 := hdiag
      have hsq : 0 < u i * u i := mul_self_pos.mpr hui
      have h0 : 0 ≤ u 0 * u 0 := mul_self_nonneg (u 0)
      have h1 : 0 ≤ u 1 * u 1 := mul_self_nonneg (u 1)
      have h2 : 0 ≤ u 2 * u 2 := mul_self_nonneg (u 2)
      have hsum : dotProduct u u = u 0 * u 0 + u 1 * u 1 + u 2 * u 2 := by
        simp [dotProduct, Fin.sum_univ_three]
      rw [hsum]
      match i with
      | 0 => linarith
      | 1 => linarith
      | 2 => linarith
    have hu2_ne : dotProduct u u ≠ 0 := ne_of_gt hu2_pos
    let a : ℝ := dotProduct u p.b / dotProduct u u
    let v : Fin 3 → ℝ := fun k => p.b k - a * u k
    have ha : a ≠ 0 := by
      intro ha0
      have hub : dotProduct u p.b = 0 := by
        have := div_eq_zero_iff.mp ha0
        exact this.resolve_right hu2_ne
      apply hnotPerp
      intro w
      have hw : dotProduct (p.J.mulVec w) p.b = c * dotProduct u w * dotProduct u p.b := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hJ]
        ring
      rw [hw, hub, mul_zero]
    have huv : dotProduct u v = 0 := by
      have h1 : dotProduct u v = dotProduct u p.b - a * dotProduct u u := by
        simp only [dotProduct, v, Fin.sum_univ_three]
        ring
      rw [h1]
      dsimp [a]
      field_simp
      ring
    have hv2_ne : dotProduct v v ≠ 0 := by
      intro hv0
      have hsum : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using hv0
      have hv_zero (k : Fin 3) : v k = 0 := by
        have h0 := mul_self_nonneg (v 0)
        have h1 := mul_self_nonneg (v 1)
        have h2 := mul_self_nonneg (v 2)
        match k with
        | 0 => exact mul_self_eq_zero.mp (by linarith)
        | 1 => exact mul_self_eq_zero.mp (by linarith)
        | 2 => exact mul_self_eq_zero.mp (by linarith)
      apply hnotIn
      refine ⟨(a / (c * dotProduct u u)) • u, funext fun k => ?_⟩
      have hbk : p.b k = a * u k := sub_eq_zero.mp (hv_zero k)
      have hmul : p.J.mulVec ((a / (c * dotProduct u u)) • u) k =
          (c * (a / (c * dotProduct u u)) * dotProduct u u) * u k := by
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, hJ]
        ring
      rw [hmul, hbk]
      have hden : c * dotProduct u u ≠ 0 := mul_ne_zero hc hu2_ne
      field_simp
    have hbond : bondDensity p = (c : ℂ) • t2 (axisMat u) (axisMat u) := by
      ext s t
      simp only [bondDensity, PauliString.toOp, t2, axisMat, hJ, Matrix.sum_apply,
        Matrix.add_apply, Matrix.smul_apply, Op.tensor_apply, Fin.prod_univ_two, Fin.sum_univ_three,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul]
      ring
    have hfield : axisMat p.b = (a : ℂ) • axisMat u + axisMat v := by
      ext i j
      simp only [axisMat, v, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
        Fin.sum_univ_three, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    -- Now refute `ReshetikhinCondition.Satisfies (periodic.family p)`
    rintro ⟨h, hdens, K, hloc⟩
    let h' : Op (Fin 2) (Fin 2) := h
    let K' : Op (Fin 2) (Fin 2) := K
    obtain ⟨M₀, M₁, γ, hsum, hdecomp⟩ := bondDensity_decomp p hdens
    rw [hbond] at hdecomp
    rw [hfield] at hsum
    have hS : (axisMat u).trace = 0 := trace_axisMat u
    have hV : (axisMat v).trace = 0 := trace_axisMat v
    have hanti : axisMat u * axisMat v + axisMat v * axisMat u = 0 := by
      rw [axisMat_mul_add_swap, huv]; simp
    have hval := trace_testOp_reshetikhin (c := (c : ℂ)) (a := (a : ℂ)) (γ := γ)
      (u2 := ((dotProduct u u : ℝ) : ℂ)) (v2 := ((dotProduct v v : ℝ) : ℂ))
      hS hV (axisMat_sq u) (axisMat_sq v) hanti hsum
    dsimp only at hval
    rw [← (hdecomp : h' = _)] at hval
    have hzero : (testOp (axisMat u) (axisMat v) *
        ⁅leftBond h' + rightBond h', ⁅leftBond h', rightBond h'⁆⁆).trace = 0 := by
      have hloc' : ⁅leftBond h' + rightBond h', ⁅leftBond h', rightBond h'⁆⁆ =
          rightBond K' - leftBond K' := hloc
      rw [hloc']
      exact trace_testOp_telescope hS hV K'
    rw [hzero] at hval
    have hne : (32 : ℂ) * (c : ℂ) * (a : ℂ) * ((dotProduct u u : ℝ) : ℂ) ^ 2 *
        ((dotProduct v v : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hc))
            (Complex.ofReal_ne_zero.mpr ha))
          (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hu2_ne)))
        (Complex.ofReal_ne_zero.mpr hv2_ne)
    exact hne hval.symm

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinCondition
