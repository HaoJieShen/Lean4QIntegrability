module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField.Field
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Density
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Coordinate-free proofs of `ReshetikhinCondition` on the periodic `xyzZeroField` and
`xyNormalField` subdomains of `SpinHalfNearestNeighbor`. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity LocalIdentity leftBond rightBond)
open NoHigherLocalCharges.XYZZeroField
  (couplings exchange bond_commutator exchange_localIdentity leftBond_exchange rightBond_exchange
    leftBond_pair rightBond_pair leftBond_sum rightBond_sum axis_zero axis_one axis_two
    hamiltonian_eq_translationSum triple cross)
open NoHigherLocalCharges.XXZAxialField (fieldVector)
open Results.XXZ.NoHigherLocalCharges.ZeroField (word word_mul leftBond_smul rightBond_smul)

private theorem couplings_isSymm {p : Parameters} (h : p.J.IsSymm) : (couplings p).IsSymm := by
  ext i j
  exact congrArg Complex.ofReal (h.apply i j)

private theorem isHermitian_real_smul {d N : ℕ} (r : ℝ) {A : Op (Fin d) (Fin N)}
    (h : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, h.eq, Complex.star_def, Complex.conj_ofReal]

private noncomputable def sitePairLeft (β : Fin 3 → ℂ) : Op (Fin 2) (Fin 2) :=
  ∑ α, β α • PauliWord.matrix ![axis α, .I]

private noncomputable def sitePairRight (β : Fin 3 → ℂ) : Op (Fin 2) (Fin 2) :=
  ∑ α, β α • PauliWord.matrix ![.I, axis α]

private noncomputable def symmFieldDensity (p : Parameters) : Op (Fin 2) (Fin 2) :=
  bondDensity p + ((1 / 2 : ℂ)) • (sitePairLeft (fieldVector p) + sitePairRight (fieldVector p))

private theorem symmFieldDensity_isHermitian (p : Parameters) :
    (symmFieldDensity p).IsHermitian := by
  have hL : (sitePairLeft (fieldVector p)).IsHermitian := by
    rw [Matrix.IsHermitian, sitePairLeft, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun α _ =>
      (isHermitian_real_smul (p.b α) (PauliString.toOp_isHermitian _)).eq
  have hR : (sitePairRight (fieldVector p)).IsHermitian := by
    rw [Matrix.IsHermitian, sitePairRight, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun α _ =>
      (isHermitian_real_smul (p.b α) (PauliString.toOp_isHermitian _)).eq
  have hhalf : ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [symmFieldDensity, hhalf]
  exact (bondDensity_isHermitian p).add (isHermitian_real_smul (1 / 2 : ℝ) (hL.add hR))

private theorem shift_zero_eq {N : ℕ} (h₂ : 2 ≤ N) (j : Fin N) :
    Chain.shift j h₂ 0 = j := by
  ext
  change (j.val + 0) % N = j.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt j.isLt]

private theorem shift_one_eq {N : ℕ} (h₂ : 2 ≤ N) (j : Fin N) :
    Chain.shift j h₂ 1 = Chain.offset j 1 := rfl

private theorem embed_site_pairLeft {N : ℕ} (h₂ : 2 ≤ N) (j : Fin N) (a : Pauli) :
    Op.embed (Chain.shift j h₂) (PauliWord.matrix ![a, .I]) = Op.site a.matrix j := by
  let w : PauliWord N := fun i => if i = j then a else .I
  have hs0 : Chain.shift j h₂ 0 = j := shift_zero_eq h₂ j
  have hs1 : Chain.shift j h₂ 1 = Chain.offset j 1 := shift_one_eq h₂ j
  have hne : Chain.offset j 1 ≠ j := by
    simpa only [hs0, hs1] using (Chain.shift j h₂).injective.ne (by decide : (1 : Fin 2) ≠ 0)
  have h : Op.embed (Chain.shift j h₂) (PauliWord.matrix ![a, .I]) = w.matrix := by
    refine PauliWord.embed_matrix (Chain.shift j h₂) ![a, .I] w (fun k => ?_) (fun i hi => ?_)
    · fin_cases k
      · simp [w, hs0]
      · simp [w, hs1, hne]
    · have hij : i ≠ j := fun heq => hi ⟨0, hs0.trans heq.symm⟩
      simp [w, hij]
  rw [h]
  simp only [PauliWord.matrix, PauliString.toOp, Op.site]
  congr 1; funext i
  by_cases hi : i = j <;> simp [w, hi, Pauli.matrix]

private theorem embed_site_pairRight {N : ℕ} (h₂ : 2 ≤ N) (j : Fin N) (a : Pauli) :
    Op.embed (Chain.shift j h₂) (PauliWord.matrix ![.I, a]) = Op.site a.matrix (Chain.offset j 1) := by
  let w : PauliWord N := fun i => if i = Chain.offset j 1 then a else .I
  have hs0 : Chain.shift j h₂ 0 = j := shift_zero_eq h₂ j
  have hs1 : Chain.shift j h₂ 1 = Chain.offset j 1 := shift_one_eq h₂ j
  have hne : j ≠ Chain.offset j 1 := by
    simpa only [hs0, hs1] using (Chain.shift j h₂).injective.ne (by decide : (0 : Fin 2) ≠ 1)
  have h : Op.embed (Chain.shift j h₂) (PauliWord.matrix ![.I, a]) = w.matrix := by
    refine PauliWord.embed_matrix (Chain.shift j h₂) ![.I, a] w (fun k => ?_) (fun i hi => ?_)
    · fin_cases k
      · simp [w, hs0, hne]
      · simp [w, hs1]
    · have hij : i ≠ Chain.offset j 1 := fun heq => hi ⟨1, hs1.trans heq.symm⟩
      simp [w, hij]
  rw [h]
  simp only [PauliWord.matrix, PauliString.toOp, Op.site]
  congr 1; funext i
  by_cases hi : i = Chain.offset j 1 <;> simp [w, hi, Pauli.matrix]

private theorem sum_offset_one {N : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin N → α) :
    ∑ j : Fin N, f (Chain.offset j 1) = ∑ j : Fin N, f j := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · have : NeZero N := ⟨Nat.ne_of_gt hpos⟩
    let e : Fin N ≃ Fin N :=
      { toFun := fun j => Chain.offset j 1
        invFun := fun j => Chain.offset j (N - 1)
        left_inv := fun j => by
          ext
          simp only [Chain.offset_val, Nat.mod_add_mod]
          have hj := j.isLt
          have h : j.val + 1 + (N - 1) = j.val + N := by omega
          rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        right_inv := fun j => by
          ext
          simp only [Chain.offset_val, Nat.mod_add_mod]
          have hj := j.isLt
          have h : j.val + (N - 1) + 1 = j.val + N := by omega
          rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem symmFieldDensity_isBondDensity (p : Parameters) :
    IsBondDensity (periodic.family p) (symmFieldDensity p) := by
  refine ⟨symmFieldDensity_isHermitian p, fun N _ h₂ => ?_⟩
  change Chain.translationSum .periodic h₂ (symmFieldDensity p) = hamiltonian .periodic p N
  rw [hamiltonian, dite_eq_left h₂, symmFieldDensity]
  simp only [Chain.translationSum, Boundary.starts, Finset.sum_add_distrib, Op.embed_add,
    Op.embed_smul, sitePairLeft, sitePairRight, Op.embed_sum, embed_site_pairLeft,
    embed_site_pairRight, ← Finset.smul_sum, fieldVector]
  congr 1
  rw [Finset.sum_comm, show (∑ j : Fin N, ∑ α : Fin 3, (p.b α : ℂ) • Op.site (axis α).matrix (Chain.offset j 1)) =
      ∑ α : Fin 3, ∑ j : Fin N, (p.b α : ℂ) • Op.site (axis α).matrix (Chain.offset j 1) by
    exact Finset.sum_comm]
  simp_rw [← Finset.smul_sum, sum_offset_one]
  rw [← two_smul ℂ, smul_smul]
  norm_num

private noncomputable def F0 (β : Fin 3 → ℂ) : Op (Fin 2) (Fin 3) :=
  ∑ α, β α • word (axis α) .I .I

private noncomputable def F1 (β : Fin 3 → ℂ) : Op (Fin 2) (Fin 3) :=
  ∑ α, β α • word .I (axis α) .I

private noncomputable def F2 (β : Fin 3 → ℂ) : Op (Fin 2) (Fin 3) :=
  ∑ α, β α • word .I .I (axis α)

private theorem leftBond_sitePairLeft (β : Fin 3 → ℂ) :
    leftBond (sitePairLeft β) = F0 β := by
  rw [sitePairLeft, leftBond_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [leftBond_smul, leftBond_pair]

private theorem leftBond_sitePairRight (β : Fin 3 → ℂ) :
    leftBond (sitePairRight β) = F1 β := by
  rw [sitePairRight, leftBond_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [leftBond_smul, leftBond_pair]

private theorem rightBond_sitePairLeft (β : Fin 3 → ℂ) :
    rightBond (sitePairLeft β) = F1 β := by
  rw [sitePairLeft, rightBond_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [rightBond_smul, rightBond_pair]

private theorem rightBond_sitePairRight (β : Fin 3 → ℂ) :
    rightBond (sitePairRight β) = F2 β := by
  rw [sitePairRight, rightBond_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [rightBond_smul, rightBond_pair]

private theorem op_add_lie {A B C : Op (Fin 2) (Fin 3)} : ⁅A + B, C⁆ = ⁅A, C⁆ + ⁅B, C⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]; abel

private theorem op_lie_add {A B C : Op (Fin 2) (Fin 3)} : ⁅A, B + C⁆ = ⁅A, B⁆ + ⁅A, C⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]; abel

private theorem op_smul_lie {c : ℂ} {A B : Op (Fin 2) (Fin 3)} : ⁅c • A, B⁆ = c • ⁅A, B⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

private theorem op_lie_smul {c : ℂ} {A B : Op (Fin 2) (Fin 3)} : ⁅A, c • B⁆ = c • ⁅A, B⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

private theorem lie_fields_zero (β : Fin 3 → ℂ) :
    ⁅F0 β + F1 β, F1 β + F2 β⁆ = 0 := by
  simp only [F0, F1, F2, Fin.sum_univ_three, axis_zero, axis_one, axis_two, Ring.lie_def,
    mul_add, add_mul, smul_mul_assoc, mul_smul_comm, word_mul, Pauli.phase, Pauli.combine]
  module

private theorem lie_uL_F2_zero (A : Matrix (Fin 3) (Fin 3) ℂ) (β : Fin 3 → ℂ) :
    ⁅leftBond (exchange A), F2 β⁆ = 0 := by
  rw [leftBond_exchange]
  simp only [F2, Fin.sum_univ_three, axis_zero, axis_one, axis_two, Ring.lie_def,
    mul_add, add_mul, smul_mul_assoc, mul_smul_comm, word_mul, Pauli.phase, Pauli.combine]
  module

private theorem lie_F0_uR_zero (A : Matrix (Fin 3) (Fin 3) ℂ) (β : Fin 3 → ℂ) :
    ⁅F0 β, rightBond (exchange A)⁆ = 0 := by
  rw [rightBond_exchange]
  simp only [F0, Fin.sum_univ_three, axis_zero, axis_one, axis_two, Ring.lie_def,
    mul_add, add_mul, smul_mul_assoc, mul_smul_comm, word_mul, Pauli.phase, Pauli.combine]
  module

private theorem lie_uL_F1 (A : Matrix (Fin 3) (Fin 3) ℂ) (β : Fin 3 → ℂ) :
    ⁅leftBond (exchange A), F1 β⁆ =
      (2 * Complex.I) • ∑ a, ∑ e, cross (A a) β e • word (axis a) (axis e) .I := by
  rw [leftBond_exchange]
  simp only [F1, Fin.sum_univ_three, axis_zero, axis_one, axis_two, cross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Ring.lie_def, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    word_mul, Pauli.phase, Pauli.combine]
  module

private theorem lie_F1_uR (A : Matrix (Fin 3) (Fin 3) ℂ) (β : Fin 3 → ℂ) :
    ⁅F1 β, rightBond (exchange A)⁆ =
      (2 * Complex.I) • ∑ e, ∑ d, cross β (fun c => A c d) e • word .I (axis e) (axis d) := by
  rw [rightBond_exchange]
  simp only [F1, Fin.sum_univ_three, axis_zero, axis_one, axis_two, cross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Ring.lie_def, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    word_mul, Pauli.phase, Pauli.combine]
  module

private theorem order1_identity {A : Matrix (Fin 3) (Fin 3) ℂ} {β : Fin 3 → ℂ}
    (symm : A.IsSymm) (hnorm : A.mulVec β = 0) :
    ⁅((1 / 2 : ℂ)) • (F0 β + (2 : ℂ) • F1 β + F2 β), ⁅leftBond (exchange A), rightBond (exchange A)⁆⁆ +
      ⁅leftBond (exchange A) + rightBond (exchange A),
        ((1 / 2 : ℂ)) • (⁅leftBond (exchange A), F1 β⁆ + ⁅F1 β, rightBond (exchange A)⁆)⁆ =
      (2 * (A.trace ^ 2 - (A * A).trace)) • (F2 β - F0 β) := by
  have h₁₀ : A 1 0 = A 0 1 := symm.apply 0 1
  have h₂₀ : A 2 0 = A 0 2 := symm.apply 0 2
  have h₂₁ : A 2 1 = A 1 2 := symm.apply 1 2
  have hb0 : A 0 0 * β 0 + A 0 1 * β 1 + A 0 2 * β 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hnorm 0
  have hb1 : A 0 1 * β 0 + A 1 1 * β 1 + A 1 2 * β 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h₁₀] using congrFun hnorm 1
  have hb2 : A 0 2 * β 0 + A 1 2 * β 1 + A 2 2 * β 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h₂₀, h₂₁] using congrFun hnorm 2
  rw [bond_commutator, lie_uL_F1, lie_F1_uR, leftBond_exchange, rightBond_exchange]
  simp only [F0, F1, F2, Fin.sum_univ_three, axis_zero, axis_one, axis_two, triple, cross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, h₁₀, h₂₀, h₂₁]
  simp only [Ring.lie_def, mul_add, add_mul, mul_sub, smul_add, smul_sub,
    smul_mul_assoc, mul_smul_comm, word_mul, Pauli.phase, Pauli.combine]
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> grind

private theorem order2_identity {A : Matrix (Fin 3) (Fin 3) ℂ} {β : Fin 3 → ℂ}
    (symm : A.IsSymm) (hnorm : A.mulVec β = 0) :
    let b2 : ℂ := ∑ k, β k * β k
    let M2 : Matrix (Fin 3) (Fin 3) ℂ :=
      (3 * b2) • A - A.trace • (b2 • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Matrix.vecMulVec β β)
    ⁅((1 / 2 : ℂ)) • (F0 β + (2 : ℂ) • F1 β + F2 β),
      ((1 / 2 : ℂ)) • (⁅leftBond (exchange A), F1 β⁆ + ⁅F1 β, rightBond (exchange A)⁆)⁆ =
      rightBond (exchange M2) - leftBond (exchange M2) := by
  intro b2 M2
  have h₁₀ : A 1 0 = A 0 1 := symm.apply 0 1
  have h₂₀ : A 2 0 = A 0 2 := symm.apply 0 2
  have h₂₁ : A 2 1 = A 1 2 := symm.apply 1 2
  have hb0 : A 0 0 * β 0 + A 0 1 * β 1 + A 0 2 * β 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hnorm 0
  have hb1 : A 0 1 * β 0 + A 1 1 * β 1 + A 1 2 * β 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h₁₀] using congrFun hnorm 1
  have hb2 : A 0 2 * β 0 + A 1 2 * β 1 + A 2 2 * β 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h₂₀, h₂₁] using congrFun hnorm 2
  rw [lie_uL_F1, lie_F1_uR, rightBond_exchange, leftBond_exchange]
  simp only [M2, b2, F0, F1, F2, Fin.sum_univ_three, axis_zero, axis_one, axis_two, cross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.sub_apply, Matrix.smul_apply, Matrix.trace, Matrix.diag_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul,
    h₁₀, h₂₀, h₂₁]
  simp only [Ring.lie_def, mul_add, add_mul, smul_add,
    smul_mul_assoc, mul_smul_comm, word_mul, Pauli.phase, Pauli.combine]
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> grind

/-- Coordinate-free Reshetikhin local identity for any symmetric exchange `A` with normal
field `A.mulVec β = 0` under the symmetric bond split. -/
private theorem symmNormal_localIdentity {A : Matrix (Fin 3) (Fin 3) ℂ} {β : Fin 3 → ℂ}
    (symm : A.IsSymm) (hnorm : A.mulVec β = 0) :
    let b2 : ℂ := ∑ k, β k * β k
    let trA : ℂ := A.trace
    let trA2 : ℂ := (A * A).trace
    let M0 : Matrix (Fin 3) (Fin 3) ℂ := (4 : ℂ) • (trA2 • A - A * A * A)
    let M2 : Matrix (Fin 3) (Fin 3) ℂ :=
      (3 * b2) • A - trA • (b2 • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Matrix.vecMulVec β β)
    let K : Op (Fin 2) (Fin 2) :=
      exchange (M0 + M2) + (2 * (trA ^ 2 - trA2)) • (sitePairLeft β + sitePairRight β)
    LocalIdentity (exchange A + ((1 / 2 : ℂ)) • (sitePairLeft β + sitePairRight β)) K := by
  intro b2 trA trA2 M0 M2 K
  have h0 := exchange_localIdentity symm
  have h1 := order1_identity symm hnorm
  have h2 := order2_identity symm hnorm
  have hff := lie_fields_zero β
  have huF2 := lie_uL_F2_zero A β
  have hF0u := lie_F0_uR_zero A β
  have hsumF : ((1 / 2 : ℂ)) • (F0 β + F1 β) + ((1 / 2 : ℂ)) • (F1 β + F2 β) =
      ((1 / 2 : ℂ)) • (F0 β + (2 : ℂ) • F1 β + F2 β) := by module
  have hex_add : exchange (M0 + M2) = exchange M0 + exchange M2 := by
    simp only [exchange, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  rw [LocalIdentity]
  simp only [K, hex_add, leftBond, rightBond, Op.embed_add, Op.embed_smul]
  change ⁅leftBond (exchange A) + ((1 / 2 : ℂ)) • (leftBond (sitePairLeft β) + leftBond (sitePairRight β)) +
      (rightBond (exchange A) + ((1 / 2 : ℂ)) • (rightBond (sitePairLeft β) + rightBond (sitePairRight β))),
    ⁅leftBond (exchange A) + ((1 / 2 : ℂ)) • (leftBond (sitePairLeft β) + leftBond (sitePairRight β)),
      rightBond (exchange A) + ((1 / 2 : ℂ)) • (rightBond (sitePairLeft β) + rightBond (sitePairRight β))⁆⁆ =
    (rightBond (exchange M0) + rightBond (exchange M2) +
      (2 * (trA ^ 2 - trA2)) • (rightBond (sitePairLeft β) + rightBond (sitePairRight β))) -
    (leftBond (exchange M0) + leftBond (exchange M2) +
      (2 * (trA ^ 2 - trA2)) • (leftBond (sitePairLeft β) + leftBond (sitePairRight β)))
  rw [leftBond_sitePairLeft, leftBond_sitePairRight, rightBond_sitePairLeft, rightBond_sitePairRight]
  have hinner : ⁅leftBond (exchange A) + ((1 / 2 : ℂ)) • (F0 β + F1 β),
      rightBond (exchange A) + ((1 / 2 : ℂ)) • (F1 β + F2 β)⁆ =
      ⁅leftBond (exchange A), rightBond (exchange A)⁆ +
      ((1 / 2 : ℂ)) • (⁅leftBond (exchange A), F1 β⁆ + ⁅F1 β, rightBond (exchange A)⁆) := by
    rw [op_add_lie, op_lie_add, op_lie_add, op_lie_smul, op_smul_lie, op_smul_lie, op_lie_smul,
      hff, smul_zero, smul_zero, add_zero, op_lie_add, huF2, add_zero, op_add_lie, hF0u,
      zero_add, add_assoc, ← smul_add]
  have houter : leftBond (exchange A) + ((1 / 2 : ℂ)) • (F0 β + F1 β) +
      (rightBond (exchange A) + ((1 / 2 : ℂ)) • (F1 β + F2 β)) =
      (leftBond (exchange A) + rightBond (exchange A)) +
      ((1 / 2 : ℂ)) • (F0 β + (2 : ℂ) • F1 β + F2 β) := by
    rw [← hsumF]; abel
  rw [hinner, houter, op_add_lie, op_lie_add, op_lie_add]
  have hr0 : ⁅leftBond (exchange A) + rightBond (exchange A),
      ⁅leftBond (exchange A), rightBond (exchange A)⁆⁆ =
      rightBond (exchange M0) - leftBond (exchange M0) := h0
  rw [hr0]
  have hr1 : ⁅((1 / 2 : ℂ)) • (F0 β + (2 : ℂ) • F1 β + F2 β),
      ⁅leftBond (exchange A), rightBond (exchange A)⁆⁆ +
    ⁅leftBond (exchange A) + rightBond (exchange A),
      ((1 / 2 : ℂ)) • (⁅leftBond (exchange A), F1 β⁆ + ⁅F1 β, rightBond (exchange A)⁆)⁆ =
      (2 * (trA ^ 2 - trA2)) • (F2 β - F0 β) := h1
  have hr2 : ⁅((1 / 2 : ℂ)) • (F0 β + (2 : ℂ) • F1 β + F2 β),
      ((1 / 2 : ℂ)) • (⁅leftBond (exchange A), F1 β⁆ + ⁅F1 β, rightBond (exchange A)⁆)⁆ =
      rightBond (exchange M2) - leftBond (exchange M2) := h2
  rw [hr2]
  have hFdiff : (F1 β + F2 β) - (F0 β + F1 β) = F2 β - F0 β := by abel
  calc
    (rightBond (exchange M0) - leftBond (exchange M0) +
      ⁅leftBond (exchange A) + rightBond (exchange A),
        ((1 / 2 : ℂ)) • (⁅leftBond (exchange A), F1 β⁆ + ⁅F1 β, rightBond (exchange A)⁆)⁆) +
    (⁅((1 / 2 : ℂ)) • (F0 β + (2 : ℂ) • F1 β + F2 β),
        ⁅leftBond (exchange A), rightBond (exchange A)⁆⁆ +
      (rightBond (exchange M2) - leftBond (exchange M2)))
      = (rightBond (exchange M0) - leftBond (exchange M0)) +
        (rightBond (exchange M2) - leftBond (exchange M2)) +
        (⁅((1 / 2 : ℂ)) • (F0 β + (2 : ℂ) • F1 β + F2 β),
          ⁅leftBond (exchange A), rightBond (exchange A)⁆⁆ +
        ⁅leftBond (exchange A) + rightBond (exchange A),
          ((1 / 2 : ℂ)) • (⁅leftBond (exchange A), F1 β⁆ + ⁅F1 β, rightBond (exchange A)⁆)⁆) := by abel
    _ = (rightBond (exchange M0) - leftBond (exchange M0)) +
        (rightBond (exchange M2) - leftBond (exchange M2)) +
        (2 * (trA ^ 2 - trA2)) • (F2 β - F0 β) := by rw [hr1]
    _ = (rightBond (exchange M0) + rightBond (exchange M2) +
          (2 * (trA ^ 2 - trA2)) • (F1 β + F2 β)) -
        (leftBond (exchange M0) + leftBond (exchange M2) +
          (2 * (trA ^ 2 - trA2)) • (F0 β + F1 β)) := by
      rw [← hFdiff, smul_sub]; abel

public theorem periodicXYZZeroField :
    Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition.periodic.xyzZeroField where
  nonempty := NoHigherLocalCharges.periodicXYZZeroField.nonempty
  applicable (p : Parameters) _ :=
    ⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      symmFieldDensity p, symmFieldDensity_isBondDensity p⟩
  satisfies (p : Parameters) hp := by
    refine ⟨bondDensity p, ⟨bondDensity_isHermitian p, fun N _ h₂ =>
      (hamiltonian_eq_translationSum hp.2.2.2 h₂).symm⟩, _,
      exchange_localIdentity (couplings_isSymm hp.1)⟩

private theorem xyNormal_nonempty : ∃ p : Parameters, xyNormalField p := by
  let p : Parameters := ⟨Matrix.diagonal ![1, 1, 0], ![0, 0, 1]⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · exact symmetric_iff_entries.mpr fun i j => by fin_cases i <;> fin_cases j <;> simp [p]
  · have hset : (Finset.univ.filter fun i : Fin 3 => (![(1 : ℝ), 1, 0] i ≠ 0)) = {0, 1} := by
      ext i; fin_cases i <;> simp
    rw [show p.J = Matrix.diagonal ![(1 : ℝ), 1, 0] from rfl, Matrix.rank_diagonal,
      Fintype.card_subtype, hset]
    decide
  · funext i; fin_cases i <;> simp [p, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

public theorem periodicXYNormalField :
    Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition.periodic.xyNormalField where
  nonempty := xyNormal_nonempty
  applicable (p : Parameters) _ :=
    ⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      symmFieldDensity p, symmFieldDensity_isBondDensity p⟩
  satisfies (p : Parameters) hp := by
    have hnorm : (couplings p).mulVec (fieldVector p) = 0 := by
      funext i
      have hi := congrFun hp.2.2 i
      simp only [couplings, fieldVector, Matrix.mulVec, dotProduct, Pi.zero_apply] at hi ⊢
      have := congrArg Complex.ofReal hi
      simpa using this
    exact ⟨symmFieldDensity p, symmFieldDensity_isBondDensity p, _,
      symmNormal_localIdentity (couplings_isSymm hp.1) hnorm⟩

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinCondition
