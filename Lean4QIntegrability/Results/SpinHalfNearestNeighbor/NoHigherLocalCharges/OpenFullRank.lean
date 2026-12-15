module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges
import Lean4QIntegrability.Criteria.NoHigherLocalCharges.Examples
import Lean4QIntegrability.Knowledge.Pauli.Locality
import Lean4QIntegrability.Knowledge.Pauli.Window
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial.RealFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.PhysicalTransfer
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.RealFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Conjugation
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.OrientedFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Density
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Open free-end Grabowski–Mathieu range-4 local conserved charges refuting `NoHigherLocalCharges`
on all four full-rank integrable subdomains of `SpinHalfNearestNeighbor`:

* `xyzZeroField` (`J = diag(J_x, J_y, J_z)`, `b = 0`),
* `xxzAxialField` (`J = diag(J_⊥, J_⊥, J_∥)`, axial field `b_z Z`),
* `xxx` (`J = a I`, arbitrary uniform field `b`), and
* `chiralFullRankAxial` (normal full-rank nonsymmetric `J`, axial field `b`, reduced to
  `xxzAxialField` on open chains via a site-dependent single-site diagonal unitary without
  any boundary seam).

For arbitrary nonzero principal exchanges `(J_x, J_y, J_z)` and every chain length `N ≥ 4`, the
exact three-term charge

`Q_N^{(4)} = ∑_{j=0}^{N-4} [h_j, [h_{j+1}, h_{j+2}]]`
`            - 4 J_x J_y J_z ∑_{j=0}^{N-3} (X_j X_{j+2} + Y_j Y_{j+2} + Z_j Z_{j+2})`
`            + ∑_{j=1}^{N-3} K_j`

with `K_j = 4 J_x (J_y^2 + J_z^2) X_j X_{j+1} + 4 J_y (J_z^2 + J_x^2) Y_j Y_{j+1} + 4 J_z (J_x^2 + J_y^2) Z_j Z_{j+1}`
commutes with the open exchange Hamiltonian with zero boundary remainder, commutes with `∑_j Z_j`
whenever `J_x = J_y`, has range at most `4`, and has `X_0 Z_1 Z_2 X_3` coefficient
`4 J_x^2 J_y ≠ 0`, proving its range strictly exceeds the interaction range `2`. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Results.XXZ.NoHigherLocalCharges.ZeroField
  (bondPair word word_mul leftBond_bondPair rightBond_bondPair leftBond_add rightBond_add
    leftBond_smul rightBond_smul embed_shift_word)
open IsingMixed (conj conj_conj conj_mem_rangeLE isLocalCharge_conj)
open SpinFrame (coordinates hamiltonian_in_frame)
open LocalConservedQuantityHierarchy.ChiralFullRankAxial (chiralAxis)
open LocalConservedQuantityHierarchy.XXZAxialField (axisParameters)

/-! ### Elementary Lie and Pauli-coefficient helpers -/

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

private theorem op_lie_skew {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    ⁅A, B⁆ = -⁅B, A⁆ := by
  simp only [Ring.lie_def, neg_sub]

private theorem op_lie_lie {n : Type*} [Fintype n] (A B C : Matrix n n ℂ) :
    ⁅A, ⁅B, C⁆⁆ = ⁅⁅A, B⁆, C⁆ + ⁅B, ⁅A, C⁆⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, Matrix.mul_assoc]; abel

private theorem op_sum_lie {α n : Type*} [Fintype n]
    (s : Finset α) (f : α → Matrix n n ℂ) (B : Matrix n n ℂ) :
    ⁅∑ i ∈ s, f i, B⁆ = ∑ i ∈ s, ⁅f i, B⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [op_zero_lie]
  | insert a s ha ih => rw [Finset.sum_insert ha, op_add_lie, ih, Finset.sum_insert ha]

private theorem op_lie_sum {α n : Type*} [Fintype n]
    (s : Finset α) (A : Matrix n n ℂ) (f : α → Matrix n n ℂ) :
    ⁅A, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅A, f i⁆ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [op_lie_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, op_lie_add, ih, Finset.sum_insert ha]

private theorem coeff_sum {α : Type*} {N : ℕ} (w : PauliWord N)
    (s : Finset α) (f : α → Op (Fin 2) (Fin N)) :
    w.coeff (∑ i ∈ s, f i) = ∑ i ∈ s, w.coeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, PauliWord.coeff_add, ih, Finset.sum_insert ha]

/-! ### Four-site Pauli strings and XYZ local densities -/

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

private noncomputable def xyzBond (Jx Jy Jz : ℝ) : Op (Fin 2) (Fin 2) :=
  (Jx : ℂ) • bondPair .X + (Jy : ℂ) • bondPair .Y + (Jz : ℂ) • bondPair .Z

private noncomputable def xyzWitness (Jx Jy Jz : ℝ) : Op (Fin 2) (Fin 2) :=
  (4 * (Jx : ℂ) * ((Jy : ℂ) ^ 2 + (Jz : ℂ) ^ 2)) • bondPair .X +
  (4 * (Jy : ℂ) * ((Jz : ℂ) ^ 2 + (Jx : ℂ) ^ 2)) • bondPair .Y +
  (4 * (Jz : ℂ) * ((Jx : ℂ) ^ 2 + (Jy : ℂ) ^ 2)) • bondPair .Z

private noncomputable def xyzU (Jx Jy Jz : ℝ) : Op (Fin 2) (Fin 3) :=
  (-4 * (Jx : ℂ) * (Jy : ℂ) * (Jz : ℂ)) • (word .X .I .X + word .Y .I .Y + word .Z .I .Z)

private noncomputable def xyzT (Jx Jy Jz : ℝ) : Op (Fin 2) (Fin 4) :=
  ⁅e4 0 (xyzBond Jx Jy Jz), ⁅e4 1 (xyzBond Jx Jy Jz), e4 2 (xyzBond Jx Jy Jz)⁆⁆

private theorem e4_xyzBond_0 (Jx Jy Jz : ℝ) :
    e4 0 (xyzBond Jx Jy Jz) =
      (Jx : ℂ) • w4 .X .X .I .I + (Jy : ℂ) • w4 .Y .Y .I .I + (Jz : ℂ) • w4 .Z .Z .I .I := by
  simp only [xyzBond, e4_add, e4_smul, e4_bondPair_0]

private theorem e4_xyzBond_1 (Jx Jy Jz : ℝ) :
    e4 1 (xyzBond Jx Jy Jz) =
      (Jx : ℂ) • w4 .I .X .X .I + (Jy : ℂ) • w4 .I .Y .Y .I + (Jz : ℂ) • w4 .I .Z .Z .I := by
  simp only [xyzBond, e4_add, e4_smul, e4_bondPair_1]

private theorem e4_xyzBond_2 (Jx Jy Jz : ℝ) :
    e4 2 (xyzBond Jx Jy Jz) =
      (Jx : ℂ) • w4 .I .I .X .X + (Jy : ℂ) • w4 .I .I .Y .Y + (Jz : ℂ) • w4 .I .I .Z .Z := by
  simp only [xyzBond, e4_add, e4_smul, e4_bondPair_2]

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

private theorem local2_K (Jx Jy Jz : ℝ) : ⁅xyzBond Jx Jy Jz, xyzWitness Jx Jy Jz⁆ = 0 := by
  simp only [xyzBond, xyzWitness, op_add_lie, op_lie_add, op_smul_lie, op_lie_smul,
    bondPair_comm, smul_zero, add_zero]

private theorem leftBond_xyzBond (Jx Jy Jz : ℝ) :
    leftBond (xyzBond Jx Jy Jz) =
      (Jx : ℂ) • word .X .X .I + (Jy : ℂ) • word .Y .Y .I + (Jz : ℂ) • word .Z .Z .I := by
  simp only [xyzBond, leftBond_add, leftBond_smul, leftBond_bondPair]

private theorem rightBond_xyzBond (Jx Jy Jz : ℝ) :
    rightBond (xyzBond Jx Jy Jz) =
      (Jx : ℂ) • word .I .X .X + (Jy : ℂ) • word .I .Y .Y + (Jz : ℂ) • word .I .Z .Z := by
  simp only [xyzBond, rightBond_add, rightBond_smul, rightBond_bondPair]

private theorem xyz_reshetikhin (Jx Jy Jz : ℝ) :
    ⁅leftBond (xyzBond Jx Jy Jz) + rightBond (xyzBond Jx Jy Jz),
      ⁅leftBond (xyzBond Jx Jy Jz), rightBond (xyzBond Jx Jy Jz)⁆⁆ =
    rightBond (xyzWitness Jx Jy Jz) - leftBond (xyzWitness Jx Jy Jz) := by
  have hKL : leftBond (xyzWitness Jx Jy Jz) =
      (4 * (Jx : ℂ) * ((Jy : ℂ) ^ 2 + (Jz : ℂ) ^ 2)) • word .X .X .I +
      (4 * (Jy : ℂ) * ((Jz : ℂ) ^ 2 + (Jx : ℂ) ^ 2)) • word .Y .Y .I +
      (4 * (Jz : ℂ) * ((Jx : ℂ) ^ 2 + (Jy : ℂ) ^ 2)) • word .Z .Z .I := by
    simp only [xyzWitness, leftBond_add, leftBond_smul, leftBond_bondPair]
  have hKR : rightBond (xyzWitness Jx Jy Jz) =
      (4 * (Jx : ℂ) * ((Jy : ℂ) ^ 2 + (Jz : ℂ) ^ 2)) • word .I .X .X +
      (4 * (Jy : ℂ) * ((Jz : ℂ) ^ 2 + (Jx : ℂ) ^ 2)) • word .I .Y .Y +
      (4 * (Jz : ℂ) * ((Jx : ℂ) ^ 2 + (Jy : ℂ) ^ 2)) • word .I .Z .Z := by
    simp only [xyzWitness, rightBond_add, rightBond_smul, rightBond_bondPair]
  have h01 : ⁅leftBond (xyzBond Jx Jy Jz), rightBond (xyzBond Jx Jy Jz)⁆ =
      (2 * Complex.I) • (
        ((Jx : ℂ) * (Jy : ℂ)) • (word .X .Z .Y - word .Y .Z .X) +
        ((Jy : ℂ) * (Jz : ℂ)) • (word .Y .X .Z - word .Z .X .Y) +
        ((Jz : ℂ) * (Jx : ℂ)) • (word .Z .Y .X - word .X .Y .Z)) := by
    rw [leftBond_xyzBond, rightBond_xyzBond]
    simp only [Ring.lie_def, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, word_mul,
      Pauli.phase, Pauli.combine]
    match_scalars <;> ring
  rw [h01, leftBond_xyzBond, rightBond_xyzBond, hKL, hKR]
  simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    word_mul, Pauli.phase, Pauli.combine]
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

private theorem local3 (Jx Jy Jz : ℝ) :
    ⁅leftBond (xyzBond Jx Jy Jz) + rightBond (xyzBond Jx Jy Jz), xyzU Jx Jy Jz⁆ = 0 := by
  rw [leftBond_xyzBond, rightBond_xyzBond, xyzU]
  simp only [Ring.lie_def, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, word_mul,
    Pauli.phase, Pauli.combine]
  match_scalars <;> ring

private theorem xyzT_eq (Jx Jy Jz : ℝ) :
    xyzT Jx Jy Jz =
      (4 * (Jx : ℂ) ^ 2 * (Jy : ℂ)) • w4 .X .Z .Z .X +
      (4 * (Jy : ℂ) ^ 2 * (Jx : ℂ)) • w4 .Y .Z .Z .Y +
      (4 * (Jx : ℂ) ^ 2 * (Jz : ℂ)) • w4 .X .Y .Y .X +
      (4 * (Jz : ℂ) ^ 2 * (Jx : ℂ)) • w4 .Z .Y .Y .Z +
      (4 * (Jy : ℂ) ^ 2 * (Jz : ℂ)) • w4 .Y .X .X .Y +
      (4 * (Jz : ℂ) ^ 2 * (Jy : ℂ)) • w4 .Z .X .X .Z +
      (-4 * (Jx : ℂ) * (Jy : ℂ) * (Jz : ℂ)) • (
        w4 .X .Y .X .Y + w4 .Y .X .Y .X +
        w4 .X .Z .X .Z + w4 .Z .X .Z .X +
        w4 .Y .Z .Y .Z + w4 .Z .Y .Z .Y) := by
  have h12 : ⁅e4 1 (xyzBond Jx Jy Jz), e4 2 (xyzBond Jx Jy Jz)⁆ =
      (2 * Complex.I) • (
        ((Jx : ℂ) * (Jy : ℂ)) • (w4 .I .X .Z .Y - w4 .I .Y .Z .X) +
        ((Jy : ℂ) * (Jz : ℂ)) • (w4 .I .Y .X .Z - w4 .I .Z .X .Y) +
        ((Jz : ℂ) * (Jx : ℂ)) • (w4 .I .Z .Y .X - w4 .I .X .Y .Z)) := by
    rw [e4_xyzBond_1, e4_xyzBond_2]
    simp only [Ring.lie_def, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, w4_mul,
      Pauli.phase, Pauli.combine]
    match_scalars <;> ring
  rw [xyzT, h12, e4_xyzBond_0]
  simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    w4_mul, Pauli.phase, Pauli.combine]
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

private theorem local4_middle (Jx Jy Jz : ℝ) :
    ⁅e4 1 (xyzBond Jx Jy Jz), xyzT Jx Jy Jz⁆ =
      ⁅e4 0 (xyzBond Jx Jy Jz), e4_3 1 (xyzU Jx Jy Jz)⁆ +
      ⁅e4 2 (xyzBond Jx Jy Jz), e4_3 0 (xyzU Jx Jy Jz)⁆ := by
  have hu0 : e4_3 0 (xyzU Jx Jy Jz) =
      (-4 * (Jx : ℂ) * (Jy : ℂ) * (Jz : ℂ)) • (w4 .X .I .X .I + w4 .Y .I .Y .I + w4 .Z .I .Z .I) := by
    simp only [xyzU, e4_3_smul, e4_3_add, e4_3_word_0]
  have hu1 : e4_3 1 (xyzU Jx Jy Jz) =
      (-4 * (Jx : ℂ) * (Jy : ℂ) * (Jz : ℂ)) • (w4 .I .X .I .X + w4 .I .Y .I .Y + w4 .I .Z .I .Z) := by
    simp only [xyzU, e4_3_smul, e4_3_add, e4_3_word_1]
  rw [xyzT_eq, e4_xyzBond_0, e4_xyzBond_1, e4_xyzBond_2, hu0, hu1]
  simp only [Ring.lie_def, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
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

private theorem local4 (Jx Jy Jz : ℝ) :
    ⁅e4 0 (xyzBond Jx Jy Jz) + e4 1 (xyzBond Jx Jy Jz) + e4 2 (xyzBond Jx Jy Jz),
      xyzT Jx Jy Jz⁆ +
      ⁅e4 0 (xyzBond Jx Jy Jz), e4_3 1 (xyzU Jx Jy Jz)⁆ +
      ⁅e4 2 (xyzBond Jx Jy Jz), e4_3 0 (xyzU Jx Jy Jz)⁆ +
      ⁅e4 0 (xyzBond Jx Jy Jz) + e4 2 (xyzBond Jx Jy Jz), e4 1 (xyzWitness Jx Jy Jz)⁆ = 0 := by
  set h0 := e4 0 (xyzBond Jx Jy Jz)
  set h1 := e4 1 (xyzBond Jx Jy Jz)
  set h2 := e4 2 (xyzBond Jx Jy Jz)
  set K0 := e4 0 (xyzWitness Jx Jy Jz)
  set K1 := e4 1 (xyzWitness Jx Jy Jz)
  set K2 := e4 2 (xyzWitness Jx Jy Jz)
  have h02 : ⁅h0, h2⁆ = 0 :=
    lie_embed_disjoint (by decide) (by decide) (Or.inl (by decide)) _ _
  have h0K2 : ⁅h0, K2⁆ = 0 :=
    lie_embed_disjoint (by decide) (by decide) (Or.inl (by decide)) _ _
  have hK02 : ⁅K0, h2⁆ = 0 :=
    lie_embed_disjoint (by decide) (by decide) (Or.inl (by decide)) _ _
  have hresh01 : ⁅h0 + h1, ⁅h0, h1⁆⁆ = K1 - K0 := by
    have h := congrArg (Op.embed (Chain.shift (0 : Fin 4) (by decide : 3 ≤ 4)))
      (xyz_reshetikhin Jx Jy Jz)
    simp only [Op.embed_sub, embed_lie, Op.embed_add, leftBond, rightBond,
      embed_embed_shift (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) (0 : Fin 4) 0 (by decide),
      embed_embed_shift (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) (0 : Fin 4) 1 (by decide)] at h
    exact h
  have hresh12 : ⁅h1 + h2, ⁅h1, h2⁆⁆ = K2 - K1 := by
    have h := congrArg (Op.embed (Chain.shift (1 : Fin 4) (by decide : 3 ≤ 4)))
      (xyz_reshetikhin Jx Jy Jz)
    simp only [Op.embed_sub, embed_lie, Op.embed_add, leftBond, rightBond,
      embed_embed_shift (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) (1 : Fin 4) 0 (by decide),
      embed_embed_shift (by decide : 2 ≤ 3) (by decide : 3 ≤ 4) (1 : Fin 4) 1 (by decide)] at h
    exact h
  have ht_alt : xyzT Jx Jy Jz = ⁅⁅h0, h1⁆, h2⁆ := by
    change ⁅h0, ⁅h1, h2⁆⁆ = ⁅⁅h0, h1⁆, h2⁆
    have hj := op_lie_lie h0 h1 h2
    rw [h02, op_lie_zero, add_zero] at hj
    exact hj
  have heq1 : ⁅h1 + h2, xyzT Jx Jy Jz⁆ = -⁅⁅h0, h1⁆, ⁅h1, h2⁆⁆ - ⁅h0, K1⁆ := by
    change ⁅h1 + h2, ⁅h0, ⁅h1, h2⁆⁆⁆ = _
    rw [op_lie_lie, hresh12, op_lie_sub, h0K2, zero_sub]
    have h12_0 : ⁅h1 + h2, h0⁆ = -⁅h0, h1⁆ := by
      rw [op_add_lie, op_lie_skew h2 h0, h02, neg_zero, add_zero, op_lie_skew h1 h0]
    rw [h12_0, op_neg_lie]
    abel
  have heq2 : ⁅h0 + h1, xyzT Jx Jy Jz⁆ = ⁅⁅h0, h1⁆, ⁅h1, h2⁆⁆ - ⁅h2, K1⁆ := by
    rw [ht_alt, op_lie_lie, hresh01, op_sub_lie, hK02, sub_zero]
    have h01_2 : ⁅h0 + h1, h2⁆ = ⁅h1, h2⁆ := by rw [op_add_lie, h02, zero_add]
    rw [h01_2, op_lie_skew K1 h2]
    abel
  have hsum : ⁅h0 + h1 + h2, xyzT Jx Jy Jz⁆ + ⁅h1, xyzT Jx Jy Jz⁆ = -⁅h0, K1⁆ - ⁅h2, K1⁆ := by
    calc
      ⁅h0 + h1 + h2, xyzT Jx Jy Jz⁆ + ⁅h1, xyzT Jx Jy Jz⁆
          = ⁅h0 + h1, xyzT Jx Jy Jz⁆ + ⁅h1 + h2, xyzT Jx Jy Jz⁆ := by
            simp only [op_add_lie]; abel
      _ = (⁅⁅h0, h1⁆, ⁅h1, h2⁆⁆ - ⁅h2, K1⁆) + (-⁅⁅h0, h1⁆, ⁅h1, h2⁆⁆ - ⁅h0, K1⁆) := by
            rw [heq2, heq1]
      _ = -⁅h0, K1⁆ - ⁅h2, K1⁆ := by abel
  rw [local4_middle] at hsum
  rw [op_add_lie h0 h2 K1]
  calc
    ⁅h0 + h1 + h2, xyzT Jx Jy Jz⁆ + ⁅h0, e4_3 1 (xyzU Jx Jy Jz)⁆ +
        ⁅h2, e4_3 0 (xyzU Jx Jy Jz)⁆ + (⁅h0, K1⁆ + ⁅h2, K1⁆)
        = (⁅h0 + h1 + h2, xyzT Jx Jy Jz⁆ +
            (⁅h0, e4_3 1 (xyzU Jx Jy Jz)⁆ + ⁅h2, e4_3 0 (xyzU Jx Jy Jz)⁆)) +
          (⁅h0, K1⁆ + ⁅h2, K1⁆) := by abel
    _ = (-⁅h0, K1⁆ - ⁅h2, K1⁆) + (⁅h0, K1⁆ + ⁅h2, K1⁆) := by rw [hsum]
    _ = 0 := by abel

/-! ### Open-chain Hamiltonian, charge, and conservation for `N ≥ 4` -/

private noncomputable def shiftOpen {m N : ℕ} (hm : m ≤ N) (k : ℕ) (A : Op (Fin 2) (Fin m)) :
    Op (Fin 2) (Fin N) :=
  if hk : k < N then Op.embed (Chain.shift ⟨k, hk⟩ hm) A else 0

private theorem shiftOpen_eq {m N : ℕ} (hm : m ≤ N) {k : ℕ} (hk : k < N) (A : Op (Fin 2) (Fin m)) :
    shiftOpen hm k A = Op.embed (Chain.shift ⟨k, hk⟩ hm) A :=
  dite_eq_left hk

private noncomputable def diagParam (Jx Jy Jz hz : ℝ) : Parameters :=
  ⟨Matrix.diagonal ![Jx, Jy, Jz], ![0, 0, hz]⟩

private theorem bondDensity_diagParam (Jx Jy Jz hz : ℝ) :
    bondDensity (diagParam Jx Jy Jz hz) = xyzBond Jx Jy Jz := by
  have hv0 : (![Jx, Jy, Jz] : Fin 3 → ℝ) 0 = Jx := rfl
  have hv1 : (![Jx, Jy, Jz] : Fin 3 → ℝ) 1 = Jy := rfl
  have hv2 : (![Jx, Jy, Jz] : Fin 3 → ℝ) 2 = Jz := rfl
  simp only [bondDensity, diagParam, Fin.sum_univ_three, Matrix.diagonal_apply, ↓reduceIte,
    Fin.isValue, Fin.reduceEq, hv0, hv1, hv2, Complex.ofReal_zero, zero_smul, add_zero, zero_add,
    SpinHalfNearestNeighbor.axis, Matrix.cons_val_zero, Matrix.cons_val_one, xyzBond, bondPair,
    PauliWord.matrix]
  congr 1

private theorem translationSum_openFree_eq_range {m N : ℕ} (hm : 1 ≤ m) (hN : m ≤ N)
    (A : Op (Fin 2) (Fin m)) :
    Chain.translationSum .openFree hN A =
      ∑ k ∈ Finset.range (N - m + 1), shiftOpen hN k A := by
  unfold Chain.translationSum
  symm
  refine Finset.sum_bij (fun k hk => ⟨k, by
      have := Finset.mem_range.mp hk; omega⟩) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro k₁ _ k₂ _ heq
    exact congrArg Fin.val heq
  · intro j hj
    simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j.val, Finset.mem_range.mpr (by omega), Fin.ext rfl⟩
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    exact shiftOpen_eq hN (by omega) A

private theorem hamiltonian_diagParam_openFree (Jx Jy Jz hz : ℝ) {N : ℕ} (h₂ : 2 ≤ N) :
    hamiltonian .openFree (diagParam Jx Jy Jz hz) N =
      (∑ i ∈ Finset.range (N - 1), shiftOpen h₂ i (xyzBond Jx Jy Jz)) +
      (hz : ℂ) • ∑ k : Fin N, Op.site Pauli.Z.matrix k := by
  unfold hamiltonian
  rw [dite_eq_left h₂, bondDensity_diagParam,
    translationSum_openFree_eq_range (by omega) h₂]
  have hrange : N - 2 + 1 = N - 1 := by omega
  rw [hrange]
  congr 1
  rw [Fin.sum_univ_three]
  have hb0 : (diagParam Jx Jy Jz hz).b 0 = 0 := rfl
  have hb1 : (diagParam Jx Jy Jz hz).b 1 = 0 := rfl
  have hb2 : (diagParam Jx Jy Jz hz).b 2 = hz := rfl
  have hZ : SpinHalfNearestNeighbor.axis 2 = Pauli.Z := rfl
  simp only [hb0, hb1, hb2, Complex.ofReal_zero, zero_smul, zero_add, hZ]

private noncomputable def openCharge (Jx Jy Jz : ℝ) {N : ℕ} (h₄ : 4 ≤ N) : Op (Fin 2) (Fin N) :=
  (∑ j ∈ Finset.range (N - 3), shiftOpen h₄ j (xyzT Jx Jy Jz)) +
  (∑ j ∈ Finset.range (N - 2), shiftOpen (by omega : 3 ≤ N) j (xyzU Jx Jy Jz)) +
  (∑ j ∈ Finset.range (N - 3), shiftOpen (by omega : 2 ≤ N) (j + 1) (xyzWitness Jx Jy Jz))

private theorem openCharge_mem_rangeLE (Jx Jy Jz : ℝ) {N : ℕ} (h₄ : 4 ≤ N) :
    openCharge Jx Jy Jz h₄ ∈ Chain.rangeLE (Fin 2) .openFree N 4 := by
  unfold openCharge
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · refine Submodule.sum_mem _ fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [shiftOpen_eq h₄ (by omega)]
    exact Chain.embed_shift_mem_rangeLE h₄ le_rfl
      (by simp [Boundary.starts]; omega) (xyzT Jx Jy Jz)
  · refine Submodule.sum_mem _ fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [shiftOpen_eq (by omega : 3 ≤ N) (by omega)]
    exact Chain.embed_shift_mem_rangeLE (by omega : 3 ≤ N) (by omega : 3 ≤ 4)
      (by simp [Boundary.starts]; omega) (xyzU Jx Jy Jz)
  · refine Submodule.sum_mem _ fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [shiftOpen_eq (by omega : 2 ≤ N) (by omega)]
    exact Chain.embed_shift_mem_rangeLE (by omega : 2 ≤ N) (by omega : 2 ≤ 4)
      (by simp [Boundary.starts]; omega) (xyzWitness Jx Jy Jz)

private theorem commute_exchange_openCharge (Jx Jy Jz : ℝ) {N : ℕ} (h₄ : 4 ≤ N) :
    Commute
      (∑ i ∈ Finset.range (N - 1), shiftOpen (by omega : 2 ≤ N) i (xyzBond Jx Jy Jz))
      (openCharge Jx Jy Jz h₄) := by
  rw [commute_iff_eq]
  apply sub_eq_zero.mp
  change ⁅∑ i ∈ Finset.range (N - 1), shiftOpen (by omega : 2 ≤ N) i (xyzBond Jx Jy Jz),
    openCharge Jx Jy Jz h₄⁆ = 0
  have h₂ : 2 ≤ N := by omega
  have h₃ : 3 ≤ N := by omega
  let h : ℕ → Op (Fin 2) (Fin N) := fun i => shiftOpen h₂ i (xyzBond Jx Jy Jz)
  let K : ℕ → Op (Fin 2) (Fin N) := fun i => shiftOpen h₂ i (xyzWitness Jx Jy Jz)
  let u : ℕ → Op (Fin 2) (Fin N) := fun i => shiftOpen h₃ i (xyzU Jx Jy Jz)
  let t : ℕ → Op (Fin 2) (Fin N) := fun i => shiftOpen h₄ i (xyzT Jx Jy Jz)
  have hh (i : ℕ) (hi : i < N) : Op.embed (Chain.shift ⟨i, hi⟩ h₂) (xyzBond Jx Jy Jz) = h i :=
    (shiftOpen_eq h₂ hi _).symm
  have hK (i : ℕ) (hi : i < N) : Op.embed (Chain.shift ⟨i, hi⟩ h₂) (xyzWitness Jx Jy Jz) = K i :=
    (shiftOpen_eq h₂ hi _).symm
  have hu (i : ℕ) (hi : i < N) : Op.embed (Chain.shift ⟨i, hi⟩ h₃) (xyzU Jx Jy Jz) = u i :=
    (shiftOpen_eq h₃ hi _).symm
  have ht (i : ℕ) (hi : i < N) : Op.embed (Chain.shift ⟨i, hi⟩ h₄) (xyzT Jx Jy Jz) = t i :=
    (shiftOpen_eq h₄ hi _).symm
  change ⁅∑ i ∈ Finset.range (N - 1), h i,
    (∑ j ∈ Finset.range (N - 3), t j) + (∑ j ∈ Finset.range (N - 2), u j) +
      (∑ j ∈ Finset.range (N - 3), K (j + 1))⁆ = 0
  have h_disj_hh (i j : ℕ) (hi : i + 2 ≤ N) (hj : j + 2 ≤ N) (hd : i + 2 ≤ j ∨ j + 2 ≤ i) :
      ⁅h i, h j⁆ = 0 := by
    rw [← hh i (by omega), ← hh j (by omega)]; exact lie_embed_disjoint hi hj hd _ _
  have h_disj_hK (i j : ℕ) (hi : i + 2 ≤ N) (hj : j + 2 ≤ N) (hd : i + 2 ≤ j ∨ j + 2 ≤ i) :
      ⁅h i, K j⁆ = 0 := by
    rw [← hh i (by omega), ← hK j (by omega)]; exact lie_embed_disjoint hi hj hd _ _
  have h_disj_hu (i j : ℕ) (hi : i + 2 ≤ N) (hj : j + 3 ≤ N) (hd : i + 2 ≤ j ∨ j + 3 ≤ i) :
      ⁅h i, u j⁆ = 0 := by
    rw [← hh i (by omega), ← hu j (by omega)]; exact lie_embed_disjoint hi hj hd _ _
  have h_disj_ht (i j : ℕ) (hi : i + 2 ≤ N) (hj : j + 4 ≤ N) (hd : i + 2 ≤ j ∨ j + 4 ≤ i) :
      ⁅h i, t j⁆ = 0 := by
    rw [← hh i (by omega), ← ht j (by omega)]; exact lie_embed_disjoint hi hj hd _ _
  have ht_eq (j : ℕ) (hj : j + 4 ≤ N) : t j = ⁅h j, ⁅h (j + 1), h (j + 2)⁆⁆ := by
    rw [← ht j (by omega), ← hh j (by omega), ← hh (j + 1) (by omega), ← hh (j + 2) (by omega)]
    have hshift (s : Fin 4) (hs : s.val + 2 ≤ 4) :
        Op.embed (Chain.shift ⟨j, by omega⟩ h₄) (e4 s (xyzBond Jx Jy Jz)) =
          Op.embed (Chain.shift ⟨j + s.val, by omega⟩ h₂) (xyzBond Jx Jy Jz) := by
      rw [e4, embed_embed_shift (by decide : 2 ≤ 4) h₄ ⟨j, by omega⟩ s hs]
      congr 1; congr 1
      apply Fin.ext
      simp [Chain.offset, Nat.mod_eq_of_lt (by omega : j + s.val < N)]
    rw [xyzT, embed_lie, embed_lie, hshift 0 (by decide), hshift 1 (by decide),
      hshift 2 (by decide)]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
  have hloc2 (j : ℕ) (hj : j + 2 ≤ N) : ⁅h j, K j⁆ = 0 := by
    rw [← hh j (by omega), ← hK j (by omega), ← embed_lie, local2_K, Op.embed_zero]
  have hloc3 (j : ℕ) (hj : j + 3 ≤ N) : ⁅h j + h (j + 1), u j⁆ = 0 := by
    rw [← hh j (by omega), ← hh (j + 1) (by omega), ← hu j (by omega)]
    have hshift (s : Fin 3) (hs : s.val + 2 ≤ 3) :
        Op.embed (Chain.shift ⟨j, by omega⟩ h₃)
          (Op.embed (Chain.shift s (by decide : 2 ≤ 3)) (xyzBond Jx Jy Jz)) =
          Op.embed (Chain.shift ⟨j + s.val, by omega⟩ h₂) (xyzBond Jx Jy Jz) := by
      rw [embed_embed_shift (by decide : 2 ≤ 3) h₃ ⟨j, by omega⟩ s hs]
      congr 1; congr 1
      apply Fin.ext
      simp [Chain.offset, Nat.mod_eq_of_lt (by omega : j + s.val < N)]
    have h0 := congrArg (Op.embed (Chain.shift ⟨j, by omega⟩ h₃)) (local3 Jx Jy Jz)
    rw [Op.embed_zero, embed_lie, Op.embed_add] at h0
    change ⁅Op.embed _ (Op.embed (Chain.shift (0 : Fin 3) _) _) +
        Op.embed _ (Op.embed (Chain.shift (1 : Fin 3) _) _), _⁆ = 0 at h0
    rw [hshift 0 (by decide), hshift 1 (by decide)] at h0
    exact h0
  have hloc4 (j : ℕ) (hj : j + 4 ≤ N) :
      ⁅h j + h (j + 1) + h (j + 2), t j⁆ + ⁅h j, u (j + 1)⁆ + ⁅h (j + 2), u j⁆ +
        ⁅h j + h (j + 2), K (j + 1)⁆ = 0 := by
    rw [← hh j (by omega), ← hh (j + 1) (by omega), ← hh (j + 2) (by omega),
      ← ht j (by omega), ← hu j (by omega), ← hu (j + 1) (by omega), ← hK (j + 1) (by omega)]
    have hs2 (s : Fin 4) (hs : s.val + 2 ≤ 4) (A : Op (Fin 2) (Fin 2)) :
        Op.embed (Chain.shift ⟨j, by omega⟩ h₄) (e4 s A) =
          Op.embed (Chain.shift ⟨j + s.val, by omega⟩ h₂) A := by
      rw [e4, embed_embed_shift (by decide : 2 ≤ 4) h₄ ⟨j, by omega⟩ s hs]
      congr 1; congr 1; apply Fin.ext
      simp [Chain.offset, Nat.mod_eq_of_lt (by omega : j + s.val < N)]
    have hs3 (s : Fin 4) (hs : s.val + 3 ≤ 4) (A : Op (Fin 2) (Fin 3)) :
        Op.embed (Chain.shift ⟨j, by omega⟩ h₄) (e4_3 s A) =
          Op.embed (Chain.shift ⟨j + s.val, by omega⟩ h₃) A := by
      rw [e4_3, embed_embed_shift (by decide : 3 ≤ 4) h₄ ⟨j, by omega⟩ s hs]
      congr 1; congr 1; apply Fin.ext
      simp [Chain.offset, Nat.mod_eq_of_lt (by omega : j + s.val < N)]
    have h0 := congrArg (Op.embed (Chain.shift ⟨j, by omega⟩ h₄)) (local4 Jx Jy Jz)
    simp only [Op.embed_zero, Op.embed_add, embed_lie, hs2 0 (by decide), hs2 1 (by decide),
      hs2 2 (by decide), hs3 0 (by decide), hs3 1 (by decide)] at h0
    exact h0
  have hloc5 (j : ℕ) (hj : j + 5 ≤ N) : ⁅h j, t (j + 1)⁆ + ⁅h (j + 3), t j⁆ = 0 := by
    rw [ht_eq (j + 1) (by omega), ht_eq j (by omega)]
    have h02 : ⁅h j, h (j + 2)⁆ = 0 := h_disj_hh j (j + 2) (by omega) (by omega) (Or.inl (by omega))
    have h03 : ⁅h j, h (j + 3)⁆ = 0 := h_disj_hh j (j + 3) (by omega) (by omega) (Or.inl (by omega))
    have h13 : ⁅h (j + 1), h (j + 3)⁆ = 0 :=
      h_disj_hh (j + 1) (j + 3) (by omega) (by omega) (Or.inl (by omega))
    have h0_23 : ⁅h j, ⁅h (j + 2), h (j + 3)⁆⁆ = 0 := by
      rw [op_lie_lie, h02, h03, op_zero_lie, op_lie_zero, add_zero]
    have h3_01 : ⁅h (j + 3), ⁅h j, h (j + 1)⁆⁆ = 0 := by
      rw [op_lie_lie, op_lie_skew (h (j + 3)) (h j), op_lie_skew (h (j + 3)) (h (j + 1)),
        h03, h13, neg_zero, op_zero_lie, op_lie_zero, add_zero]
    have hstep1 : ⁅h j, ⁅h (j + 1), ⁅h (j + 2), h (j + 3)⁆⁆⁆ =
        ⁅⁅h j, h (j + 1)⁆, ⁅h (j + 2), h (j + 3)⁆⁆ := by
      rw [op_lie_lie, h0_23, op_lie_zero, add_zero]
    have hstep2 : ⁅h (j + 3), ⁅h j, ⁅h (j + 1), h (j + 2)⁆⁆⁆ =
        -⁅⁅h j, h (j + 1)⁆, ⁅h (j + 2), h (j + 3)⁆⁆ := by
      have hmid : ⁅h j, ⁅h (j + 1), h (j + 2)⁆⁆ = ⁅⁅h j, h (j + 1)⁆, h (j + 2)⁆ := by
        rw [op_lie_lie, h02, op_lie_zero, add_zero]
      rw [hmid, op_lie_lie, h3_01, op_zero_lie, zero_add]
      rw [op_lie_skew (h (j + 3)) (h (j + 2)), op_lie_neg]
    rw [hstep1, hstep2, add_neg_cancel]
  have hpart1 :
      ⁅∑ i ∈ Finset.range (N - 1), h i, ∑ j ∈ Finset.range (N - 3), t j⁆ =
        ∑ j ∈ Finset.range (N - 3), ⁅h j + h (j + 1) + h (j + 2), t j⁆ := by
    rw [op_lie_sum]
    have hinner (j : ℕ) (hj : j ∈ Finset.range (N - 3)) :
        ⁅∑ i ∈ Finset.range (N - 1), h i, t j⁆ =
          (if 0 < j then ⁅h (j - 1), t j⁆ else 0) +
          ⁅h j + h (j + 1) + h (j + 2), t j⁆ +
          (if j + 4 < N then ⁅h (j + 3), t j⁆ else 0) := by
      have hj' := Finset.mem_range.mp hj
      rw [op_sum_lie]
      have hsub :
          ∑ i ∈ Finset.range (N - 1), ⁅h i, t j⁆ =
            ∑ i ∈ ({j, j + 1, j + 2} ∪ (if 0 < j then {j - 1} else ∅) ∪
              (if j + 4 < N then {j + 3} else ∅) : Finset ℕ), ⁅h i, t j⁆ := by
        symm
        refine Finset.sum_subset ?_ fun i hi hni => ?_
        · intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
          apply Finset.mem_range.mpr
          rcases hx with ((rfl | rfl | rfl) | hx) | hx
          · omega
          · omega
          · omega
          · split_ifs at hx with h0
            · simp only [Finset.mem_singleton] at hx; omega
            · simp at hx
          · split_ifs at hx with h4
            · simp only [Finset.mem_singleton] at hx; omega
            · simp at hx
        · have hi' := Finset.mem_range.mp hi
          apply h_disj_ht i j (by omega) (by omega)
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hni
          have hni0 : i ≠ j := hni.1.1.1
          have hni1 : i ≠ j + 1 := hni.1.1.2.1
          have hni2 : i ≠ j + 2 := hni.1.1.2.2
          have hnim : ¬ (0 < j ∧ i = j - 1) := by
            rintro ⟨h0, rfl⟩; exact hni.1.2 (by simp [h0])
          have hnip : ¬ (j + 4 < N ∧ i = j + 3) := by
            rintro ⟨h4, rfl⟩; exact hni.2 (by simp [h4])
          omega
      rw [hsub, Finset.sum_union, Finset.sum_union]
      · have h3 : ∑ i ∈ ({j, j + 1, j + 2} : Finset ℕ), ⁅h i, t j⁆ =
            ⁅h j + h (j + 1) + h (j + 2), t j⁆ := by
          rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
            Finset.sum_singleton]
          simp only [op_add_lie]; abel
        rw [h3]
        have hl : ∑ i ∈ (if 0 < j then {j - 1} else ∅ : Finset ℕ), ⁅h i, t j⁆ =
            if 0 < j then ⁅h (j - 1), t j⁆ else 0 := by split_ifs <;> simp
        have hr : ∑ i ∈ (if j + 4 < N then {j + 3} else ∅ : Finset ℕ), ⁅h i, t j⁆ =
            if j + 4 < N then ⁅h (j + 3), t j⁆ else 0 := by split_ifs <;> simp
        rw [hl, hr]; abel
      · split_ifs with h0
        · simp [Finset.disjoint_singleton_right]; omega
        · simp
      · split_ifs with h4 h0
        · simp [Finset.disjoint_singleton_right]; omega
        · simp
        · simp
        · simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hcancel :
        (∑ j ∈ Finset.range (N - 3), if 0 < j then ⁅h (j - 1), t j⁆ else 0) +
        (∑ j ∈ Finset.range (N - 3), if j + 4 < N then ⁅h (j + 3), t j⁆ else 0) = 0 := by
      have hleft :
          (∑ j ∈ Finset.range (N - 3), if 0 < j then ⁅h (j - 1), t j⁆ else 0) =
            ∑ j ∈ Finset.range (N - 4), ⁅h j, t (j + 1)⁆ := by
        have hsplit : N - 3 = (N - 4) + 1 := by omega
        rw [hsplit, Finset.sum_range_succ']
        simp only [lt_self_iff_false, ↓reduceIte, add_zero, Nat.add_pos_right _ Nat.zero_lt_one,
          Nat.add_sub_cancel]
      have hright :
          (∑ j ∈ Finset.range (N - 3), if j + 4 < N then ⁅h (j + 3), t j⁆ else 0) =
            ∑ j ∈ Finset.range (N - 4), ⁅h (j + 3), t j⁆ := by
        have hsplit : N - 3 = (N - 4) + 1 := by omega
        rw [hsplit, Finset.sum_range_succ]
        have hlast : ¬ ((N - 4) + 4 < N) := by omega
        rw [ite_eq_right hlast, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        rw [ite_eq_left (by omega)]
      rw [hleft, hright, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j hj => hloc5 j (by have := Finset.mem_range.mp hj; omega)
    calc
      (∑ j ∈ Finset.range (N - 3), if 0 < j then ⁅h (j - 1), t j⁆ else 0) +
          (∑ j ∈ Finset.range (N - 3), ⁅h j + h (j + 1) + h (j + 2), t j⁆) +
          (∑ j ∈ Finset.range (N - 3), if j + 4 < N then ⁅h (j + 3), t j⁆ else 0)
          = (∑ j ∈ Finset.range (N - 3), ⁅h j + h (j + 1) + h (j + 2), t j⁆) +
            ((∑ j ∈ Finset.range (N - 3), if 0 < j then ⁅h (j - 1), t j⁆ else 0) +
             (∑ j ∈ Finset.range (N - 3), if j + 4 < N then ⁅h (j + 3), t j⁆ else 0)) := by abel
      _ = ∑ j ∈ Finset.range (N - 3), ⁅h j + h (j + 1) + h (j + 2), t j⁆ := by
            rw [hcancel, add_zero]
  have hpart2 :
      ⁅∑ i ∈ Finset.range (N - 1), h i, ∑ j ∈ Finset.range (N - 2), u j⁆ =
        ∑ j ∈ Finset.range (N - 3), (⁅h j, u (j + 1)⁆ + ⁅h (j + 2), u j⁆) := by
    rw [op_lie_sum]
    have hinner (j : ℕ) (hj : j ∈ Finset.range (N - 2)) :
        ⁅∑ i ∈ Finset.range (N - 1), h i, u j⁆ =
          (if 0 < j then ⁅h (j - 1), u j⁆ else 0) +
          (if j + 3 < N then ⁅h (j + 2), u j⁆ else 0) := by
      have hj' := Finset.mem_range.mp hj
      rw [op_sum_lie]
      have hsub :
          ∑ i ∈ Finset.range (N - 1), ⁅h i, u j⁆ =
            ∑ i ∈ ({j, j + 1} ∪ (if 0 < j then {j - 1} else ∅) ∪
              (if j + 3 < N then {j + 2} else ∅) : Finset ℕ), ⁅h i, u j⁆ := by
        symm
        refine Finset.sum_subset ?_ fun i hi hni => ?_
        · intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
          apply Finset.mem_range.mpr
          rcases hx with ((rfl | rfl) | hx) | hx
          · omega
          · omega
          · split_ifs at hx with h0
            · simp only [Finset.mem_singleton] at hx; omega
            · simp at hx
          · split_ifs at hx with h3
            · simp only [Finset.mem_singleton] at hx; omega
            · simp at hx
        · have hi' := Finset.mem_range.mp hi
          apply h_disj_hu i j (by omega) (by omega)
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hni
          have hni0 : i ≠ j := hni.1.1.1
          have hni1 : i ≠ j + 1 := hni.1.1.2
          have hnim : ¬ (0 < j ∧ i = j - 1) := by
            rintro ⟨h0, rfl⟩; exact hni.1.2 (by simp [h0])
          have hnip : ¬ (j + 3 < N ∧ i = j + 2) := by
            rintro ⟨h3, rfl⟩; exact hni.2 (by simp [h3])
          omega
      rw [hsub, Finset.sum_union, Finset.sum_union]
      · have h2 : ∑ i ∈ ({j, j + 1} : Finset ℕ), ⁅h i, u j⁆ = 0 := by
          rw [Finset.sum_insert (by simp), Finset.sum_singleton, ← op_add_lie]
          exact hloc3 j (by omega)
        rw [h2, zero_add]
        have hl : ∑ i ∈ (if 0 < j then {j - 1} else ∅ : Finset ℕ), ⁅h i, u j⁆ =
            if 0 < j then ⁅h (j - 1), u j⁆ else 0 := by split_ifs <;> simp
        have hr : ∑ i ∈ (if j + 3 < N then {j + 2} else ∅ : Finset ℕ), ⁅h i, u j⁆ =
            if j + 3 < N then ⁅h (j + 2), u j⁆ else 0 := by split_ifs <;> simp
        rw [hl, hr]
      · split_ifs with h0
        · simp [Finset.disjoint_singleton_right]; omega
        · simp
      · split_ifs with h3 h0
        · simp [Finset.disjoint_singleton_right]; omega
        · simp
        · simp
        · simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    have hleft :
        (∑ j ∈ Finset.range (N - 2), if 0 < j then ⁅h (j - 1), u j⁆ else 0) =
          ∑ j ∈ Finset.range (N - 3), ⁅h j, u (j + 1)⁆ := by
      have hsplit : N - 2 = (N - 3) + 1 := by omega
      rw [hsplit, Finset.sum_range_succ']
      simp only [lt_self_iff_false, ↓reduceIte, add_zero, Nat.add_pos_right _ Nat.zero_lt_one,
        Nat.add_sub_cancel]
    have hright :
        (∑ j ∈ Finset.range (N - 2), if j + 3 < N then ⁅h (j + 2), u j⁆ else 0) =
          ∑ j ∈ Finset.range (N - 3), ⁅h (j + 2), u j⁆ := by
      have hsplit : N - 2 = (N - 3) + 1 := by omega
      rw [hsplit, Finset.sum_range_succ]
      have hlast : ¬ ((N - 3) + 3 < N) := by omega
      rw [ite_eq_right hlast, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [ite_eq_left (by omega)]
    rw [hleft, hright, ← Finset.sum_add_distrib]
  have hpart3 :
      ⁅∑ i ∈ Finset.range (N - 1), h i, ∑ j ∈ Finset.range (N - 3), K (j + 1)⁆ =
        ∑ j ∈ Finset.range (N - 3), ⁅h j + h (j + 2), K (j + 1)⁆ := by
    rw [op_lie_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [op_sum_lie]
    have hsub :
        ∑ i ∈ Finset.range (N - 1), ⁅h i, K (j + 1)⁆ =
          ∑ i ∈ ({j, j + 1, j + 2} : Finset ℕ), ⁅h i, K (j + 1)⁆ := by
      symm
      refine Finset.sum_subset ?_ fun i hi hni => ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        apply Finset.mem_range.mpr
        rcases hx with rfl | rfl | rfl <;> omega
      · have hi' := Finset.mem_range.mp hi
        apply h_disj_hK i (j + 1) (by omega) (by omega)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
        omega
    rw [hsub, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_singleton, hloc2 (j + 1) (by omega), zero_add, op_add_lie]
  rw [op_lie_add, op_lie_add, hpart1, hpart2, hpart3, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h4j := hloc4 j (by omega)
  calc
    ⁅h j + h (j + 1) + h (j + 2), t j⁆ + (⁅h j, u (j + 1)⁆ + ⁅h (j + 2), u j⁆) +
        ⁅h j + h (j + 2), K (j + 1)⁆
        = ⁅h j + h (j + 1) + h (j + 2), t j⁆ + ⁅h j, u (j + 1)⁆ + ⁅h (j + 2), u j⁆ +
            ⁅h j + h (j + 2), K (j + 1)⁆ := by abel
    _ = 0 := h4j

/-! ### `U(1)` total-`Z` conservation when `Jx = Jy` -/

private theorem embed_site_eq {m N : ℕ} (e : Fin m ↪ Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin m) :
    Op.embed e (Op.site A a) = Op.site A (e a) := by
  classical
  rw [Op.site, IsingMixed.embed_tensor, Op.site]
  congr 1
  funext k
  by_cases hk : k = e a
  · subst hk
    rw [e.injective.extend_apply, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hk]
    by_cases hmem : ∃ b, e b = k
    · obtain ⟨b, rfl⟩ := hmem
      have hba : b ≠ a := fun h => hk (h ▸ rfl)
      rw [e.injective.extend_apply, Function.update_of_ne hba]
    · rw [Function.extend_apply' _ _ _ hmem]

private theorem lie_site_embed_disjoint {m N : ℕ} {hN : m ≤ N} {j : Fin N}
    (hj : j.val + m ≤ N) (k : Fin N) (hk : ∀ a : Fin m, Chain.shift j hN a ≠ k)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Op (Fin 2) (Fin m)) :
    ⁅Op.site A k, Op.embed (Chain.shift j hN) B⁆ = 0 := by
  have hk_eq : Op.site A k =
      Op.embed (Chain.shift k (by have := k.isLt; omega : 1 ≤ N)) (Op.site A (0 : Fin 1)) := by
    rw [embed_site_eq]
    congr 1
    apply Fin.ext
    simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt k.isLt]
  rw [hk_eq]
  refine lie_embed_disjoint (by have := k.isLt; omega) hj ?_ _ _
  by_contra hnot
  push Not at hnot
  have ha_lt : k.val - j.val < m := by omega
  apply hk ⟨k.val - j.val, ha_lt⟩
  apply Fin.ext
  have hsum_lt : j.val + (k.val - j.val) < N := by omega
  simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt hsum_lt]
  omega

private theorem lie_totalZ_embed {m N : ℕ} {hN : m ≤ N} {j : Fin N}
    (hj : j.val + m ≤ N) {B : Op (Fin 2) (Fin m)}
    (hB : ⁅∑ a : Fin m, Op.site Pauli.Z.matrix a, B⁆ = 0) :
    ⁅∑ k : Fin N, Op.site Pauli.Z.matrix k, Op.embed (Chain.shift j hN) B⁆ = 0 := by
  classical
  rw [op_sum_lie]
  let img : Finset (Fin N) := Finset.univ.image (Chain.shift j hN)
  have hsub :
      ∑ k : Fin N, ⁅Op.site Pauli.Z.matrix k, Op.embed (Chain.shift j hN) B⁆ =
        ∑ k ∈ img, ⁅Op.site Pauli.Z.matrix k, Op.embed (Chain.shift j hN) B⁆ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    apply lie_site_embed_disjoint hj k
    intro a ha
    exact hk (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
  rw [hsub, Finset.sum_image (fun a _ b _ h => (Chain.shift j hN).injective h)]
  have hpull :
      ∑ a : Fin m, ⁅Op.site Pauli.Z.matrix (Chain.shift j hN a), Op.embed (Chain.shift j hN) B⁆ =
        Op.embed (Chain.shift j hN) ⁅∑ a : Fin m, Op.site Pauli.Z.matrix a, B⁆ := by
    rw [embed_lie, Op.embed_sum, op_sum_lie]
    exact Finset.sum_congr rfl fun a _ => by rw [embed_site_eq]
  rw [hpull, hB, Op.embed_zero]

private theorem siteZ2_0 : Op.site Pauli.Z.matrix (0 : Fin 2) = PauliWord.matrix ![.Z, .I] := by
  rw [Op.site, PauliWord.matrix, PauliString.toOp]
  congr 1; funext i; fin_cases i <;> rfl

private theorem siteZ2_1 : Op.site Pauli.Z.matrix (1 : Fin 2) = PauliWord.matrix ![.I, .Z] := by
  rw [Op.site, PauliWord.matrix, PauliString.toOp]
  congr 1; funext i; fin_cases i <;> rfl

private theorem lie_totalZ2_xy :
    ⁅∑ a : Fin 2, Op.site Pauli.Z.matrix a, bondPair .X + bondPair .Y⁆ = 0 := by
  have hmul (a b c d : Pauli) :
      PauliWord.matrix ![a, b] * PauliWord.matrix ![c, d] =
        (a.phase c * b.phase d) • PauliWord.matrix ![a.combine c, b.combine d] := by
    have hc : PauliWord.combine ![a, b] ![c, d] = ![a.combine c, b.combine d] := by
      funext i; fin_cases i <;> rfl
    have hp : PauliWord.phase ![a, b] ![c, d] = a.phase c * b.phase d := by
      simp [PauliWord.phase, Fin.prod_univ_two]
    rw [PauliWord.matrix_mul, hc, hp]
  have hX : bondPair .X = PauliWord.matrix ![.X, .X] := by
    rw [bondPair]; congr 1; funext i; fin_cases i <;> rfl
  have hY : bondPair .Y = PauliWord.matrix ![.Y, .Y] := by
    rw [bondPair]; congr 1; funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_two, siteZ2_0, siteZ2_1, hX, hY]
  simp only [Ring.lie_def, mul_add, add_mul, hmul, Pauli.phase, Pauli.combine]
  match_scalars <;> ring

private theorem lie_totalZ2_zz :
    ⁅∑ a : Fin 2, Op.site Pauli.Z.matrix a, bondPair .Z⁆ = 0 := by
  have hmul (a b c d : Pauli) :
      PauliWord.matrix ![a, b] * PauliWord.matrix ![c, d] =
        (a.phase c * b.phase d) • PauliWord.matrix ![a.combine c, b.combine d] := by
    have hc : PauliWord.combine ![a, b] ![c, d] = ![a.combine c, b.combine d] := by
      funext i; fin_cases i <;> rfl
    have hp : PauliWord.phase ![a, b] ![c, d] = a.phase c * b.phase d := by
      simp [PauliWord.phase, Fin.prod_univ_two]
    rw [PauliWord.matrix_mul, hc, hp]
  have hZ : bondPair .Z = PauliWord.matrix ![.Z, .Z] := by
    rw [bondPair]; congr 1; funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_two, siteZ2_0, siteZ2_1, hZ]
  simp only [Ring.lie_def, mul_add, add_mul, hmul, Pauli.phase, Pauli.combine]
  match_scalars <;> ring

private theorem lie_totalZ2_xyzBond (J Jz : ℝ) :
    ⁅∑ a : Fin 2, Op.site Pauli.Z.matrix a, xyzBond J J Jz⁆ = 0 := by
  have h : xyzBond J J Jz = (J : ℂ) • (bondPair .X + bondPair .Y) + (Jz : ℂ) • bondPair .Z := by
    rw [xyzBond, smul_add]
  rw [h, op_lie_add, op_lie_smul, op_lie_smul, lie_totalZ2_xy, lie_totalZ2_zz,
    smul_zero, smul_zero, add_zero]

private theorem lie_totalZ2_xyzWitness (J Jz : ℝ) :
    ⁅∑ a : Fin 2, Op.site Pauli.Z.matrix a, xyzWitness J J Jz⁆ = 0 := by
  have h : xyzWitness J J Jz =
      (4 * (J : ℂ) * ((J : ℂ) ^ 2 + (Jz : ℂ) ^ 2)) • (bondPair .X + bondPair .Y) +
      (4 * (Jz : ℂ) * ((J : ℂ) ^ 2 + (J : ℂ) ^ 2)) • bondPair .Z := by
    rw [xyzWitness, smul_add]
    congr 2; congr 1; ring
  rw [h, op_lie_add, op_lie_smul, op_lie_smul, lie_totalZ2_xy, lie_totalZ2_zz,
    smul_zero, smul_zero, add_zero]

private theorem lie_totalZ3_xyzU (J Jz : ℝ) :
    ⁅∑ a : Fin 3, Op.site Pauli.Z.matrix a, xyzU J J Jz⁆ = 0 := by
  have hs0 : Op.site Pauli.Z.matrix (0 : Fin 3) = word .Z .I .I := by
    rw [Op.site, word, PauliWord.matrix, PauliString.toOp]
    congr 1; funext i; fin_cases i <;> rfl
  have hs1 : Op.site Pauli.Z.matrix (1 : Fin 3) = word .I .Z .I := by
    rw [Op.site, word, PauliWord.matrix, PauliString.toOp]
    congr 1; funext i; fin_cases i <;> rfl
  have hs2 : Op.site Pauli.Z.matrix (2 : Fin 3) = word .I .I .Z := by
    rw [Op.site, word, PauliWord.matrix, PauliString.toOp]
    congr 1; funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_three, hs0, hs1, hs2, xyzU]
  simp only [Ring.lie_def, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, word_mul,
    Pauli.phase, Pauli.combine]
  match_scalars <;> ring

private theorem lie_totalZ4_xyzT (J Jz : ℝ) :
    ⁅∑ a : Fin 4, Op.site Pauli.Z.matrix a, xyzT J J Jz⁆ = 0 := by
  set Z4 : Op (Fin 2) (Fin 4) := ∑ a : Fin 4, Op.site Pauli.Z.matrix a
  have h0 : ⁅Z4, e4 0 (xyzBond J J Jz)⁆ = 0 :=
    lie_totalZ_embed (by decide) (lie_totalZ2_xyzBond J Jz)
  have h1 : ⁅Z4, e4 1 (xyzBond J J Jz)⁆ = 0 :=
    lie_totalZ_embed (by decide) (lie_totalZ2_xyzBond J Jz)
  have h2 : ⁅Z4, e4 2 (xyzBond J J Jz)⁆ = 0 :=
    lie_totalZ_embed (by decide) (lie_totalZ2_xyzBond J Jz)
  have h12 : ⁅Z4, ⁅e4 1 (xyzBond J J Jz), e4 2 (xyzBond J J Jz)⁆⁆ = 0 := by
    rw [op_lie_lie, h1, h2, op_zero_lie, op_lie_zero, add_zero]
  rw [xyzT, op_lie_lie, h0, h12, op_zero_lie, op_lie_zero, add_zero]

private theorem commute_totalZ_openCharge (J Jz : ℝ) {N : ℕ} (h₄ : 4 ≤ N) :
    Commute (∑ k : Fin N, Op.site Pauli.Z.matrix k) (openCharge J J Jz h₄) := by
  rw [commute_iff_eq]
  apply sub_eq_zero.mp
  change ⁅∑ k : Fin N, Op.site Pauli.Z.matrix k, openCharge J J Jz h₄⁆ = 0
  unfold openCharge
  rw [op_lie_add, op_lie_add, op_lie_sum, op_lie_sum, op_lie_sum]
  have hs1 : ∑ j ∈ Finset.range (N - 3),
      ⁅∑ k : Fin N, Op.site Pauli.Z.matrix k, shiftOpen h₄ j (xyzT J J Jz)⁆ = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hj' := Finset.mem_range.mp hj
      rw [shiftOpen_eq h₄ (by omega)]
      exact lie_totalZ_embed (by dsimp only; omega) (lie_totalZ4_xyzT J Jz)
  have hs2 : ∑ j ∈ Finset.range (N - 2),
      ⁅∑ k : Fin N, Op.site Pauli.Z.matrix k, shiftOpen (by omega : 3 ≤ N) j (xyzU J J Jz)⁆ = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hj' := Finset.mem_range.mp hj
      rw [shiftOpen_eq (by omega : 3 ≤ N) (by omega)]
      exact lie_totalZ_embed (by dsimp only; omega) (lie_totalZ3_xyzU J Jz)
  have hs3 : ∑ j ∈ Finset.range (N - 3),
      ⁅∑ k : Fin N, Op.site Pauli.Z.matrix k,
        shiftOpen (by omega : 2 ≤ N) (j + 1) (xyzWitness J J Jz)⁆ = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hj' := Finset.mem_range.mp hj
      rw [shiftOpen_eq (by omega : 2 ≤ N) (by omega)]
      exact lie_totalZ_embed (by dsimp only; omega) (lie_totalZ2_xyzWitness J Jz)
  rw [hs1, hs2, hs3, add_zero, add_zero]

/-! ### Exact range strictly exceeding `2` and interaction range `2` -/

private theorem not_within_of_active_card {N k : ℕ} {w : PauliWord N}
    (hcard : k < (Finset.univ.filter fun i : Fin N => w i ≠ .I).card) :
    ¬ w.Within k := by
  rintro (hall | ⟨start, hsupp⟩)
  · have hempty : (Finset.univ.filter fun i : Fin N => w i ≠ .I) = ∅ := by
      ext i; simp [hall i]
    rw [hempty, Finset.card_empty] at hcard
    omega
  · have hsub : (Finset.univ.filter fun i : Fin N => w i ≠ .I) ⊆
        (Finset.range k).image (fun d => Chain.offset start d) := by
      intro i hi
      obtain ⟨d, hd, rfl⟩ := hsupp i (Finset.mem_filter.mp hi).2
      exact Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr hd, rfl⟩
    have hle := Finset.card_le_card hsub
    have himg : ((Finset.range k).image (fun d => Chain.offset start d)).card ≤ k :=
      Finset.card_image_le.trans (by simp)
    omega

private def target2 {N : ℕ} (h₂ : 2 ≤ N) : PauliWord N :=
  placed ⟨0, by omega⟩ ![.X, .X]

private theorem target2_not_within_one {N : ℕ} (h₂ : 2 ≤ N) :
    ¬ (target2 h₂).Within 1 := by
  apply not_within_of_active_card
  let s : Finset (Fin N) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hs_card : s.card = 2 := by
    rw [Finset.card_pair]
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hsub : s ⊆ Finset.univ.filter fun i : Fin N => target2 h₂ i ≠ .I := by
    intro i hi
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [target2, placed_on_interval ⟨0, by omega⟩ ![.X, .X] (by omega)]
    rcases hi with rfl | rfl <;> simp
  have := Finset.card_le_card hsub
  omega

private theorem coeff_target2_hamiltonian (Jx Jy Jz hz : ℝ) {N : ℕ} (h₂ : 2 ≤ N) :
    (target2 h₂).coeff (hamiltonian .openFree (diagParam Jx Jy Jz hz) N) = (Jx : ℂ) := by
  rw [hamiltonian_diagParam_openFree Jx Jy Jz hz h₂, PauliWord.coeff_add, PauliWord.coeff_smul,
    coeff_sum, coeff_sum]
  have hfield : ∑ k : Fin N, (target2 h₂).coeff (Op.site Pauli.Z.matrix k) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hsite : Op.site Pauli.Z.matrix k = PauliWord.matrix (Function.update (fun _ => .I) k .Z) := by
      rw [Op.site, PauliWord.matrix, PauliString.toOp]
      congr 1; funext i; by_cases h : i = k <;> simp [h, Pauli.matrix]
    rw [hsite, PauliWord.coeff_matrix]
    apply ite_eq_right
    intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    rw [target2, placed_on_interval ⟨0, by omega⟩ ![.X, .X] (by omega)] at h0
    simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero,
      show (0 : ℕ) < 2 by omega, ↓reduceDIte] at h0
    by_cases hk0 : (⟨0, by omega⟩ : Fin N) = k
    · simp [hk0] at h0
    · simp [hk0] at h0
  have hbond (i : ℕ) (hi : i ∈ Finset.range (N - 1)) :
      (target2 h₂).coeff (shiftOpen h₂ i (xyzBond Jx Jy Jz)) =
        if i = 0 then (Jx : ℂ) else 0 := by
    have hi' := Finset.mem_range.mp hi
    rw [shiftOpen_eq h₂ (by omega), xyzBond, Op.embed_add, Op.embed_add, Op.embed_smul,
      Op.embed_smul, Op.embed_smul, PauliWord.coeff_add, PauliWord.coeff_add, PauliWord.coeff_smul,
      PauliWord.coeff_smul, PauliWord.coeff_smul]
    have hpair (P : Pauli) :
        (target2 h₂).coeff (Op.embed (Chain.shift ⟨i, by omega⟩ h₂) (bondPair P)) =
          if i = 0 ∧ P = .X then 1 else 0 := by
      rw [bondPair, embed_shift_word, PauliWord.coeff_matrix]
      by_cases hcond : i = 0 ∧ P = .X
      · rcases hcond with ⟨rfl, rfl⟩
        rw [ite_eq_left, ite_eq_left ⟨rfl, rfl⟩]
        funext k
        rw [target2, placed_on_interval ⟨0, by omega⟩ ![.X, .X] (by omega),
          placed_on_interval ⟨0, by omega⟩ (fun _ : Fin 2 => Pauli.X) (by omega)]
        by_cases hk : 0 ≤ k.val ∧ k.val < 0 + 2
        · rw [dite_eq_left hk, dite_eq_left hk]
          have h01 : k.val = 0 ∨ k.val = 1 := by omega
          rcases h01 with h0 | h1
          · simp [h0]
          · simp [h1]
        · rw [dite_eq_right hk, dite_eq_right hk]
      · rw [ite_eq_right hcond, ite_eq_right]
        intro heq
        apply hcond
        have hv0 := congrFun heq ⟨0, by omega⟩
        rw [target2, placed_on_interval ⟨0, by omega⟩ ![.X, .X] (by omega),
          placed_on_interval ⟨i, by omega⟩ (fun _ : Fin 2 => P) (by dsimp only; omega)] at hv0
        simp only [Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero,
          show (0 : ℕ) < 2 by omega, ↓reduceDIte] at hv0
        by_cases hi0 : i = 0
        · subst hi0
          simp only [Nat.zero_le, true_and, Nat.zero_add, show (0 : ℕ) < 2 by omega, ↓reduceDIte] at hv0
          exact ⟨rfl, hv0.symm⟩
        · have hnot : ¬ (i ≤ 0 ∧ 0 < i + 2) := by omega
          rw [dite_eq_right hnot] at hv0
          cases hv0
    rw [hpair .X, hpair .Y, hpair .Z]
    by_cases hi0 : i = 0 <;> simp [hi0]
  rw [hfield, mul_zero, add_zero, Finset.sum_congr rfl hbond]
  simp only [Finset.sum_ite_eq', Finset.mem_range, show 0 < N - 1 by omega, ↓reduceIte]

private def target4 {N : ℕ} (h₄ : 4 ≤ N) : PauliWord N :=
  placed ⟨0, by omega⟩ ![.X, .Z, .Z, .X]

private theorem target4_not_within_two {N : ℕ} (h₄ : 4 ≤ N) :
    ¬ (target4 h₄).Within 2 := by
  apply not_within_of_active_card
  let s : Finset (Fin N) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩}
  have hs_card : s.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp [Fin.ext_iff]
  have hsub : s ⊆ Finset.univ.filter fun i : Fin N => target4 h₄ i ≠ .I := by
    intro i hi
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [target4, placed_on_interval ⟨0, by omega⟩ ![.X, .Z, .Z, .X] (by omega)]
    rcases hi with rfl | rfl | rfl | rfl <;> simp
  have := Finset.card_le_card hsub
  omega

private theorem coeff_target4_embed_short {m N : ℕ} (h₄ : 4 ≤ N) (hm : m ≤ 3) (hmN : m ≤ N)
    {j : Fin N} (hj : j.val + m ≤ N) (A : Op (Fin 2) (Fin m)) :
    (target4 h₄).coeff (Op.embed (Chain.shift j hmN) A) = 0 := by
  have hmem : A ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix m)) := by
    rw [PauliWord.span_all]; trivial
  induction hmem using Submodule.span_induction with
  | zero => rw [Op.embed_zero, PauliWord.coeff_zero]
  | add X Y _ _ hX hY => rw [Op.embed_add, PauliWord.coeff_add, hX, hY, add_zero]
  | smul r X _ hX => rw [Op.embed_smul, PauliWord.coeff_smul, hX, mul_zero]
  | mem X hX =>
    obtain ⟨u, rfl⟩ := hX
    rw [embed_shift_word, PauliWord.coeff_matrix]
    apply ite_eq_right
    intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    have h3 := congrFun heq ⟨3, by omega⟩
    rw [target4, placed_on_interval ⟨0, by omega⟩ ![.X, .Z, .Z, .X] (by omega),
      placed_on_interval j u hj] at h0 h3
    by_cases h0in : j.val ≤ 0 ∧ 0 < j.val + m
    · have h3out : ¬ (j.val ≤ 3 ∧ 3 < j.val + m) := by omega
      rw [dite_eq_right h3out] at h3
      simp at h3
    · rw [dite_eq_right h0in] at h0
      simp at h0

private theorem coeff_target4_embed_pos {N : ℕ} (h₄ : 4 ≤ N)
    {j : Fin N} (hj : j.val + 4 ≤ N) (hjpos : 0 < j.val) (A : Op (Fin 2) (Fin 4)) :
    (target4 h₄).coeff (Op.embed (Chain.shift j h₄) A) = 0 := by
  have hmem : A ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix 4)) := by
    rw [PauliWord.span_all]; trivial
  induction hmem using Submodule.span_induction with
  | zero => rw [Op.embed_zero, PauliWord.coeff_zero]
  | add X Y _ _ hX hY => rw [Op.embed_add, PauliWord.coeff_add, hX, hY, add_zero]
  | smul r X _ hX => rw [Op.embed_smul, PauliWord.coeff_smul, hX, mul_zero]
  | mem X hX =>
    obtain ⟨u, rfl⟩ := hX
    rw [embed_shift_word, PauliWord.coeff_matrix]
    apply ite_eq_right
    intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    rw [target4, placed_on_interval ⟨0, by omega⟩ ![.X, .Z, .Z, .X] (by omega),
      placed_on_interval j u hj] at h0
    have h0out : ¬ (j.val ≤ 0 ∧ 0 < j.val + 4) := by omega
    rw [dite_eq_right h0out] at h0
    simp at h0

private theorem coeff_target4_embed0_w4 {N : ℕ} (h₄ : 4 ≤ N) (a b c d : Pauli) :
    (target4 h₄).coeff (Op.embed (Chain.shift ⟨0, by omega⟩ h₄) (w4 a b c d)) =
      if a = .X ∧ b = .Z ∧ c = .Z ∧ d = .X then 1 else 0 := by
  rw [w4, embed_shift_word, PauliWord.coeff_matrix]
  by_cases h : a = .X ∧ b = .Z ∧ c = .Z ∧ d = .X
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩
    simp [target4]
  · rw [ite_eq_right h, ite_eq_right]
    intro heq
    apply h
    have hv (k : Fin 4) : ![a, b, c, d] k = ![.X, .Z, .Z, .X] k := by
      have hk := congrFun heq ⟨k.val, by omega⟩
      rw [target4, placed_on_interval ⟨0, by omega⟩ ![.X, .Z, .Z, .X] (by omega),
        placed_on_interval ⟨0, by omega⟩ ![a, b, c, d] (by omega)] at hk
      simpa [k.isLt] using hk.symm
    exact ⟨hv 0, hv 1, hv 2, hv 3⟩

private theorem coeff_target4_openCharge (Jx Jy Jz : ℝ) {N : ℕ} (h₄ : 4 ≤ N) :
    (target4 h₄).coeff (openCharge Jx Jy Jz h₄) = 4 * (Jx : ℂ) ^ 2 * (Jy : ℂ) := by
  unfold openCharge
  rw [PauliWord.coeff_add, PauliWord.coeff_add, coeff_sum, coeff_sum, coeff_sum]
  have hsum2 : ∑ j ∈ Finset.range (N - 2),
      (target4 h₄).coeff (shiftOpen (by omega : 3 ≤ N) j (xyzU Jx Jy Jz)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hj' := Finset.mem_range.mp hj
      rw [shiftOpen_eq (by omega : 3 ≤ N) (by omega)]
      exact coeff_target4_embed_short h₄ (by decide) (by omega) (by dsimp only; omega) _
  have hsum3 : ∑ j ∈ Finset.range (N - 3),
      (target4 h₄).coeff (shiftOpen (by omega : 2 ≤ N) (j + 1) (xyzWitness Jx Jy Jz)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hj' := Finset.mem_range.mp hj
      rw [shiftOpen_eq (by omega : 2 ≤ N) (by omega)]
      exact coeff_target4_embed_short h₄ (by decide) (by omega) (by dsimp only; omega) _
  have hsum1 : ∑ j ∈ Finset.range (N - 3),
      (target4 h₄).coeff (shiftOpen h₄ j (xyzT Jx Jy Jz)) =
      (target4 h₄).coeff (Op.embed (Chain.shift ⟨0, by omega⟩ h₄) (xyzT Jx Jy Jz)) := by
    have hsplit : N - 3 = (N - 4) + 1 := by omega
    rw [hsplit, Finset.sum_range_succ']
    have hpos : ∑ j ∈ Finset.range (N - 4),
        (target4 h₄).coeff (shiftOpen h₄ (j + 1) (xyzT Jx Jy Jz)) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hj' := Finset.mem_range.mp hj
        rw [shiftOpen_eq h₄ (by omega)]
        exact coeff_target4_embed_pos h₄ (by dsimp only; omega) (by dsimp only; omega) _
    rw [hpos, zero_add, shiftOpen_eq h₄ (by omega)]
  rw [hsum1, hsum2, hsum3, add_zero, add_zero, xyzT_eq]
  simp only [Op.embed_add, Op.embed_smul, PauliWord.coeff_add, PauliWord.coeff_smul,
    coeff_target4_embed0_w4]
  norm_num

/-! ### Master open-chain refutation for diagonal full-rank models -/

private theorem interactionRange_diagParam {Jx Jy Jz hz : ℝ} (hJx : Jx ≠ 0) :
    Lean4QIntegrability.NoHigherLocalCharges.IsInteractionRange
      (openFree.family (diagParam Jx Jy Jz hz)) 2 := by
  refine ⟨⟨0, fun N _ _ => hamiltonian_mem_rangeLE .openFree (diagParam Jx Jy Jz hz) N⟩, ?_⟩
  rintro t ⟨M, hev⟩
  by_contra hlt
  have ht1 : t ≤ 1 := by omega
  have hN2 : 2 ≤ max M 2 := le_max_right M 2
  have hN1 : 1 ≤ max M 2 := by omega
  have hmem : hamiltonian .openFree (diagParam Jx Jy Jz hz) (max M 2) ∈
      Chain.rangeLE (Fin 2) .openFree (max M 2) 1 :=
    Chain.rangeLE_mono ht1 (hev (max M 2) hN1 (le_max_left M 2))
  have hzero := PauliWord.coeff_eq_zero_of_not_within hmem (target2 hN2) (target2_not_within_one hN2)
  rw [coeff_target2_hamiltonian Jx Jy Jz hz hN2] at hzero
  exact Complex.ofReal_ne_zero.mpr hJx hzero

private theorem diagParam_refutes {Jx Jy Jz hz : ℝ}
    (hJx : Jx ≠ 0) (hJy : Jy ≠ 0) (hcond : hz = 0 ∨ Jx = Jy) :
    ¬ Lean4QIntegrability.NoHigherLocalCharges.Satisfies
        (openFree.family (diagParam Jx Jy Jz hz)) := by
  apply Lean4QIntegrability.NoHigherLocalCharges.not_of_cofinal_charges
    (interactionRange_diagParam hJx) (by decide : 2 < 4)
  intro B
  let N := max B 4
  have hN4 : 4 ≤ N := le_max_right B 4
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  refine ⟨N, hN1, le_max_left B 4, openCharge Jx Jy Jz hN4,
    ⟨openCharge_mem_rangeLE Jx Jy Jz hN4, ?_⟩, ?_⟩
  · change Commute (hamiltonian .openFree (diagParam Jx Jy Jz hz) N) (openCharge Jx Jy Jz hN4)
    rw [hamiltonian_diagParam_openFree Jx Jy Jz hz hN2]
    rcases hcond with rfl | rfl
    · simp only [Complex.ofReal_zero, zero_smul, add_zero]
      exact commute_exchange_openCharge Jx Jy Jz hN4
    · exact (commute_exchange_openCharge Jx Jx Jz hN4).add_left
        ((commute_totalZ_openCharge Jx Jz hN4).smul_left (hz : ℂ))
  · intro hmem
    change openCharge Jx Jy Jz hN4 ∈ Chain.rangeLE (Fin 2) .openFree N 2 at hmem
    have hzero := PauliWord.coeff_eq_zero_of_not_within hmem (target4 hN4) (target4_not_within_two hN4)
    rw [coeff_target4_openCharge Jx Jy Jz hN4] at hzero
    have hne : (4 : ℂ) * (Jx : ℂ) ^ 2 * (Jy : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hJx)))
        (Complex.ofReal_ne_zero.mpr hJy)
    exact hne hzero

/-! ### Transport under uniform spin-frame conjugation and site-dependent open-chain twist -/

private theorem refutes_of_conj {p q : Parameters} {S T : Matrix (Fin 2) (Fin 2) ℂ}
    (inv : S * T = 1)
    (hham : ∀ N : ℕ, conj S T (hamiltonian .openFree p N) = hamiltonian .openFree q N)
    (href : ¬ Lean4QIntegrability.NoHigherLocalCharges.Satisfies (openFree.family q)) :
    ¬ Lean4QIntegrability.NoHigherLocalCharges.Satisfies (openFree.family p) := by
  have rev := mul_eq_one_comm.mp inv
  have hmem {N s : ℕ} (A : Op (Fin 2) (Fin N)) :
      conj S T A ∈ Chain.rangeLE (Fin 2) .openFree N s ↔
        A ∈ Chain.rangeLE (Fin 2) .openFree N s := by
    refine ⟨fun h => ?_, conj_mem_rangeLE inv⟩
    simpa only [conj_conj inv] using conj_mem_rangeLE rev h
  have hrange (s : ℕ) :
      Lean4QIntegrability.NoHigherLocalCharges.EventualRange (openFree.family p) s ↔
      Lean4QIntegrability.NoHigherLocalCharges.EventualRange (openFree.family q) s := by
    constructor <;> rintro ⟨M, hM⟩ <;> refine ⟨M, fun N hN hMN => ?_⟩
    · change hamiltonian .openFree q N ∈ Chain.rangeLE (Fin 2) .openFree N s
      rw [← hham N]
      exact (hmem _).mpr (hM N hN hMN)
    · change hamiltonian .openFree p N ∈ Chain.rangeLE (Fin 2) .openFree N s
      exact (hmem _).mp (by rw [hham N]; exact hM N hN hMN)
  intro ⟨r, hr, hsat⟩
  apply href
  refine ⟨r, ⟨(hrange r).mp hr.1, fun s hs => hr.2 ((hrange s).mpr hs)⟩, fun k hk => ?_⟩
  obtain ⟨B, hB⟩ := hsat k hk
  refine ⟨B, fun N hN hBN Q hQ => ?_⟩
  let Q' : Op (Fin 2) (Fin N) := Q
  change Q' ∈ Chain.rangeLE (Fin 2) .openFree N r
  have hQ' : Chain.IsLocalCharge .openFree k (hamiltonian .openFree p N) (conj T S Q') := by
    have hback : hamiltonian .openFree p N = conj T S (hamiltonian .openFree q N) := by
      rw [← hham N, conj_conj inv]
    rw [hback]
    exact isLocalCharge_conj rev hQ
  have hle : conj T S Q' ∈ Chain.rangeLE (Fin 2) .openFree N r := hB N hN hBN (conj T S Q') hQ'
  simpa only [conj_conj rev] using (hmem (conj T S Q')).mpr hle

private theorem refutes_in_oriented_frame (p : Parameters) (O : Matrix (Fin 3) (Fin 3) ℝ)
    (orth : O.transpose * O = 1) (orient : O.col 1 = crossProduct (O.col 2) (O.col 0))
    (href : ¬ Lean4QIntegrability.NoHigherLocalCharges.Satisfies
      (openFree.family (coordinates p O))) :
    ¬ Lean4QIntegrability.NoHigherLocalCharges.Satisfies (openFree.family p) := by
  obtain ⟨S, T, inv, hham⟩ := hamiltonian_in_frame p O orth orient
  exact refutes_of_conj inv (fun N => hham .openFree N) href

private theorem applicable_openFree (p : Parameters) :
    Lean4QIntegrability.NoHigherLocalCharges.Applicable (openFree.family p) :=
  ⟨le_rfl, fun M => ⟨max 1 M, le_max_left 1 M, le_max_right 1 M⟩,
    fun N _ => hamiltonian_isHermitian .openFree p N,
    2, 0, fun N _ _ => hamiltonian_mem_rangeLE .openFree p N⟩

/-! ### Site-dependent single-site diagonal twist on open chains (for `chiralFullRankAxial`) -/

private noncomputable def phaseMat (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, w]

private theorem phaseMat_mul (u v : ℂ) : phaseMat u * phaseMat v = phaseMat (u * v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseMat]

private theorem phaseMat_one : phaseMat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseMat]

private noncomputable def siteTwist {N : ℕ} (z : ℂ) (Q : Op (Fin 2) (Fin N)) : Op (Fin 2) (Fin N) :=
  Op.tensor (fun j : Fin N => phaseMat (z ^ j.val)) * Q *
    Op.tensor (fun j : Fin N => phaseMat ((z⁻¹) ^ j.val))

private theorem siteTwist_inv_mul {N : ℕ} {z : ℂ} (hz : z ≠ 0) :
    Op.tensor (fun j : Fin N => phaseMat (z ^ j.val)) *
      Op.tensor (fun j : Fin N => phaseMat ((z⁻¹) ^ j.val)) = 1 := by
  rw [Op.tensor_mul]
  have hfun : (fun j : Fin N => phaseMat (z ^ j.val) * phaseMat ((z⁻¹) ^ j.val)) =
      fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    funext j
    rw [phaseMat_mul, ← mul_pow, mul_inv_cancel₀ hz, one_pow, phaseMat_one]
  rw [hfun, IsingMixed.tensor_one]

private theorem siteTwist_mul_inv {N : ℕ} {z : ℂ} (hz : z ≠ 0) :
    Op.tensor (fun j : Fin N => phaseMat ((z⁻¹) ^ j.val)) *
      Op.tensor (fun j : Fin N => phaseMat (z ^ j.val)) = 1 := by
  have h := siteTwist_inv_mul (N := N) (inv_ne_zero hz)
  simpa only [inv_inv] using h

private theorem siteTwist_add {N : ℕ} (z : ℂ) (A B : Op (Fin 2) (Fin N)) :
    siteTwist z (A + B) = siteTwist z A + siteTwist z B := by
  simp only [siteTwist, mul_add, add_mul]

private theorem siteTwist_smul {N : ℕ} (z c : ℂ) (A : Op (Fin 2) (Fin N)) :
    siteTwist z (c • A) = c • siteTwist z A := by
  simp only [siteTwist, Matrix.mul_smul, Matrix.smul_mul]

private theorem siteTwist_sum {α : Type*} {N : ℕ} (z : ℂ) (s : Finset α)
    (f : α → Op (Fin 2) (Fin N)) :
    siteTwist z (∑ x ∈ s, f x) = ∑ x ∈ s, siteTwist z (f x) := by
  simp only [siteTwist, Finset.mul_sum, Finset.sum_mul]

private theorem siteTwist_one {N : ℕ} {z : ℂ} (hz : z ≠ 0) :
    siteTwist z (1 : Op (Fin 2) (Fin N)) = 1 := by
  rw [siteTwist, mul_one, siteTwist_inv_mul hz]

private theorem siteTwist_mul {N : ℕ} {z : ℂ} (hz : z ≠ 0) (A B : Op (Fin 2) (Fin N)) :
    siteTwist z (A * B) = siteTwist z A * siteTwist z B := by
  simp only [siteTwist, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Op.tensor fun j : Fin N => phaseMat ((z⁻¹) ^ j.val)),
    siteTwist_mul_inv hz, Matrix.one_mul]

private theorem siteTwist_inv {N : ℕ} {z : ℂ} (hz : z ≠ 0) (A : Op (Fin 2) (Fin N)) :
    siteTwist z⁻¹ (siteTwist z A) = A := by
  simp only [siteTwist, inv_inv, Matrix.mul_assoc]
  rw [siteTwist_mul_inv hz, Matrix.mul_one, ← Matrix.mul_assoc, siteTwist_mul_inv hz,
    Matrix.one_mul]

private theorem siteTwist_embed {m N : ℕ} {z : ℂ} (hz : z ≠ 0)
    (e : Fin m ↪ Fin N) (B : Op (Fin 2) (Fin m)) :
    siteTwist z (Op.embed e B) =
      Op.embed e (Op.tensor (fun a : Fin m => phaseMat (z ^ (e a).val)) * B *
        Op.tensor (fun a : Fin m => phaseMat ((z⁻¹) ^ (e a).val))) := by
  have hmem : B ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix m)) := by
    rw [PauliWord.span_all]; trivial
  induction hmem using Submodule.span_induction with
  | zero => simp [siteTwist]
  | add X Y _ _ hX hY =>
    rw [Op.embed_add, siteTwist_add, hX, hY, ← Op.embed_add, mul_add, add_mul]
  | smul r X _ hX =>
    rw [Op.embed_smul, siteTwist_smul, hX, ← Op.embed_smul, Matrix.mul_smul, Matrix.smul_mul]
  | mem X hX =>
    obtain ⟨u, rfl⟩ := hX
    classical
    rw [PauliWord.matrix, PauliString.toOp, IsingMixed.embed_tensor, siteTwist,
      Op.tensor_mul, Op.tensor_mul, Op.tensor_mul, Op.tensor_mul, IsingMixed.embed_tensor]
    congr 1
    funext k
    by_cases hmemk : ∃ a, e a = k
    · obtain ⟨a, rfl⟩ := hmemk
      rw [e.injective.extend_apply, e.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ hmemk, Function.extend_apply' _ _ _ hmemk, mul_one,
        phaseMat_mul, ← mul_pow, mul_inv_cancel₀ hz, one_pow, phaseMat_one]

private theorem siteTwist_mem_rangeLE {N r : ℕ} {z : ℂ} (hz : z ≠ 0)
    {A : Op (Fin 2) (Fin N)} (hA : A ∈ Chain.rangeLE (Fin 2) .openFree N r) :
    siteTwist z A ∈ Chain.rangeLE (Fin 2) .openFree N r := by
  induction hA using Submodule.span_induction with
  | zero => simp [siteTwist]
  | add X Y _ _ hX hY => rw [siteTwist_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [siteTwist_smul]; exact Submodule.smul_mem _ c hX
  | mem X hX =>
    rcases hX with rfl | ⟨m, hle, hmr, j, hj, B, rfl⟩
    · rw [siteTwist_one hz]; exact Chain.one_mem_rangeLE
    · rw [siteTwist_embed hz]
      exact Chain.embed_shift_mem_rangeLE hle hmr hj _

private theorem siteTwist_siteZ {N : ℕ} {z : ℂ} (hz : z ≠ 0) (k : Fin N) :
    siteTwist z (Op.site Pauli.Z.matrix k) = Op.site Pauli.Z.matrix k := by
  classical
  unfold Op.site
  rw [siteTwist, Op.tensor_mul, Op.tensor_mul]
  congr 1
  funext j
  by_cases hjk : j = k
  · subst hjk
    simp only [Function.update_self]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [phaseMat, Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two,
        mul_inv_cancel₀ (pow_ne_zero j.val hz)]
  · simp only [Function.update_of_ne hjk, mul_one]
    rw [phaseMat_mul, ← mul_pow, mul_inv_cancel₀ hz, one_pow, phaseMat_one]

private theorem bond_phase_twist {J x d K b : ℝ} {w z : ℂ}
    (hw : w ≠ 0) (hz : z ≠ 0) (hpos : z * (J : ℂ) = (x : ℂ) + Complex.I * (d : ℂ))
    (hneg : z⁻¹ * (J : ℂ) = (x : ℂ) - Complex.I * (d : ℂ)) :
    Op.tensor ![phaseMat w, phaseMat (w * z)] * bondDensity (axisParameters J K b) *
      Op.tensor ![phaseMat w⁻¹, phaseMat (w⁻¹ * z⁻¹)] =
    bondDensity (chiralAxis x d K b) := by
  have hw1 : w * w⁻¹ = 1 := mul_inv_cancel₀ hw
  have hz1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have hdiag (u v : ℂ) :
      Op.tensor ![phaseMat u, phaseMat v] =
        Matrix.diagonal (fun s : Fin 2 → Fin 2 =>
          (if s 0 = 0 then (1 : ℂ) else u) * (if s 1 = 0 then (1 : ℂ) else v)) := by
    ext s t
    have hcfg (q : Fin 2 → Fin 2) : q = ![q 0, q 1] := by funext i; fin_cases i <;> rfl
    rw [hcfg s, hcfg t]
    generalize s 0 = a; generalize s 1 = c; generalize t 0 = e; generalize t 1 = f
    fin_cases a <;> fin_cases c <;> fin_cases e <;> fin_cases f <;>
      simp [Op.tensor_apply, Fin.prod_univ_two, phaseMat]
  rw [hdiag w (w * z), hdiag w⁻¹ (w⁻¹ * z⁻¹)]
  ext s t
  have hcfg (q : Fin 2 → Fin 2) : q = ![q 0, q 1] := by funext i; fin_cases i <;> rfl
  rw [hcfg s, hcfg t]
  generalize s 0 = a; generalize s 1 = c; generalize t 0 = e; generalize t 1 = f
  fin_cases a <;> fin_cases c <;> fin_cases e <;> fin_cases f <;>
    norm_num [Matrix.diagonal_mul, Matrix.mul_diagonal, bondDensity, axisParameters, chiralAxis,
      SpinHalfNearestNeighbor.axis, PauliString.toOp, Fin.sum_univ_three, Fin.prod_univ_two,
      Pauli.matrix, Matrix.diagonal_apply, Complex.I_mul_I] <;>
    first
    | linear_combination (K : ℂ) * hw1
    | linear_combination (K : ℂ) * (z * z⁻¹ * hw1 + hz1)
    | linear_combination (K : ℂ) * ((w * w⁻¹ + 1) * (z * z⁻¹) * hw1 + hz1)
    | linear_combination -(K : ℂ) * hw1
    | linear_combination -(K : ℂ) * (z * z⁻¹ * hw1 + hz1)
    | linear_combination -(K : ℂ) * ((w * w⁻¹ + 1) * (z * z⁻¹) * hw1 + hz1)
    | linear_combination (2 * z * (J : ℂ)) * hw1 + 2 * hpos
    | linear_combination (2 * z⁻¹ * (J : ℂ)) * hw1 + 2 * hneg

private theorem siteTwist_hamiltonian_chiral {J x d K b : ℝ} {z : ℂ}
    (hz : z ≠ 0) (hpos : z * (J : ℂ) = (x : ℂ) + Complex.I * (d : ℂ))
    (hneg : z⁻¹ * (J : ℂ) = (x : ℂ) - Complex.I * (d : ℂ)) (N : ℕ) :
    siteTwist z (hamiltonian .openFree (axisParameters J K b) N) =
      hamiltonian .openFree (chiralAxis x d K b) N := by
  unfold hamiltonian
  rw [siteTwist_add]
  congr 1
  · by_cases h₂ : 2 ≤ N
    · rw [dite_eq_left h₂, dite_eq_left h₂, Chain.translationSum, Chain.translationSum,
        siteTwist_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [siteTwist_embed hz]
      congr 1
      have h0 : (Chain.shift j h₂ (0 : Fin 2)).val = j.val := by
        simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt (by omega : j.val < N)]
      have h1 : (Chain.shift j h₂ (1 : Fin 2)).val = j.val + 1 := by
        simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt (by omega : j.val + 1 < N)]
      have hL : (fun a : Fin 2 => phaseMat (z ^ (Chain.shift j h₂ a).val)) =
          ![phaseMat (z ^ j.val), phaseMat (z ^ j.val * z)] := by
        funext a; fin_cases a
        · change phaseMat (z ^ (Chain.shift j h₂ (0 : Fin 2)).val) = phaseMat (z ^ j.val)
          rw [h0]
        · change phaseMat (z ^ (Chain.shift j h₂ (1 : Fin 2)).val) = phaseMat (z ^ j.val * z)
          rw [h1, pow_succ]
      have hR : (fun a : Fin 2 => phaseMat ((z⁻¹) ^ (Chain.shift j h₂ a).val)) =
          ![phaseMat ((z ^ j.val)⁻¹), phaseMat ((z ^ j.val)⁻¹ * z⁻¹)] := by
        funext a; fin_cases a
        · change phaseMat ((z⁻¹) ^ (Chain.shift j h₂ (0 : Fin 2)).val) = phaseMat ((z ^ j.val)⁻¹)
          rw [h0, inv_pow]
        · change phaseMat ((z⁻¹) ^ (Chain.shift j h₂ (1 : Fin 2)).val) =
              phaseMat ((z ^ j.val)⁻¹ * z⁻¹)
          rw [h1, pow_succ, inv_pow]
      rw [hL, hR]
      exact bond_phase_twist (pow_ne_zero j.val hz) hz hpos hneg
    · rw [dite_eq_right h₂, dite_eq_right h₂]; simp [siteTwist]
  · rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have ha0 : (axisParameters J K b).b 0 = 0 := rfl
    have ha1 : (axisParameters J K b).b 1 = 0 := rfl
    have ha2 : (axisParameters J K b).b 2 = b := rfl
    have hc0 : (chiralAxis x d K b).b 0 = 0 := rfl
    have hc1 : (chiralAxis x d K b).b 1 = 0 := rfl
    have hc2 : (chiralAxis x d K b).b 2 = b := rfl
    have hZ : SpinHalfNearestNeighbor.axis 2 = Pauli.Z := rfl
    simp only [ha0, ha1, ha2, hc0, hc1, hc2, Complex.ofReal_zero, zero_smul, zero_add, hZ,
      siteTwist_smul, siteTwist_sum, siteTwist_siteZ hz]

/-! ### Four verified open free-end subdomain theorems -/

/-- Open free-end zero-field XYZ chains refute `NoHigherLocalCharges`. -/
public theorem openFreeXYZZeroField :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.openFree.xyzZeroField where
  nonempty := periodicXYZZeroField.nonempty
  applicable p _ := applicable_openFree p
  satisfies p hp := by
    obtain ⟨O, x, y, t, orth, orient, hJ, hb, hx, hy, _, _⟩ :=
      LocalConservedQuantityHierarchy.XYZZeroField.exists_frame p hp
    apply refutes_in_oriented_frame p O orth orient
    have hq : coordinates p O = diagParam x y t 0 := by
      cases hc : coordinates p O with
      | mk J b =>
        simp only [hc] at hJ hb
        subst hJ; subst hb
        congr 1
        funext i; fin_cases i <;> rfl
    rw [hq]
    exact diagParam_refutes hx hy (Or.inl rfl)

/-- Open free-end axial-field XXZ chains refute `NoHigherLocalCharges`. -/
public theorem openFreeXXZAxialField :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.openFree.xxzAxialField where
  nonempty := periodicXXZAxialField.nonempty
  applicable p _ := applicable_openFree p
  satisfies p hp := by
    let f := Classical.choice (LocalConservedQuantityHierarchy.XXZAxialField.exists_physicalFrame p hp)
    have hham (N : ℕ) :
        conj f.rotation f.rotation (hamiltonian .openFree p N) =
          hamiltonian .openFree (diagParam f.planar f.planar f.axial f.fieldStrength) N := by
      have hback : conj f.rotation f.rotation
          (hamiltonian .openFree (axisParameters f.planar f.axial f.fieldStrength) N) =
          hamiltonian .openFree p N := f.transport_hamiltonian .openFree N
      have hdiag : axisParameters f.planar f.axial f.fieldStrength =
          diagParam f.planar f.planar f.axial f.fieldStrength := rfl
      rw [hdiag] at hback
      rw [← hback, conj_conj f.involution]
    exact refutes_of_conj f.involution hham
      (diagParam_refutes f.planar_ne_zero f.planar_ne_zero (Or.inr rfl))

private theorem perpendicular_unit (z : Fin 3 → ℝ) :
    ∃ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ z = 0 := by
  by_cases h : z 0 = 0
  · exact ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three],
      by simp [dotProduct, Fin.sum_univ_three, h]⟩
  let w : Fin 3 → ℝ := ![-z 1, z 0, 0]
  have hw : w ≠ 0 := fun eq => h (congrFun eq 1)
  have wz : w ⬝ᵥ z = 0 := by simp [w, dotProduct, Fin.sum_univ_three, mul_comm]
  obtain ⟨x, r, hr, wx, xx⟩ := SpinFrame.unit_direction w hw
  rw [wx, smul_dotProduct, smul_eq_mul] at wz
  exact ⟨x, xx, (mul_eq_zero.mp wz).resolve_left hr.ne'⟩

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

/-- Open free-end isotropic XXX chains with arbitrary uniform field refute `NoHigherLocalCharges`. -/
public theorem openFreeXXX :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.openFree.xxx where
  nonempty := periodicXXX.nonempty
  applicable p _ := applicable_openFree p
  satisfies p hp := by
    obtain ⟨a, ha, hJ⟩ := (full_rank_scalar_iff p).mp hp
    by_cases hb0 : p.b = 0
    · have hp_eq : p = diagParam a a a 0 := by
        cases p with
        | mk J b =>
          simp only at hJ hb0
          subst hJ; subst hb0
          congr 1
          · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
          · funext i; fin_cases i <;> rfl
      rw [hp_eq]
      exact diagParam_refutes ha ha (Or.inl rfl)
    · obtain ⟨z, rb, hrb, hbz, zz⟩ := SpinFrame.unit_direction p.b hb0
      obtain ⟨x, xx, xz⟩ := perpendicular_unit z
      let O := frameMatrix x z
      obtain ⟨horth, horient⟩ := oriented_frame_of_unit_pair xx zz xz
      apply refutes_in_oriented_frame p O horth horient
      have hq : coordinates p O = diagParam a a a rb := by
        unfold coordinates diagParam
        congr 1
        · rw [hJ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, horth]
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
        · funext i
          change O.col i ⬝ᵥ p.b = ![0, 0, rb] i
          rw [hbz, dotProduct_smul, smul_eq_mul]
          have hcol2 : O.col 2 = z := by funext k; rfl
          have di : O.col i ⬝ᵥ z = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 := by
            have hi2 : O.col i ⬝ᵥ O.col 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 :=
              congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i 2) horth
            simpa [hcol2] using hi2
          rw [di]
          fin_cases i <;> simp [Matrix.one_apply]
      rw [hq]
      exact diagParam_refutes ha ha (Or.inr rfl)

/-- Open free-end normal full-rank nonsymmetric chains with axial field refute
`NoHigherLocalCharges` via an open-chain site-dependent diagonal unitary twist. -/
public theorem openFreeChiralFullRankAxial :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.openFree.chiralFullRankAxial where
  nonempty := by
    refine ⟨⟨!![0, -1, 0; 1, 0, 0; 0, 0, 1], ![0, 0, 1]⟩, ?_, ?_, ?_, ?_⟩
    · intro h; have e := h.apply 0 1; norm_num at e
    · norm_num [Matrix.det_fin_three]
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three]
    · funext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  applicable p _ := applicable_openFree p
  satisfies p hp := by
    obtain ⟨O, x, d, K, b, orth, orient, hd, hcoord⟩ :=
      LocalConservedQuantityHierarchy.ChiralFullRankAxial.exists_frame p hp
    apply refutes_in_oriented_frame p O orth orient
    rw [hcoord]
    let J : ℝ := Real.sqrt (x ^ 2 + d ^ 2)
    have hsq_pos : 0 < x ^ 2 + d ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hd)
    have hJ_pos : 0 < J := Real.sqrt_pos.mpr hsq_pos
    have hJ_ne : J ≠ 0 := hJ_pos.ne'
    have hJ_sq : (J : ℂ) ^ 2 = (x : ℂ) ^ 2 + (d : ℂ) ^ 2 := by
      have h := Real.sq_sqrt hsq_pos.le
      exact_mod_cast h
    let z : ℂ := ((x : ℂ) + Complex.I * (d : ℂ)) / (J : ℂ)
    have hJ_c : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ_ne
    have hpos : z * (J : ℂ) = (x : ℂ) + Complex.I * (d : ℂ) := div_mul_cancel₀ _ hJ_c
    have hprod : ((x : ℂ) + Complex.I * (d : ℂ)) * ((x : ℂ) - Complex.I * (d : ℂ)) = (J : ℂ) ^ 2 := by
      rw [hJ_sq]
      linear_combination -(d : ℂ) ^ 2 * Complex.I_sq
    have hz_ne : z ≠ 0 := by
      intro h0
      have hnum : (x : ℂ) + Complex.I * (d : ℂ) = 0 := by
        simpa [h0] using hpos.symm
      rw [hnum, zero_mul] at hprod
      exact pow_ne_zero 2 hJ_c hprod.symm
    have hinv_eq : z⁻¹ = ((x : ℂ) - Complex.I * (d : ℂ)) / (J : ℂ) := by
      apply inv_eq_of_mul_eq_one_right
      dsimp only [z]
      rw [div_mul_div_comm, hprod, sq, div_self (mul_ne_zero hJ_c hJ_c)]
    have hneg : z⁻¹ * (J : ℂ) = (x : ℂ) - Complex.I * (d : ℂ) := by
      rw [hinv_eq, div_mul_cancel₀ _ hJ_c]
    have haxis : axisParameters J K b = diagParam J J K b := rfl
    have href : ¬ Lean4QIntegrability.NoHigherLocalCharges.Satisfies
        (openFree.family (axisParameters J K b)) := by
      rw [haxis]
      exact diagParam_refutes hJ_ne hJ_ne (Or.inr rfl)
    have hmem {N s : ℕ} (A : Op (Fin 2) (Fin N)) :
        siteTwist z A ∈ Chain.rangeLE (Fin 2) .openFree N s ↔
          A ∈ Chain.rangeLE (Fin 2) .openFree N s := by
      refine ⟨fun h => ?_, siteTwist_mem_rangeLE hz_ne⟩
      simpa only [siteTwist_inv hz_ne] using siteTwist_mem_rangeLE (inv_ne_zero hz_ne) h
    have hrange (s : ℕ) :
        Lean4QIntegrability.NoHigherLocalCharges.EventualRange
          (openFree.family (chiralAxis x d K b)) s ↔
        Lean4QIntegrability.NoHigherLocalCharges.EventualRange
          (openFree.family (axisParameters J K b)) s := by
      constructor <;> rintro ⟨M, hM⟩ <;> refine ⟨M, fun N hN hMN => ?_⟩
      · change hamiltonian .openFree (axisParameters J K b) N ∈ Chain.rangeLE (Fin 2) .openFree N s
        exact (hmem _).mp (by rw [siteTwist_hamiltonian_chiral hz_ne hpos hneg N]; exact hM N hN hMN)
      · change hamiltonian .openFree (chiralAxis x d K b) N ∈ Chain.rangeLE (Fin 2) .openFree N s
        rw [← siteTwist_hamiltonian_chiral hz_ne hpos hneg N]
        exact (hmem _).mpr (hM N hN hMN)
    intro ⟨r, hr, hsat⟩
    apply href
    refine ⟨r, ⟨(hrange r).mp hr.1, fun s hs => hr.2 ((hrange s).mpr hs)⟩, fun k hk => ?_⟩
    obtain ⟨B, hB⟩ := hsat k hk
    refine ⟨B, fun N hN hBN Q hQ => ?_⟩
    let Q' : Op (Fin 2) (Fin N) := Q
    change Q' ∈ Chain.rangeLE (Fin 2) .openFree N r
    have hQ' : Chain.IsLocalCharge .openFree k
        (hamiltonian .openFree (chiralAxis x d K b) N) (siteTwist z Q') := by
      refine ⟨siteTwist_mem_rangeLE hz_ne hQ.1, ?_⟩
      rw [← siteTwist_hamiltonian_chiral hz_ne hpos hneg N, Commute, SemiconjBy,
        ← siteTwist_mul hz_ne, ← siteTwist_mul hz_ne]
      exact congrArg (siteTwist z) hQ.2.eq
    have hle : siteTwist z Q' ∈ Chain.rangeLE (Fin 2) .openFree N r :=
      hB N hN hBN (siteTwist z Q') hQ'
    exact (hmem Q').mp hle

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
