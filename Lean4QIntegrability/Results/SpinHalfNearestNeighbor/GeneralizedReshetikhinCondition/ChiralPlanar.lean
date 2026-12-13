module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition
import Lean4QIntegrability.Knowledge.Pauli.Window
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.ZeroCorrection
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial.Bonds
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial.Torque
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYNormalField.Field
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable.StrictPart
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Periodic `GeneralizedReshetikhinCondition` proof for `chiralPlanarNormalField` using an
explicit coordinate-free Hermitian two-site correction `A`:

Let `n ≠ 0` be the common left and right null vector (`J n = Jᵀ n = 0`), `b = t n`, and
`w = ![J 1 2 - J 2 1, J 2 0 - J 0 2, J 0 1 - J 1 0] = α n` (`α ≠ 0`). Set
* `A_mat = (-2 t α) • (‖n‖² I - n nᵀ)` (real symmetric `3 × 3`),
* `A_site = (-2 (tr J)) • w = (-2 (tr J) α) • n` (real `Fin 3 → ℝ`),
* `A = exchange A_mat + firstSite (zeeman A_site)` (Hermitian on two sites).

Then `Q_N = i ∑_j [u_j, u_{j+1}] + ∑_j A_j` commutes with `H_N` for every `N ≥ 4` via three
exact polynomial identities (orders `0`, `1`, `2` in `t`), and lies in `rangeLE 3 \ rangeLE 2`
for every `N ≥ 6` because every nonsymmetric planar matrix has a nonzero three-site triple
coefficient. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart charge)
open ReshetikhinCondition (leftBond rightBond)
open NoHigherLocalCharges.XYZZeroField
open NoHigherLocalCharges.XXZAxialField (zeeman fieldVector hamiltonian_eq firstSite secondSite
  pair pair_mul firstSite_zeeman secondSite_zeeman exchange_eq_pairs zeeman_commutator
  embed_firstSite embed_secondSite torque)
open NoHigherLocalCharges.XYNormalField (field_lie_bond)
open NoHigherLocalCharges.ChiralFullRankAxial (crossMatrix double_commutator separated)
open NotApplicable (strictPart_eq_bondDensity)
open Results.XXZ.NoHigherLocalCharges.ZeroField (commute_embed_of_disjoint embed_leftBond
  embed_rightBond embed_lie lie_translationSum_lie_bonds translationSum_lie_bonds next next_apply)
open Chain (shift offset)

attribute [local instance] LieRing.ofAssociativeRing

/-! ### Antisymmetric axis and alignment with the common normal -/

private def antiAxis (J : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![J 1 2 - J 2 1, J 2 0 - J 0 2, J 0 1 - J 1 0]

private theorem crossMatrix_antiAxis (J : Matrix (Fin 3) (Fin 3) ℝ) :
    crossMatrix (antiAxis J) = J.transpose - J := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix, antiAxis]

private theorem crossMatrix_mulVec (v w : Fin 3 → ℝ) :
    (crossMatrix v).mulVec w = crossProduct v w := by
  funext i
  fin_cases i <;>
    simp [crossMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

private theorem exists_antiAxis_multiple {J : Matrix (Fin 3) (Fin 3) ℝ} {n : Fin 3 → ℝ}
    (hn : n ≠ 0) (hJn : J.mulVec n = 0) (hJTn : J.transpose.mulVec n = 0) :
    ∃ α : ℝ, antiAxis J = α • n := by
  have hcross : crossProduct n (antiAxis J) = 0 := by
    have h1 : crossProduct (antiAxis J) n = 0 := by
      rw [← crossMatrix_mulVec, crossMatrix_antiAxis, Matrix.sub_mulVec, hJTn, hJn, sub_self]
    rw [← cross_anticomm, h1, neg_zero]
  have hdep := mt crossProduct_ne_zero_iff_linearIndependent.mpr (not_ne_iff.mpr hcross)
  rw [LinearIndependent.pair_iff' hn, not_forall_not] at hdep
  obtain ⟨α, hα⟩ := hdep
  exact ⟨α, hα.symm⟩

private theorem antiAxis_ne_zero {p : Parameters} (hns : nonsymmetricExchange p) :
    antiAxis p.J ≠ 0 := by
  intro hz
  apply hns
  have h := crossMatrix_antiAxis p.J
  rw [hz] at h
  have h0 : crossMatrix (0 : Fin 3 → ℝ) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [crossMatrix]
  rw [h0] at h
  exact (sub_eq_zero.mp h.symm)

/-! ### Hermitian two-site correction matrices -/

private noncomputable def corrMat (t α : ℝ) (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let n2 : ℝ := n 0 * n 0 + n 1 * n 1 + n 2 * n 2
  (-2 * t * α) • (n2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Matrix.vecMulVec n n)

private noncomputable def corrSite (J : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  (-2 * J.trace) • antiAxis J

private noncomputable def corrOp (p : Parameters) (t α : ℝ) (n : Fin 3 → ℝ) :
    Op (Fin 2) (Fin 2) :=
  exchange ((corrMat t α n).map Complex.ofReal) +
    firstSite (zeeman (fun i => (corrSite p.J i : ℂ)))

private theorem exchange_ofReal_isHermitian (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (exchange (M.map Complex.ofReal)).IsHermitian := by
  rw [Matrix.IsHermitian, exchange, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have herm : (PauliWord.matrix ![axis a, axis b]).conjTranspose =
      PauliWord.matrix ![axis a, axis b] := PauliString.toOp_isHermitian _
  rw [Matrix.conjTranspose_smul, herm]
  simp

private theorem firstSite_zeeman_ofReal_isHermitian (v : Fin 3 → ℝ) :
    (firstSite (zeeman (fun i => (v i : ℂ)))).IsHermitian := by
  rw [firstSite_zeeman, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have herm : (pair (axis i) .I).IsHermitian := PauliString.toOp_isHermitian _
  rw [Matrix.conjTranspose_smul, herm.eq, Complex.star_def, Complex.conj_ofReal]

private theorem corrOp_isHermitian (p : Parameters) (t α : ℝ) (n : Fin 3 → ℝ) :
    (corrOp p t α n).IsHermitian :=
  (exchange_ofReal_isHermitian _).add (firstSite_zeeman_ofReal_isHermitian _)

/-! ### Exact algebraic identities (Orders 0, 1, 2) -/

private theorem separated_zero_of_planar {A : Matrix (Fin 3) (Fin 3) ℂ} {n : Fin 3 → ℝ}
    (hn : n ≠ 0) (hAn : A.mulVec (fun i => (n i : ℂ)) = 0)
    (hATn : A.transpose.mulVec (fun i => (n i : ℂ)) = 0) :
    A * (A.transpose * A.transpose - A.trace • A.transpose) -
      (A.transpose * A.transpose - A.trace • A.transpose) * A = 0 := by
  have r0 := congrFun hAn 0
  have r1 := congrFun hAn 1
  have r2 := congrFun hAn 2
  have c0 := congrFun hATn 0
  have c1 := congrFun hATn 1
  have c2 := congrFun hATn 2
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three,
    Pi.zero_apply] at r0 r1 r2 c0 c1 c2
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
  have hkC : (n k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  ext i j
  apply mul_left_cancel₀ (mul_ne_zero hkC hkC)
  simp only [Matrix.zero_apply, mul_zero]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] <;> grobner

private theorem order0_matrix_identity {p : Parameters} {n : Fin 3 → ℝ}
    (hn : n ≠ 0) (hJn : p.J.mulVec n = 0) (hJTn : p.J.transpose.mulVec n = 0) :
    let A := couplings p
    let s : Fin 3 → ℂ := fun i => (corrSite p.J i : ℂ)
    (4 : ℂ) • (A * A * A.transpose - A.transpose * A * A) =
      (2 : ℂ) • Matrix.of (torque s A) := by
  intro A s
  have hAn : A.mulVec (fun i => (n i : ℂ)) = 0 := by
    funext i
    change (∑ j, (p.J i j : ℂ) * (n j : ℂ)) = 0
    exact_mod_cast congrFun hJn i
  have hATn : A.transpose.mulVec (fun i => (n i : ℂ)) = 0 := by
    funext i
    change (∑ j, (p.J j i : ℂ) * (n j : ℂ)) = 0
    exact_mod_cast congrFun hJTn i
  have r0 := congrFun hAn 0
  have r1 := congrFun hAn 1
  have r2 := congrFun hAn 2
  have c0 := congrFun hATn 0
  have c1 := congrFun hATn 1
  have c2 := congrFun hATn 2
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three,
    Pi.zero_apply, A, couplings, Matrix.map_apply] at r0 r1 r2 c0 c1 c2
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
  have hkC : (n k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  ext i j
  apply mul_left_cancel₀ (mul_ne_zero hkC hkC)
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [A, s, couplings, corrSite, antiAxis, torque, cross, Matrix.mul_apply,
      Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] <;> grobner

private theorem order1_triple_identity {p : Parameters} {n : Fin 3 → ℝ} {t α : ℝ}
    (hJn : p.J.mulVec n = 0) (hJTn : p.J.transpose.mulVec n = 0)
    (hb : p.b = t • n) (hw : antiAxis p.J = α • n) (a e d : Fin 3) :
    let A := couplings p
    let β := fieldVector p
    let T := Matrix.of (torque β A)
    let M := (corrMat t α n).map Complex.ofReal
    (-2 : ℂ) * (triple T A a e d + triple A T a e d) +
      (triple A M a e d - triple M A a e d) = 0 := by
  intro A β T M
  have hAn : A.mulVec (fun i => (n i : ℂ)) = 0 := by
    funext i
    change (∑ j, (p.J i j : ℂ) * (n j : ℂ)) = 0
    exact_mod_cast congrFun hJn i
  have hATn : A.transpose.mulVec (fun i => (n i : ℂ)) = 0 := by
    funext i
    change (∑ j, (p.J j i : ℂ) * (n j : ℂ)) = 0
    exact_mod_cast congrFun hJTn i
  have r0 := congrFun hAn 0
  have r1 := congrFun hAn 1
  have r2 := congrFun hAn 2
  have c0 := congrFun hATn 0
  have c1 := congrFun hATn 1
  have c2 := congrFun hATn 2
  have w0 : (p.J 1 2 : ℂ) - (p.J 2 1 : ℂ) = (α : ℂ) * (n 0 : ℂ) := by
    exact_mod_cast congrFun hw 0
  have w1 : (p.J 2 0 : ℂ) - (p.J 0 2 : ℂ) = (α : ℂ) * (n 1 : ℂ) := by
    exact_mod_cast congrFun hw 1
  have w2 : (p.J 0 1 : ℂ) - (p.J 1 0 : ℂ) = (α : ℂ) * (n 2 : ℂ) := by
    exact_mod_cast congrFun hw 2
  have b0 : (p.b 0 : ℂ) = (t : ℂ) * (n 0 : ℂ) := by exact_mod_cast congrFun hb 0
  have b1 : (p.b 1 : ℂ) = (t : ℂ) * (n 1 : ℂ) := by exact_mod_cast congrFun hb 1
  have b2 : (p.b 2 : ℂ) = (t : ℂ) * (n 2 : ℂ) := by exact_mod_cast congrFun hb 2
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three,
    Pi.zero_apply, A, couplings, Matrix.map_apply] at r0 r1 r2 c0 c1 c2
  fin_cases a <;> fin_cases e <;> fin_cases d <;>
    simp [A, β, T, M, couplings, fieldVector, corrMat, triple, cross, torque,
      Matrix.vecMulVec_apply, b0, b1, b2] <;>
    grobner

private theorem order1_onsite_commutator {p : Parameters} {n : Fin 3 → ℝ} {t α : ℝ}
    (hJn : p.J.mulVec n = 0) (hJTn : p.J.transpose.mulVec n = 0)
    (hw : antiAxis p.J = α • n) :
    let A := couplings p
    let M := (corrMat t α n).map Complex.ofReal
    let n2 : ℂ := (n 0 : ℂ) * (n 0 : ℂ) + (n 1 : ℂ) * (n 1 : ℂ) + (n 2 : ℂ) * (n 2 : ℂ)
    let ω : Fin 3 → ℂ := fun i => (antiAxis p.J i : ℂ)
    ⁅exchange A, exchange M⁆ =
      (4 * Complex.I * (t : ℂ) * (α : ℂ) * n2) • (secondSite (zeeman ω) - firstSite (zeeman ω)) := by
  intro A M n2 ω
  have hAn : A.mulVec (fun i => (n i : ℂ)) = 0 := by
    funext i
    change (∑ j, (p.J i j : ℂ) * (n j : ℂ)) = 0
    exact_mod_cast congrFun hJn i
  have hATn : A.transpose.mulVec (fun i => (n i : ℂ)) = 0 := by
    funext i
    change (∑ j, (p.J j i : ℂ) * (n j : ℂ)) = 0
    exact_mod_cast congrFun hJTn i
  have r0 := congrFun hAn 0
  have r1 := congrFun hAn 1
  have r2 := congrFun hAn 2
  have c0 := congrFun hATn 0
  have c1 := congrFun hATn 1
  have c2 := congrFun hATn 2
  have w0 : (p.J 1 2 : ℂ) - (p.J 2 1 : ℂ) = (α : ℂ) * (n 0 : ℂ) := by
    exact_mod_cast congrFun hw 0
  have w1 : (p.J 2 0 : ℂ) - (p.J 0 2 : ℂ) = (α : ℂ) * (n 1 : ℂ) := by
    exact_mod_cast congrFun hw 1
  have w2 : (p.J 0 1 : ℂ) - (p.J 1 0 : ℂ) = (α : ℂ) * (n 2 : ℂ) := by
    exact_mod_cast congrFun hw 2
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three,
    Pi.zero_apply, A, couplings, Matrix.map_apply] at r0 r1 r2 c0 c1 c2
  rw [exchange_eq_pairs, exchange_eq_pairs, firstSite_zeeman, secondSite_zeeman]
  simp only [A, M, n2, ω, couplings, corrMat, antiAxis, Fin.sum_univ_three, axis_zero, axis_one,
    axis_two, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, Fin.reduceEq, ↓reduceIte,
    Ring.lie_def, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, pair_mul,
    Pauli.phase, Pauli.combine, smul_sub, smul_add, smul_smul]
  match_scalars <;> grobner

private theorem order2_torque_zero {p : Parameters} {n : Fin 3 → ℝ} {t α : ℝ}
    (hb : p.b = t • n) (d g : Fin 3) :
    torque (fieldVector p) ((corrMat t α n).map Complex.ofReal) d g = 0 := by
  have b0 : (p.b 0 : ℂ) = (t : ℂ) * (n 0 : ℂ) := by exact_mod_cast congrFun hb 0
  have b1 : (p.b 1 : ℂ) = (t : ℂ) * (n 1 : ℂ) := by exact_mod_cast congrFun hb 1
  have b2 : (p.b 2 : ℂ) = (t : ℂ) * (n 2 : ℂ) := by exact_mod_cast congrFun hb 2
  fin_cases d <;> fin_cases g <;>
    simp [torque, fieldVector, corrMat, cross, Matrix.vecMulVec_apply, b0, b1, b2] <;> ring

private theorem order2_zeeman_commute {p : Parameters} {n : Fin 3 → ℝ} {t α : ℝ}
    (hb : p.b = t • n) (hw : antiAxis p.J = α • n) :
    Commute (zeeman (fieldVector p)) (zeeman (fun i => (corrSite p.J i : ℂ))) := by
  let ν : Fin 3 → ℂ := fun i => (n i : ℂ)
  have h1 : zeeman (fieldVector p) = (t : ℂ) • zeeman ν := by
    simp only [zeeman, fieldVector, ν, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (p.b i : ℂ) = (t : ℂ) * (n i : ℂ) := by exact_mod_cast congrFun hb i
    rw [hi]
  have h2 : zeeman (fun i => (corrSite p.J i : ℂ)) = ((-2 * p.J.trace * α : ℝ) : ℂ) • zeeman ν := by
    simp only [zeeman, corrSite, ν, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (antiAxis p.J i : ℂ) = (α : ℂ) * (n i : ℂ) := by exact_mod_cast congrFun hw i
    simp [hi]
    ring_nf
  rw [h1, h2]
  exact ((Commute.refl (zeeman ν)).smul_left _).smul_right _

/-! ### Ring-level commutator assembly -/

private theorem lie_translationSum_exchange_split {N : ℕ} (h₄ : 4 ≤ N)
    (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅Chain.translationSum .periodic (show 2 ≤ N by omega) (exchange A),
      Chain.translationSum .periodic (show 2 ≤ N by omega) (exchange B)⁆ =
      Chain.translationSum .periodic (show 2 ≤ N by omega) ⁅exchange A, exchange B⁆ +
      Chain.translationSum .periodic (show 3 ≤ N by omega)
        (⁅leftBond (exchange A), rightBond (exchange B)⁆ +
          ⁅rightBond (exchange A), leftBond (exchange B)⁆) := by
  classical
  have h₂ : 2 ≤ N := by omega
  have h₃ : 3 ≤ N := by omega
  let σ := next N
  let u : Fin N → Op (Fin 2) (Fin N) := fun j => Op.embed (shift j h₂) (exchange A)
  let v : Fin N → Op (Fin 2) (Fin N) := fun j => Op.embed (shift j h₂) (exchange B)
  have distinct (j : Fin N) {a : ℕ} (ha : a < N) (pos : a ≠ 0) : offset j a ≠ j := by
    intro e
    have e' : offset j a = offset j 0 := by rw [e, Chain.offset_zero]
    exact pos ((offset_injective j ha (by omega)).mp e')
  have h1 (j : Fin N) : σ j ≠ j := distinct j (by omega) one_ne_zero
  have h2 (j : Fin N) : σ (σ j) ≠ j := by
    simp only [σ, next_apply, offset_add]
    exact distinct j (by omega) (by decide)
  have each (j : Fin N) :
      ⁅∑ l : Fin N, u l, v j⁆ =
        ⁅u (σ.symm j), v j⁆ + ⁅u j, v j⁆ + ⁅u (σ j), v j⁆ := by
    rw [sum_lie]
    have hne1 : σ.symm j ≠ j := by
      intro h
      exact h1 (σ.symm j) (by rw [σ.apply_symm_apply, h])
    have hne2 : σ.symm j ≠ σ j := by
      intro h
      apply h2 (σ.symm j)
      rw [σ.apply_symm_apply]
      exact h.symm
    have hne3 : j ≠ σ j := (h1 j).symm
    let S : Finset (Fin N) := {σ.symm j, j, σ j}
    have hsub : ∑ l : Fin N, ⁅u l, v j⁆ = ∑ l ∈ S, ⁅u l, v j⁆ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun l _ hl => ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      refine (commute_embed_of_disjoint _ _ (fun a c => ?_) (exchange A) (exchange B)).lie_eq
      fin_cases a <;> fin_cases c
      · simpa using hl.2.1
      · simpa [σ, next_apply] using hl.2.2
      · intro h
        apply hl.1
        have h' : σ l = j := by simpa [σ, next_apply] using h
        rw [← h', σ.symm_apply_apply]
      · simpa using fun e => hl.2.1 ((offset_start_injective 1 l j).mp e)
    rw [hsub]
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne1, hne2, hne3,
      or_self, not_false_eq_true, Finset.sum_singleton, add_assoc]
  change ⁅∑ l : Fin N, u l, ∑ j : Fin N, v j⁆ =
    (∑ j : Fin N, Op.embed (shift j h₂) ⁅exchange A, exchange B⁆) +
    ∑ j : Fin N, Op.embed (shift j h₃)
      (⁅leftBond (exchange A), rightBond (exchange B)⁆ +
        ⁅rightBond (exchange A), leftBond (exchange B)⁆)
  rw [lie_sum]
  simp_rw [each, Finset.sum_add_distrib]
  have hshift : (∑ j : Fin N, ⁅u (σ.symm j), v j⁆) = ∑ j : Fin N, ⁅u j, v (σ j)⁆ := by
    rw [← Equiv.sum_comp σ (fun j => ⁅u (σ.symm j), v j⁆)]
    simp
  have hadj :
      (∑ j : Fin N, ⁅u (σ.symm j), v j⁆) + ∑ j : Fin N, ⁅u (σ j), v j⁆ =
        ∑ j : Fin N, Op.embed (shift j h₃)
          (⁅leftBond (exchange A), rightBond (exchange B)⁆ +
            ⁅rightBond (exchange A), leftBond (exchange B)⁆) := by
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Op.embed_add, embed_lie, embed_leftBond h₂ h₃, embed_rightBond h₂ h₃,
      u, v, σ, next_apply]
  have hsame : ∑ j : Fin N, ⁅u j, v j⁆ =
      ∑ j : Fin N, Op.embed (shift j h₂) ⁅exchange A, exchange B⁆ := by
    simp [u, v, embed_lie]
  rw [← hsame, ← hadj]
  abel

private theorem translationSum_secondSite_sub_firstSite {N : ℕ} (h₂ : 2 ≤ N)
    (f : Op (Fin 2) (Fin 1)) :
    Chain.translationSum .periodic h₂ (secondSite f - firstSite f) = 0 := by
  have h₁ : 1 ≤ N := by omega
  simp only [Chain.translationSum, Boundary.starts, Op.embed_sub, embed_secondSite h₁ h₂,
    embed_firstSite h₁ h₂, Finset.sum_sub_distrib, ← next_apply]
  rw [Equiv.sum_comp (next N) (fun j => Op.embed (shift j h₁) f), sub_self]

private theorem commute_chiralPlanar {p : Parameters} {n : Fin 3 → ℝ} {t α : ℝ}
    (hn : n ≠ 0) (hJn : p.J.mulVec n = 0) (hJTn : p.J.transpose.mulVec n = 0)
    (hb : p.b = t • n) (hw : antiAxis p.J = α • n) {N : ℕ} (h₄ : 4 ≤ N) :
    Commute (hamiltonian .periodic p N)
      (charge (show 3 ≤ N by omega) (bondDensity p) (corrOp p t α n)) := by
  have h₃ : 3 ≤ N := by omega
  have h₂ : 2 ≤ N := by omega
  have h₁ : 1 ≤ N := by omega
  let A := couplings p
  let β := fieldVector p
  let M := (corrMat t α n).map Complex.ofReal
  let s : Fin 3 → ℂ := fun i => (corrSite p.J i : ℂ)
  let H_ex := Chain.translationSum .periodic h₂ (exchange A)
  let H_f := Chain.translationSum .periodic h₁ (zeeman β)
  let Q_3 := Complex.I • Chain.translationSum .periodic h₃ ⁅leftBond (exchange A), rightBond (exchange A)⁆
  let Q_M := Chain.translationSum .periodic h₂ (exchange M)
  let Q_s := Chain.translationSum .periodic h₁ (zeeman s)
  have hH : hamiltonian .periodic p N = H_ex + H_f := hamiltonian_eq p h₂
  have hQ : charge h₃ (bondDensity p) (corrOp p t α n) = Q_3 + Q_M + Q_s := by
    simp only [charge, bondDensity_eq, corrOp, Q_3, Q_M, Q_s, Chain.translationSum,
      Boundary.starts, Op.embed_add, Finset.sum_add_distrib, embed_firstSite h₁ h₂, add_assoc]
    rfl
  rw [commute_iff_lie_eq, hH, hQ]
  -- Order 0: [H_ex, Q_3] + [H_ex, Q_s] = 0
  have hord0 : ⁅H_ex, Q_3⁆ + ⁅H_ex, Q_s⁆ = 0 := by
    have hAn : A.mulVec (fun i => (n i : ℂ)) = 0 := by
      funext i
      change (∑ j, (p.J i j : ℂ) * (n j : ℂ)) = 0
      exact_mod_cast congrFun hJn i
    have hATn : A.transpose.mulVec (fun i => (n i : ℂ)) = 0 := by
      funext i
      change (∑ j, (p.J j i : ℂ) * (n j : ℂ)) = 0
      exact_mod_cast congrFun hJTn i
    have hsep : separated ((8 : ℂ) • (A * (A.transpose * A.transpose - A.trace • A.transpose) -
        (A.transpose * A.transpose - A.trace • A.transpose) * A)) = 0 := by
      rw [separated_zero_of_planar hn hAn hATn, smul_zero]
      simp [separated]
    have h1 : ⁅H_ex, Q_3⁆ =
        Complex.I • Chain.translationSum .periodic h₂
          (exchange ((4 : ℂ) • (A * A * A.transpose - A.transpose * A * A))) := by
      dsimp only [H_ex, Q_3]
      rw [lie_smul, lie_translationSum_lie_bonds h₄, double_commutator, hsep, add_zero]
      congr 1
      let MR := (4 : ℂ) • ((A.transpose * A).trace • A - A.transpose * A * A)
      let ML := (4 : ℂ) • ((A.transpose * A).trace • A - A * A * A.transpose)
      have hdiff : exchange MR - exchange ML =
          exchange ((4 : ℂ) • (A * A * A.transpose - A.transpose * A * A)) := by
        simp only [exchange, ← Finset.sum_sub_distrib, ← sub_smul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1
        simp only [MR, ML, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        ring
      simp only [Chain.translationSum, Boundary.starts, Op.embed_sub, embed_rightBond h₂ h₃,
        embed_leftBond h₂ h₃, Finset.sum_sub_distrib, ← next_apply]
      rw [Equiv.sum_comp (next N) (fun j => Op.embed (shift j h₂) (exchange MR)),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Op.embed_sub, hdiff]
    have h2 : ⁅H_ex, Q_s⁆ =
        -(2 * Complex.I) • Chain.translationSum .periodic h₂ (exchange (Matrix.of (torque s A))) := by
      rw [← lie_skew H_ex Q_s]
      have hQs : ⁅Q_s, H_ex⁆ =
          (2 * Complex.I) • Chain.translationSum .periodic h₂ (exchange (Matrix.of (torque s A))) := by
        change ⁅Q_s, ∑ j : Fin N, Op.embed (shift j h₂) (exchange A)⁆ = _
        rw [lie_sum, ← translationSum_smul]
        change ∑ j : Fin N, ⁅Q_s, Op.embed (shift j h₂) (exchange A)⁆ =
          ∑ j : Fin N, Op.embed (shift j h₂) ((2 * Complex.I) • exchange (Matrix.of (torque s A)))
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [field_lie_bond h₂ j (zeeman s) (exchange A), zeeman_commutator, exchange_eq_pairs]
        rfl
      rw [hQs, neg_smul]
    rw [h1, h2, order0_matrix_identity hn hJn hJTn]
    have hex : exchange ((2 : ℂ) • Matrix.of (torque s A)) =
        (2 : ℂ) • exchange (Matrix.of (torque s A)) := by
      simp [exchange, Finset.smul_sum, smul_smul]
    rw [hex, translationSum_smul, smul_smul]
    module
  -- Order 1: [H_f, Q_3] + [H_ex, Q_M] = 0
  have hord1 : ⁅H_f, Q_3⁆ + ⁅H_ex, Q_M⁆ = 0 := by
    let T := Matrix.of (torque β A)
    have hHfQ3 : ⁅H_f, Q_3⁆ =
        (-2 : ℂ) • Chain.translationSum .periodic h₃
          (⁅leftBond (exchange T), rightBond (exchange A)⁆ +
            ⁅leftBond (exchange A), rightBond (exchange T)⁆) := by
      dsimp only [Q_3]
      rw [lie_smul, translationSum_lie_bonds h₂ h₃, lie_sum]
      have hterm (j : Fin N) :
          ⁅H_f, ⁅Op.embed (shift j h₂) (exchange A), Op.embed (shift (next N j) h₂) (exchange A)⁆⁆ =
            (2 * Complex.I) • Op.embed (shift j h₃)
              (⁅leftBond (exchange T), rightBond (exchange A)⁆ +
                ⁅leftBond (exchange A), rightBond (exchange T)⁆) := by
        have hzc : ⁅firstSite (zeeman β) + secondSite (zeeman β), exchange A⁆ =
            (2 * Complex.I) • exchange T := by
          rw [zeeman_commutator, exchange_eq_pairs]
          rfl
        rw [leibniz_lie, field_lie_bond h₂ j (zeeman β) (exchange A),
          field_lie_bond h₂ (next N j) (zeeman β) (exchange A), hzc]
        simp only [Op.embed_smul, smul_lie, lie_smul, ← smul_add, Op.embed_add, embed_lie,
          embed_leftBond h₂ h₃, embed_rightBond h₂ h₃, next_apply]
      simp_rw [hterm, ← Finset.smul_sum, smul_smul]
      have hI : Complex.I * (2 * Complex.I) = (-2 : ℂ) := by
        linear_combination 2 * Complex.I_sq
      rw [hI]
      rfl
    rw [hHfQ3, lie_translationSum_exchange_split h₄ A M]
    have honsite : Chain.translationSum .periodic h₂ ⁅exchange A, exchange M⁆ = 0 := by
      rw [order1_onsite_commutator hJn hJTn hw, translationSum_smul,
        translationSum_secondSite_sub_firstSite h₂, smul_zero]
    rw [honsite, zero_add]
    have h3zero :
        (-2 : ℂ) • (⁅leftBond (exchange T), rightBond (exchange A)⁆ +
          ⁅leftBond (exchange A), rightBond (exchange T)⁆) +
        (⁅leftBond (exchange A), rightBond (exchange M)⁆ +
          ⁅rightBond (exchange A), leftBond (exchange M)⁆) = 0 := by
      have hskew : ⁅rightBond (exchange A), leftBond (exchange M)⁆ =
          -⁅leftBond (exchange M), rightBond (exchange A)⁆ :=
        (lie_skew (rightBond (exchange A)) (leftBond (exchange M))).symm
      rw [hskew, bond_commutator, bond_commutator, bond_commutator, bond_commutator]
      rw [← smul_add, smul_comm (-2 : ℂ) (2 * Complex.I), ← sub_eq_add_neg, ← smul_sub, ← smul_add]
      have hinner :
          (-2 : ℂ) • ((∑ a, ∑ e, ∑ d, triple T A a e d • Results.XXZ.NoHigherLocalCharges.ZeroField.word (axis a) (axis e) (axis d)) +
            ∑ a, ∑ e, ∑ d, triple A T a e d • Results.XXZ.NoHigherLocalCharges.ZeroField.word (axis a) (axis e) (axis d)) +
          ((∑ a, ∑ e, ∑ d, triple A M a e d • Results.XXZ.NoHigherLocalCharges.ZeroField.word (axis a) (axis e) (axis d)) -
            ∑ a, ∑ e, ∑ d, triple M A a e d • Results.XXZ.NoHigherLocalCharges.ZeroField.word (axis a) (axis e) (axis d)) = 0 := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum, smul_smul,
          ← add_smul, ← sub_smul]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun e _ =>
          Finset.sum_eq_zero fun d _ => ?_
        have hid := order1_triple_identity hJn hJTn hb hw a e d
        have hcoef : (-2 : ℂ) * (triple T A a e d + triple A T a e d) +
            (triple A M a e d - triple M A a e d) = 0 := hid
        rw [hcoef, zero_smul]
      rw [hinner, smul_zero]
    rw [← translationSum_smul]
    change (∑ j : Fin N, Op.embed (shift j h₃) _) + (∑ j : Fin N, Op.embed (shift j h₃) _) = 0
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Op.embed_add, h3zero, Op.embed_zero]
  -- Order 2a: [H_f, Q_M] = 0
  have hord2a : ⁅H_f, Q_M⁆ = 0 := by
    change ⁅H_f, ∑ j : Fin N, Op.embed (shift j h₂) (exchange M)⁆ = 0
    rw [lie_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [field_lie_bond h₂ j (zeeman β) (exchange M), zeeman_commutator]
    simp [β, M, order2_torque_zero hb]
  -- Order 2b: [H_f, Q_s] = 0
  have hord2b : ⁅H_f, Q_s⁆ = 0 := by
    change ⁅∑ l : Fin N, Op.embed (shift l h₁) (zeeman β),
      ∑ j : Fin N, Op.embed (shift j h₁) (zeeman s)⁆ = 0
    rw [lie_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [sum_lie]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hlj : l = j
    · subst hlj
      rw [← embed_lie, (order2_zeeman_commute hb hw).lie_eq, Op.embed_zero]
    · refine (commute_embed_of_disjoint _ _ (fun a c => ?_) (zeeman β) (zeeman s)).lie_eq
      fin_cases a; fin_cases c
      simpa using hlj
  calc
    ⁅H_ex + H_f, Q_3 + Q_M + Q_s⁆
      = (⁅H_ex, Q_3⁆ + ⁅H_ex, Q_s⁆) + (⁅H_f, Q_3⁆ + ⁅H_ex, Q_M⁆) + ⁅H_f, Q_M⁆ + ⁅H_f, Q_s⁆ := by
        simp only [add_lie, lie_add]
        abel
    _ = 0 := by rw [hord0, hord1, hord2a, hord2b]; simp

/-! ### Exact range three: every nonsymmetric planar matrix has a nonzero triple coefficient -/

private theorem exists_triple_ne_zero_chiralPlanar {p : Parameters} (hns : nonsymmetricExchange p)
    {n : Fin 3 → ℝ} (hn : n ≠ 0) (hJn : p.J.mulVec n = 0) (hJTn : p.J.transpose.mulVec n = 0) :
    ∃ a e d, triple (couplings p) (couplings p) a e d ≠ 0 := by
  by_contra! hzero
  let A := couplings p
  have hAn : A.mulVec (fun i => (n i : ℂ)) = 0 := by
    funext i
    change (∑ j, (p.J i j : ℂ) * (n j : ℂ)) = 0
    exact_mod_cast congrFun hJn i
  have hATn : A.transpose.mulVec (fun i => (n i : ℂ)) = 0 := by
    funext i
    change (∑ j, (p.J j i : ℂ) * (n j : ℂ)) = 0
    exact_mod_cast congrFun hJTn i
  have r0 := congrFun hAn 0
  have r1 := congrFun hAn 1
  have r2 := congrFun hAn 2
  have c0 := congrFun hATn 0
  have c1 := congrFun hATn 1
  have c2 := congrFun hATn 2
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three,
    Pi.zero_apply, A, couplings, Matrix.map_apply] at r0 r1 r2 c0 c1 c2
  -- First show tr(J) = 0 from ∑_a triple A A a e a = -tr(A) * w_e
  have hS1 (e : Fin 3) : -A.trace * (antiAxis p.J e : ℂ) = 0 := by
    have h0 := hzero 0 e 0
    have h1 := hzero 1 e 1
    have h2 := hzero 2 e 2
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
    have hkC : (n k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    apply mul_left_cancel₀ hkC
    rw [mul_zero]
    fin_cases k <;> fin_cases e <;>
      simp [A, couplings, antiAxis, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
        triple, cross] at h0 h1 h2 ⊢ <;> grobner
  have htr : p.J.trace = 0 := by
    obtain ⟨e, he⟩ := Function.ne_iff.mp (antiAxis_ne_zero hns)
    have hse := hS1 e
    have htrC : A.trace = 0 := by
      have hne : (antiAxis p.J e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
      have hneg : -A.trace = 0 := (mul_eq_zero.mp hse).resolve_right hne
      exact neg_eq_zero.mp hneg
    have htrCast : (p.J.trace : ℂ) = 0 := by
      simpa [A, couplings, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using htrC
    exact Complex.ofReal_eq_zero.mp htrCast
  -- Next show ∑_{i,j} J_{ij}^2 = tr(J)^2 = 0 from the universal contraction ∑ ε_{ade} T_{aed}
  have hS2 : (p.J.trace : ℂ) ^ 2 - ∑ i : Fin 3, ∑ j : Fin 3, (p.J i j : ℂ) ^ 2 = 0 := by
    have h012 := hzero 0 2 1
    have h102 := hzero 1 2 0
    have h120 := hzero 1 0 2
    have h210 := hzero 2 0 1
    have h201 := hzero 2 1 0
    have h021 := hzero 0 1 2
    simp only [triple, cross, couplings, Matrix.map_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      at h012 h102 h120 h210 h201 h021
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    push_cast
    linear_combination h012 - h102 + h120 - h210 + h201 - h021
  rw [htr, Complex.ofReal_zero, zero_pow two_ne_zero, zero_sub, neg_eq_zero] at hS2
  have hreal : ∑ i : Fin 3, ∑ j : Fin 3, p.J i j ^ 2 = 0 := by
    exact_mod_cast hS2
  have hJ0 : p.J = 0 := by
    ext i j
    have h1 : ∀ a ∈ (Finset.univ : Finset (Fin 3)), (∑ b : Fin 3, p.J a b ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg (p.J a b)).mp hreal
    have h2 : ∀ b ∈ (Finset.univ : Finset (Fin 3)), p.J i b ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (p.J i b)).mp
        (h1 i (Finset.mem_univ i))
    exact sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j))
  apply hns
  simp [symmetricExchange, hJ0]

/-! ### Main theorem for `chiralPlanarNormalField` -/

private noncomputable def chiralPlanarWitness : Parameters :=
  ⟨!![0, 1, 0; -1, 0, 0; 0, 0, 0], 0⟩

private theorem chiralPlanarWitness_mem : chiralPlanarNormalField chiralPlanarWitness := by
  refine ⟨?_, ![0, 0, 1], ?_, ?_, ?_, 0, by simp [chiralPlanarWitness]⟩
  · intro sym
    have e := sym.apply 0 1
    norm_num [chiralPlanarWitness] at e
  · intro h
    have e := congrFun h 2
    norm_num at e
  · funext i
    fin_cases i <;>
      norm_num [chiralPlanarWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · funext i
    fin_cases i <;>
      norm_num [chiralPlanarWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem satisfies_chiralPlanar (p : Parameters) (hp : chiralPlanarNormalField p) :
    Lean4QIntegrability.GeneralizedReshetikhinCondition.Satisfies (periodic.family p) := by
  obtain ⟨hns, n, hn, hJn, hJTn, t, hb⟩ := hp
  obtain ⟨α, hw⟩ := exists_antiAxis_multiple hn hJn hJTn
  obtain ⟨a, e, d, htr⟩ := exists_triple_ne_zero_chiralPlanar hns hn hJn hJTn
  intro h hdens
  let h' : Op (Fin 2) (Fin 2) := h
  have hu : strictPart h' = bondDensity p := strictPart_eq_bondDensity p hdens
  refine ⟨corrOp p t α n, corrOp_isHermitian p t α n, 6, le_rfl, fun N _ hB => ?_⟩
  have h₄ : 4 ≤ N := by omega
  have h₃ : 3 ≤ N := (by decide : 3 ≤ 6).trans (le_rfl.trans hB)
  have h₂ : 2 ≤ N := by omega
  change charge h₃ (strictPart h') (corrOp p t α n) ∈ Chain.rangeLE (Fin 2) .periodic N 3 ∧
    charge h₃ (strictPart h') (corrOp p t α n) ∉ Chain.rangeLE (Fin 2) .periodic N 2 ∧
    Commute (hamiltonian .periodic p N) (charge h₃ (strictPart h') (corrOp p t α n))
  rw [hu]
  refine ⟨?_, ?_, commute_chiralPlanar hn hJn hJTn hb hw h₄⟩
  · refine Submodule.add_mem _ ?_ (Chain.rangeLE_mono (by decide : 2 ≤ 3)
      (Chain.translationSum_mem_rangeLE h₂ le_rfl _))
    exact Submodule.smul_mem _ _ (Chain.translationSum_mem_rangeLE h₃ le_rfl _)
  · intro hmem
    have hcorr : Chain.translationSum .periodic h₂ (corrOp p t α n) ∈
        Chain.rangeLE (Fin 2) .periodic N 2 :=
      Chain.translationSum_mem_rangeLE h₂ le_rfl _
    have h3mem := Submodule.sub_mem _ hmem hcorr
    dsimp only [charge] at h3mem
    rw [add_sub_cancel_right, bondDensity_eq, ← translationSum_chargeDensity] at h3mem
    exact charge_not_mem_range_two htr h₄ h3mem

public theorem periodicChiralPlanarNormalField :
    Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.periodic.chiralPlanarNormalField where
  nonempty := ⟨chiralPlanarWitness, chiralPlanarWitness_mem⟩
  applicable p hp := by
    have hne : ∃ α β, p.J α β ≠ 0 := by
      by_contra! hz
      apply hp.1
      have hJ0 : p.J = 0 := Matrix.ext hz
      simp [symmetricExchange, hJ0]
    obtain ⟨α, β, hαβ⟩ := hne
    exact applicable_of_entry_ne_zero hαβ
  satisfies p hp := satisfies_chiralPlanar p hp

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition
