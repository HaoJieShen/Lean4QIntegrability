module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability
import Lean4QIntegrability.Knowledge.Pauli.Window
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial.Torque
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYNormalField.Field
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable.StrictPart
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Coefficients
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Out-of-scope (`not_applicable`) proofs for `HokkyoNonintegrability` on the periodic
rank-one chiral subdomain and all periodic planar subdomains with a common null line:
* `chiralRankOneInPlaneField` fails `InjectiveInteraction` because every rank-one exchange
  matrix factors as an outer product `c * u vᵀ`.
* `xyNormalField`, `xyInPlaneComponent`, `chiralPlanarNormalField`, and
  `chiralRankTwoInPlaneField` fail `TwoLocalUnique`: given a nonzero common null vector `n`
  (`J n = Jᵀ n = 0`), either `[n]_×` or `‖n‖² I - n nᵀ` is linearly independent of `J` and
  satisfies adjacent-bond cancellation with `J`, supplying an independent strict two-local
  solution with `[H_N, X] ∈ rangeLE 2` at every chain length `N ≥ 6`. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.HokkyoNonintegrability (Orthogonal TwoLocalUnique)
open ReshetikhinCondition (leftBond rightBond)
open NoHigherLocalCharges.XYZZeroField
open NoHigherLocalCharges.XXZAxialField (zeeman fieldVector hamiltonian_eq firstSite secondSite)
open NoHigherLocalCharges.XYNormalField (field_lie_bond)
open NoHigherLocalCharges.ChiralFullRankAxial (crossMatrix)
open Results.XXZ.NoHigherLocalCharges.ZeroField (commute_embed_of_disjoint
  embed_leftBond embed_rightBond embed_lie next next_apply)
open Chain (shift offset)

attribute [local instance] LieRing.ofAssociativeRing

/-! ### Rank-one failure of endpoint injectivity -/

private noncomputable def rankOneAxisMatrix (u : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ α, (u α : ℂ) • (axis α).matrix

private theorem trace_rankOneAxisMatrix (u : Fin 3 → ℝ) : (rankOneAxisMatrix u).trace = 0 := by
  have htr (α : Fin 3) : (axis α).matrix.trace = 0 := by
    fin_cases α <;> simp [axis, Pauli.matrix, Matrix.trace, Fin.sum_univ_two]
  simp [rankOneAxisMatrix, Matrix.trace_sum, Matrix.trace_smul, htr]

private theorem rankOneAxisMatrix_ne_zero {u : Fin 3 → ℝ} {α : Fin 3} (hα : u α ≠ 0) :
    rankOneAxisMatrix u ≠ 0 := by
  intro hzero
  have hmul : ((axis α).matrix * rankOneAxisMatrix u).trace = 2 * (u α : ℂ) := by
    fin_cases α <;>
      simp [rankOneAxisMatrix, axis, Pauli.matrix, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_three]
    · ring
    · linear_combination (-2 * (u 1 : ℂ)) * Complex.I_sq
    · ring
  rw [hzero, mul_zero, Matrix.trace_zero] at hmul
  exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hα) hmul.symm

/-- Every rank-one exchange matrix (symmetric or nonsymmetric) lacks endpoint injectivity,
so `HokkyoNonintegrability` never applies regardless of the uniform magnetic field. -/
public theorem rankOne_not_hokkyo {p : Parameters} (hrank : p.J.rank = 1) :
    ¬ HokkyoNonintegrability.criterion.applicable (periodic.family p) := by
  have minors := rank_le_one_iff_minors.mp hrank.le
  obtain ⟨i, j, entry⟩ := rank_pos_iff_entry.mp (by omega : 0 < p.J.rank)
  let c : ℝ := 1 / p.J i j
  let u : Fin 3 → ℝ := fun k => p.J k j
  let v : Fin 3 → ℝ := fun l => p.J i l
  have hJ (k l : Fin 3) : p.J k l = c * u k * v l := by
    have e := minors i k j l
    dsimp [c, u, v]
    field_simp
    linear_combination e
  have hbond : bondDensity p = (c : ℂ) • Op.tensor ![rankOneAxisMatrix u, rankOneAxisMatrix v] := by
    ext s t
    simp only [bondDensity, PauliString.toOp, rankOneAxisMatrix, hJ, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.add_apply, Op.tensor_apply, Fin.prod_univ_two, Fin.sum_univ_three,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul]
    ring
  rintro ⟨_, _, _, h, w, hdens, hw, hinj, _⟩
  have hweq : w = (c : ℂ) • Op.tensor ![rankOneAxisMatrix u, rankOneAxisMatrix v] :=
    (eq_bondDensity_of_isStrictPart p hdens hw).trans hbond
  have hcomm0 : Commute (Op.tensor ![rankOneAxisMatrix u, rankOneAxisMatrix v])
      (Op.site (rankOneAxisMatrix u) 0) := by
    rw [Commute, SemiconjBy, Op.site, Op.tensor_mul, Op.tensor_mul]
    congr 1
    funext k
    fin_cases k <;> simp
  have hcomm : Commute w (Op.site (rankOneAxisMatrix u) 0) := hweq ▸ hcomm0.smul_left (c : ℂ)
  exact rankOneAxisMatrix_ne_zero (u := u) (α := i) entry
    ((hinj (rankOneAxisMatrix u) (trace_rankOneAxisMatrix u)).1 hcomm)

/-! ### Common-null-line planar failure of two-local uniqueness -/

private noncomputable def planarV (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (crossMatrix n).map Complex.ofReal

private noncomputable def planarW (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let ν : Fin 3 → ℂ := fun i => (n i : ℂ)
  (∑ k : Fin 3, ν k * ν k) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - Matrix.vecMulVec ν ν

private theorem triple_planarV {A : Matrix (Fin 3) (Fin 3) ℂ} {n : Fin 3 → ℝ}
    (hAn : A.mulVec (fun i => (n i : ℂ)) = 0)
    (hATn : A.transpose.mulVec (fun i => (n i : ℂ)) = 0) (a e d : Fin 3) :
    triple A (planarV n) a e d = triple (planarV n) A a e d := by
  have r0 := congrFun hAn 0
  have r1 := congrFun hAn 1
  have r2 := congrFun hAn 2
  have c0 := congrFun hATn 0
  have c1 := congrFun hATn 1
  have c2 := congrFun hATn 2
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three,
    Pi.zero_apply] at r0 r1 r2 c0 c1 c2
  fin_cases a <;> fin_cases e <;> fin_cases d <;>
    simp [triple, cross, planarV, crossMatrix] <;> grobner

private theorem triple_planarVW (n : Fin 3 → ℝ) (a e d : Fin 3) :
    triple (planarV n) (planarW n) a e d = triple (planarW n) (planarV n) a e d := by
  fin_cases a <;> fin_cases e <;> fin_cases d <;>
    simp [triple, cross, planarV, planarW, crossMatrix, Matrix.vecMulVec_apply,
      Fin.sum_univ_three] <;> ring

private theorem triple_smul_left (c : ℂ) (A B : Matrix (Fin 3) (Fin 3) ℂ) (a e d : Fin 3) :
    triple (c • A) B a e d = c * triple A B a e d := by
  fin_cases a <;> fin_cases e <;> fin_cases d <;> simp [triple, cross] <;> ring

private theorem triple_smul_right (c : ℂ) (A B : Matrix (Fin 3) (Fin 3) ℂ) (a e d : Fin 3) :
    triple A (c • B) a e d = c * triple A B a e d := by
  fin_cases a <;> fin_cases e <;> fin_cases d <;> simp [triple, cross] <;> ring

private theorem exists_independent_planar (A : Matrix (Fin 3) (Fin 3) ℂ) {n : Fin 3 → ℝ}
    (hn : n ≠ 0) (hAn : A.mulVec (fun i => (n i : ℂ)) = 0)
    (hATn : A.transpose.mulVec (fun i => (n i : ℂ)) = 0) :
    ∃ B : Matrix (Fin 3) (Fin 3) ℂ,
      (∀ a e d, triple A B a e d = triple B A a e d) ∧ ¬ ∃ c : ℂ, B = c • A := by
  by_cases hdep : ∃ c : ℂ, planarV n = c • A
  · obtain ⟨c, hc⟩ := hdep
    have hVne : planarV n ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
      fin_cases k
      · have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 2 1) h0
        exact hk (by simpa [planarV, crossMatrix] using e)
      · have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 2) h0
        exact hk (by simpa [planarV, crossMatrix] using e)
      · have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 1 0) h0
        exact hk (by simpa [planarV, crossMatrix] using e)
    have hc0 : c ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at hc
      exact hVne hc
    have hA : A = c⁻¹ • planarV n := by
      rw [hc, inv_smul_smul₀ hc0]
    refine ⟨planarW n, fun a e d => ?_, ?_⟩
    · rw [hA, triple_smul_left, triple_smul_right, triple_planarVW]
    · rintro ⟨d, hd⟩
      have htrW : (planarW n).trace = 2 * ((n 0 * n 0 + n 1 * n 1 + n 2 * n 2 : ℝ) : ℂ) := by
        simp [planarW, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
          Fin.sum_univ_three]
        ring
      have htrV : (planarV n).trace = 0 := by
        simp [planarV, crossMatrix, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
      have htrA : (d • A).trace = 0 := by
        rw [hA, Matrix.trace_smul, Matrix.trace_smul, htrV, smul_zero, smul_zero]
      have htrEq := congrArg Matrix.trace hd
      rw [htrW, htrA] at htrEq
      have hpos : (0 : ℝ) < n 0 * n 0 + n 1 * n 1 + n 2 * n 2 := by
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hn
        simp only [Pi.zero_apply] at hk
        have h0 := mul_self_nonneg (n 0)
        have h1 := mul_self_nonneg (n 1)
        have h2 := mul_self_nonneg (n 2)
        fin_cases k
        · have : 0 < n 0 * n 0 := mul_self_pos.mpr (by simpa using hk)
          linarith
        · have : 0 < n 1 * n 1 := mul_self_pos.mpr (by simpa using hk)
          linarith
        · have : 0 < n 2 * n 2 := mul_self_pos.mpr (by simpa using hk)
          linarith
      exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne') htrEq
  · exact ⟨planarV n, triple_planarV hAn hATn, hdep⟩

private theorem adjacent_cancel_of_triple_eq {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (htr : ∀ a e d, triple A B a e d = triple B A a e d) :
    ⁅leftBond (exchange A), rightBond (exchange B)⁆ +
      ⁅rightBond (exchange A), leftBond (exchange B)⁆ = 0 := by
  have hskew : ⁅rightBond (exchange A), leftBond (exchange B)⁆ =
      -⁅leftBond (exchange B), rightBond (exchange A)⁆ :=
    (lie_skew (rightBond (exchange A)) (leftBond (exchange B))).symm
  rw [hskew, bond_commutator, bond_commutator]
  have heq : (∑ a, ∑ e, ∑ d, triple A B a e d • Results.XXZ.NoHigherLocalCharges.ZeroField.word
        (axis a) (axis e) (axis d)) =
      ∑ a, ∑ e, ∑ d, triple B A a e d • Results.XXZ.NoHigherLocalCharges.ZeroField.word
        (axis a) (axis e) (axis d) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun d _ => by rw [htr a e d]
  rw [heq, add_neg_cancel]

private theorem lie_translationSum_exchange {N : ℕ} (h₄ : 4 ≤ N)
    {A B : Matrix (Fin 3) (Fin 3) ℂ}
    (hcancel : ⁅leftBond (exchange A), rightBond (exchange B)⁆ +
      ⁅rightBond (exchange A), leftBond (exchange B)⁆ = 0) :
    ⁅Chain.translationSum .periodic (show 2 ≤ N by omega) (exchange A),
      Chain.translationSum .periodic (show 2 ≤ N by omega) (exchange B)⁆ =
      Chain.translationSum .periodic (show 2 ≤ N by omega) ⁅exchange A, exchange B⁆ := by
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
  change ⁅∑ l : Fin N, u l, ∑ j : Fin N, v j⁆ = ∑ j : Fin N, Op.embed (shift j h₂) ⁅exchange A, exchange B⁆
  rw [lie_sum]
  simp_rw [each, Finset.sum_add_distrib]
  have hshift : (∑ j : Fin N, ⁅u (σ.symm j), v j⁆) = ∑ j : Fin N, ⁅u j, v (σ j)⁆ := by
    rw [← Equiv.sum_comp σ (fun j => ⁅u (σ.symm j), v j⁆)]
    simp
  have hadj : (∑ j : Fin N, ⁅u (σ.symm j), v j⁆) + ∑ j : Fin N, ⁅u (σ j), v j⁆ = 0 := by
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hc := congrArg (Op.embed (shift j h₃)) hcancel
    simp only [Op.embed_add, embed_lie, embed_leftBond h₂ h₃, embed_rightBond h₂ h₃,
      Op.embed_zero] at hc
    simpa [u, v, σ, next_apply] using hc
  calc
    (∑ j : Fin N, ⁅u (σ.symm j), v j⁆) + (∑ j : Fin N, ⁅u j, v j⁆) +
        (∑ j : Fin N, ⁅u (σ j), v j⁆)
      = ((∑ j : Fin N, ⁅u (σ.symm j), v j⁆) + ∑ j : Fin N, ⁅u (σ j), v j⁆) +
          ∑ j : Fin N, ⁅u j, v j⁆ := by abel
    _ = ∑ j : Fin N, ⁅u j, v j⁆ := by rw [hadj, zero_add]
    _ = ∑ j : Fin N, Op.embed (shift j h₂) ⁅exchange A, exchange B⁆ := by
        simp [u, v, embed_lie]

private theorem orthogonal_translationSum_exchange {N : ℕ} (h₂ : 2 ≤ N)
    (B : Matrix (Fin 3) (Fin 3) ℂ) {Y : Op (Fin 2) (Fin N)}
    (hY : Y ∈ Chain.rangeLE (Fin 2) .periodic N 1) :
    Orthogonal Y (Chain.translationSum .periodic h₂ (exchange B)) := by
  have orth (j : Fin N) (a b : Fin 3) :
      (Y.conjTranspose * (placed j ![axis a, axis b]).matrix).trace = 0 := by
    let w : PauliWord N := placed j ![axis a, axis b]
    have hplaced (k : Fin 2) : w (offset j k.val) = (![axis a, axis b] : PauliWord 2) k := by
      have : NeZero N := ⟨by omega⟩
      have hk : k.val < N := lt_of_lt_of_le k.isLt h₂
      have hoff : offset j k.val = j + ⟨k.val, hk⟩ := by
        ext
        simp [Chain.offset, Fin.val_add]
      have hsub : (offset j k.val - j).val = k.val := by
        rw [hoff, add_sub_cancel_left]
      simp only [w, placed, hsub, k.isLt, ↓reduceDIte]
    have hj : w j = axis a := by simpa [Chain.offset_zero] using hplaced 0
    have hj1 : w (offset j 1) = axis b := by simpa using hplaced 1
    have apart : j ≠ offset j 1 := by
      simpa using (shift j h₂).injective.ne (by decide : (0 : Fin 2) ≠ 1)
    have far : ¬ w.Within 1 := by
      rintro (hid | ⟨s, inside⟩)
      · exact axis_ne_I a (hj.symm.trans (hid j))
      · obtain ⟨d, hd, left⟩ := inside j (by rw [hj]; exact axis_ne_I a)
        obtain ⟨e, he, right⟩ := inside (offset j 1) (by rw [hj1]; exact axis_ne_I b)
        obtain rfl : d = 0 := by omega
        obtain rfl : e = 0 := by omega
        exact apart (left.trans right.symm)
    have h := PauliWord.coeff_eq_zero_of_not_within hY w far
    have tr : (w.matrix * Y).trace = 0 := by simpa [PauliWord.coeff, div_eq_zero_iff] using h
    have herm : w.matrix.conjTranspose = w.matrix := PauliString.toOp_isHermitian w
    simpa only [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, herm, star_zero] using
      congrArg star tr
  unfold Orthogonal
  rw [translationSum_exchange]
  simp only [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, orth,
    smul_zero, Finset.sum_const_zero]

/-- Any spin-1/2 exchange matrix with a nonzero common left and right null vector `n` fails
`TwoLocalUnique` for every uniform magnetic field. -/
public theorem planar_not_twoLocalUnique {p : Parameters} {n : Fin 3 → ℝ} (hn : n ≠ 0)
    (hJn : p.J.mulVec n = 0) (hJTn : p.J.transpose.mulVec n = 0) :
    ¬ TwoLocalUnique (periodic.family p) (bondDensity p) := by
  have hAn : (couplings p).mulVec (fun i => (n i : ℂ)) = 0 := by
    funext i
    change (∑ j, (p.J i j : ℂ) * (n j : ℂ)) = 0
    exact_mod_cast congrFun hJn i
  have hATn : (couplings p).transpose.mulVec (fun i => (n i : ℂ)) = 0 := by
    funext i
    change (∑ j, (p.J j i : ℂ) * (n j : ℂ)) = 0
    exact_mod_cast congrFun hJTn i
  obtain ⟨B, htr, hindep⟩ := exists_independent_planar (couplings p) hn hAn hATn
  have hcancel := adjacent_cancel_of_triple_eq htr
  rintro ⟨B₂, h₆, huniq⟩
  let N := B₂
  have h₂ : 2 ≤ N := by omega
  have h₃ : 3 ≤ N := by omega
  have h₄ : 4 ≤ N := by omega
  let X : Op (Fin 2) (Fin N) := Chain.translationSum .periodic h₂ (exchange B)
  have hmem : X ∈ Chain.rangeLE (Fin 2) .periodic N 2 :=
    Chain.translationSum_mem_rangeLE h₂ le_rfl (exchange B)
  have horth : ∀ Y ∈ Chain.rangeLE (Fin 2) .periodic N 1, Orthogonal Y X :=
    fun _ hY => orthogonal_translationSum_exchange h₂ B hY
  have hcomm : ⁅hamiltonian .periodic p N, X⁆ ∈
      Chain.rangeLE (Fin 2) .periodic N 2 := by
    rw [hamiltonian_eq p h₂, add_lie]
    refine Submodule.add_mem _ ?_ ?_
    · rw [lie_translationSum_exchange h₄ hcancel]
      exact Chain.translationSum_mem_rangeLE h₂ le_rfl _
    · change ⁅Chain.translationSum .periodic (show 1 ≤ N by omega) (zeeman (fieldVector p)),
        ∑ j : Fin N, Op.embed (shift j h₂) (exchange B)⁆ ∈ Chain.rangeLE (Fin 2) .periodic N 2
      rw [lie_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [field_lie_bond h₂ j (zeeman (fieldVector p)) (exchange B)]
      exact Chain.embed_shift_mem_rangeLE h₂ le_rfl (Finset.mem_univ j) _
  obtain ⟨c, hc⟩ := (huniq N h₂ le_rfl X).mp ⟨hmem, horth, hcomm⟩
  apply hindep
  refine ⟨c, Matrix.ext fun α β => ?_⟩
  let first : Fin N := ⟨0, by omega⟩
  have hc' : X = c • Chain.translationSum .periodic h₂ (bondDensity p) := hc
  have hcoeff := congrArg (placed first ![axis α, axis β]).coeff hc'
  rw [PauliWord.coeff_smul, bondDensity_eq] at hcoeff
  rw [coeff_exchange h₃ B rfl α β, coeff_exchange h₃ (couplings p) rfl α β] at hcoeff
  simpa using hcoeff

/-- Any spin-1/2 exchange matrix with a nonzero common left and right null vector fails
`HokkyoNonintegrability.criterion.applicable`. -/
public theorem planar_not_hokkyo {p : Parameters} {n : Fin 3 → ℝ} (hn : n ≠ 0)
    (hJn : p.J.mulVec n = 0) (hJTn : p.J.transpose.mulVec n = 0) :
    ¬ HokkyoNonintegrability.criterion.applicable (periodic.family p) := by
  rintro ⟨_, _, _, h, u, hdens, hu, _, huniq⟩
  rw [eq_bondDensity_of_isStrictPart p hdens hu] at huniq
  exact planar_not_twoLocalUnique hn hJn hJTn huniq

private theorem exists_null_of_rank_two {M : Matrix (Fin 3) (Fin 3) ℝ} (hrank : M.rank = 2) :
    ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ M.mulVec n = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mpr (rank_two_iff_minor_and_det.mp hrank).2

/-! ### The five SpinHalfNearestNeighbor Hokkyo out-of-scope tasks -/

private noncomputable def rankOneChiralWitness : Parameters :=
  ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], ![0, 1, 0]⟩

private theorem rankOneChiralWitness_mem : chiralRankOneInPlaneField rankOneChiralWitness := by
  refine ⟨?_, ?_, Or.inl ?_⟩
  · intro sym
    have e := sym.apply 0 1
    norm_num [rankOneChiralWitness] at e
  · have hle : rankOneChiralWitness.J.rank ≤ 1 :=
      rank_le_one_iff_minors.mpr fun i j k l => by
        fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
          norm_num [rankOneChiralWitness]
    have hpos : 0 < rankOneChiralWitness.J.rank :=
      rank_pos_iff_entry.mpr ⟨0, 1, by norm_num [rankOneChiralWitness]⟩
    omega
  · intro h
    have e := congrFun h 0
    norm_num [rankOneChiralWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e

public theorem periodicChiralRankOneInPlaneFieldHokkyo :
    Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability.periodic.chiralRankOneInPlaneField where
  nonempty := ⟨rankOneChiralWitness, rankOneChiralWitness_mem⟩
  outside _ hp := rankOne_not_hokkyo hp.2.1

private noncomputable def xyNormalWitness : Parameters :=
  ⟨!![1, 0, 0; 0, 1, 0; 0, 0, 0], 0⟩

private theorem xyNormalWitness_mem : xyNormalField xyNormalWitness := by
  refine ⟨?_, ?_, ?_⟩
  · exact symmetric_iff_entries.mpr fun i j => by
      fin_cases i <;> fin_cases j <;> norm_num [xyNormalWitness]
  · rw [rank_two_iff_minor_and_det]
    exact ⟨⟨0, 1, 0, 1, by norm_num [xyNormalWitness]⟩,
      by norm_num [xyNormalWitness, Matrix.det_fin_three]⟩
  · funext i
    fin_cases i <;> norm_num [xyNormalWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

public theorem periodicXYNormalFieldHokkyo :
    Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability.periodic.xyNormalField where
  nonempty := ⟨xyNormalWitness, xyNormalWitness_mem⟩
  outside p hp := by
    obtain ⟨n, hn, hJn⟩ := exists_null_of_rank_two hp.2.1
    exact planar_not_hokkyo hn hJn (by rw [hp.1.eq]; exact hJn)

private noncomputable def xyInPlaneWitness : Parameters :=
  ⟨!![1, 0, 0; 0, 1, 0; 0, 0, 0], ![1, 0, 0]⟩

private theorem xyInPlaneWitness_mem : xyInPlaneComponent xyInPlaneWitness := by
  refine ⟨?_, ?_, ?_⟩
  · exact symmetric_iff_entries.mpr fun i j => by
      fin_cases i <;> fin_cases j <;> norm_num [xyInPlaneWitness]
  · rw [rank_two_iff_minor_and_det]
    exact ⟨⟨0, 1, 0, 1, by norm_num [xyInPlaneWitness]⟩,
      by norm_num [xyInPlaneWitness, Matrix.det_fin_three]⟩
  · intro h
    have e := congrFun h 0
    norm_num [xyInPlaneWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e

public theorem periodicXYInPlaneComponentHokkyo :
    Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability.periodic.xyInPlaneComponent where
  nonempty := ⟨xyInPlaneWitness, xyInPlaneWitness_mem⟩
  outside p hp := by
    obtain ⟨n, hn, hJn⟩ := exists_null_of_rank_two hp.2.1
    exact planar_not_hokkyo hn hJn (by rw [hp.1.eq]; exact hJn)

private noncomputable def chiralPlanarNormalWitness : Parameters :=
  ⟨!![0, 1, 0; -1, 0, 0; 0, 0, 0], 0⟩

private theorem chiralPlanarNormalWitness_mem :
    chiralPlanarNormalField chiralPlanarNormalWitness := by
  refine ⟨?_, ![0, 0, 1], ?_, ?_, ?_, 0, by simp [chiralPlanarNormalWitness]⟩
  · intro sym
    have e := sym.apply 0 1
    norm_num [chiralPlanarNormalWitness] at e
  · intro h
    have e := congrFun h 2
    norm_num at e
  · funext i
    fin_cases i <;>
      norm_num [chiralPlanarNormalWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · funext i
    fin_cases i <;>
      norm_num [chiralPlanarNormalWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

public theorem periodicChiralPlanarNormalFieldHokkyo :
    Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability.periodic.chiralPlanarNormalField where
  nonempty := ⟨chiralPlanarNormalWitness, chiralPlanarNormalWitness_mem⟩
  outside _ hp := by
    obtain ⟨-, n, hn, hJn, hJTn, -⟩ := hp
    exact planar_not_hokkyo hn hJn hJTn

private noncomputable def chiralRankTwoInPlaneWitness : Parameters :=
  ⟨!![0, 1, 0; -1, 0, 0; 0, 0, 0], ![1, 0, 0]⟩

private theorem chiralRankTwoInPlaneWitness_mem :
    chiralRankTwoInPlaneField chiralRankTwoInPlaneWitness := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sym
    have e := sym.apply 0 1
    norm_num [chiralRankTwoInPlaneWitness] at e
  · rw [rank_two_iff_minor_and_det]
    exact ⟨⟨0, 1, 0, 1, by norm_num [chiralRankTwoInPlaneWitness]⟩,
      by norm_num [chiralRankTwoInPlaneWitness, Matrix.det_fin_three]⟩
  · intro v
    constructor <;> intro h <;> funext i
    · have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [chiralRankTwoInPlaneWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
      fin_cases i <;>
        simp [chiralRankTwoInPlaneWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1]
    · have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [chiralRankTwoInPlaneWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1
      fin_cases i <;>
        simp [chiralRankTwoInPlaneWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1]
  · intro h
    have e := congrFun h 1
    norm_num [chiralRankTwoInPlaneWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e

public theorem periodicChiralRankTwoInPlaneFieldHokkyo :
    Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability.periodic.chiralRankTwoInPlaneField where
  nonempty := ⟨chiralRankTwoInPlaneWitness, chiralRankTwoInPlaneWitness_mem⟩
  outside p hp := by
    obtain ⟨n, hn, hJn⟩ := exists_null_of_rank_two hp.2.1
    exact planar_not_hokkyo hn hJn ((hp.2.2.1 n).mp hJn)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable
