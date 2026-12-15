module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Frame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenMajorana
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.OrientedFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Open free-end commuting local conserved quantity hierarchies for all three non-trivial
free-fermion subdomains of `SpinHalfNearestNeighbor`:
* `isingTransverse` (exact ranges `3, 4, 5, …`),
* `xyNormalField` (exact ranges `4, 6, 8, …`), and
* `chiralPlanarNormalField` (exact ranges `4, 6, 8, …`).

Each subdomain rotates via a real oriented orthonormal frame `O` with the transverse/normal axis
along `O.col 2` (`Z`) into standard open-chain Jordan–Wigner form and invokes `OpenMajorana`. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy
open OpenMajorana
open NoHigherLocalCharges.SpinFrame
open NoHigherLocalCharges.IsingMixed

private theorem applicable_openFree (p : Parameters) :
    Applicable (openFree.family p) :=
  ⟨le_rfl, fun m => ⟨max 1 m, le_max_left 1 m, le_max_right 1 m⟩,
    fun N _ => hamiltonian_isHermitian .openFree p N,
    2, 0, fun N _ _ => hamiltonian_mem_rangeLE .openFree p N⟩

private theorem perpendicular_unit (z : Fin 3 → ℝ) :
    ∃ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ z = 0 := by
  by_cases h : z 0 = 0
  · exact ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three],
      by simp [dotProduct, Fin.sum_univ_three, h]⟩
  let w : Fin 3 → ℝ := ![-z 1, z 0, 0]
  have hw : w ≠ 0 := fun eq => h (congrFun eq 1)
  have wz : w ⬝ᵥ z = 0 := by simp [w, dotProduct, Fin.sum_univ_three, mul_comm]
  obtain ⟨x, r, hr, wx, xx⟩ := unit_direction w hw
  rw [wx, smul_dotProduct, smul_eq_mul] at wz
  exact ⟨x, xx, (mul_eq_zero.mp wz).resolve_left hr.ne'⟩

private def frameMatrix (x z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ![x, crossProduct z x, z] j i

private theorem frameMatrix_col0 (x z : Fin 3 → ℝ) : (frameMatrix x z).col 0 = x := by
  funext i; rfl

private theorem frameMatrix_col1 (x z : Fin 3 → ℝ) :
    (frameMatrix x z).col 1 = crossProduct z x := by
  funext i; rfl

private theorem frameMatrix_col2 (x z : Fin 3 → ℝ) : (frameMatrix x z).col 2 = z := by
  funext i; rfl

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
  · rw [frameMatrix_col1, frameMatrix_col2, frameMatrix_col0]

/-! ### 1. Open free-end transverse-field Ising (`isingTransverse`) -/

private noncomputable def isingTransverseWitness : Parameters :=
  ⟨Matrix.vecMulVec ![0, 0, 1] ![0, 0, 1], ![1, 0, 0]⟩

private theorem isingTransverseWitness_mem : isingTransverse isingTransverseWitness := by
  have le : isingTransverseWitness.J.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have pivot : isingTransverseWitness.J 2 2 ≠ 0 := by simp [isingTransverseWitness]
  refine ⟨?_, le_antisymm le (rank_pos_iff_entry.mpr ⟨2, 2, pivot⟩), ?_, ?_⟩
  · change isingTransverseWitness.J.IsSymm
    rw [symmetric_iff_entries]
    intro i j; fin_cases i <;> fin_cases j <;> simp [isingTransverseWitness]
  · rw [fieldPerpImage_iff_columns]
    intro j; fin_cases j <;> simp [isingTransverseWitness]
  · intro h0; have := congrFun h0 0; simp [isingTransverseWitness] at this

public theorem openFreeIsingTransverse :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.openFree.isingTransverse where
  nonempty := ⟨isingTransverseWitness, isingTransverseWitness_mem⟩
  applicable p _ := applicable_openFree p
  satisfies p hp := by
    obtain ⟨d, v, hd, vv, bb, orth_vb, hJ⟩ := IsingTransverse.isingTransverse_decompose hp
    have hv_ne : v ≠ 0 := fun h => by simp [h] at vv
    have hb_ne : p.b ≠ 0 := fun h => by simp [h] at bb
    obtain ⟨x, rv, hrv, hvx, xx⟩ := unit_direction v hv_ne
    obtain ⟨z, rb, hrb, hbz, zz⟩ := unit_direction p.b hb_ne
    have xz : x ⬝ᵥ z = 0 := by
      rw [hvx, hbz, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at orth_vb
      exact (mul_eq_zero.mp ((mul_eq_zero.mp orth_vb).resolve_left hrv.ne')).resolve_left hrb.ne'
    let O := frameMatrix x z
    obtain ⟨horth, horient⟩ := oriented_frame_of_unit_pair xx zz xz
    apply satisfies_openFree_in_oriented_frame p O horth horient
    have dots (a b : Fin 3) : O.col a ⬝ᵥ O.col b = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b :=
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M a b) horth
    let c : ℝ := rv ^ 2 / d
    have hc : c ≠ 0 := div_ne_zero (pow_ne_zero 2 hrv.ne') hd
    have hqJ : (coordinates p O).J = Matrix.diagonal ![c, 0, 0] := by
      ext i j
      change (O.transpose * p.J * O) i j = Matrix.diagonal ![c, 0, 0] i j
      have hentry : (O.transpose * p.J * O) i j = O.col i ⬝ᵥ p.J.mulVec (O.col j) := by
        rw [Matrix.mul_assoc]; rfl
      rw [hentry]
      have hmul (w : Fin 3 → ℝ) : p.J.mulVec w = ((v ⬝ᵥ w) / d) • v := by
        funext k
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, hJ]
        ring
      rw [hmul, dotProduct_smul, smul_eq_mul, hvx, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul]
      have di : O.col i ⬝ᵥ x = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 := by
        simpa [O, frameMatrix_col0] using dots i 0
      have dj : x ⬝ᵥ O.col j = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 j := by
        simpa [O, frameMatrix_col0] using dots 0 j
      rw [di, dj]
      fin_cases i <;> fin_cases j <;> simp [c, Matrix.diagonal, Matrix.one_apply, sq]; ring
    have hqb : (coordinates p O).b = ![0, 0, rb] := by
      funext i
      change O.col i ⬝ᵥ p.b = ![0, 0, rb] i
      rw [hbz, dotProduct_smul, smul_eq_mul]
      have di : O.col i ⬝ᵥ z = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 := by
        simpa [O, frameMatrix_col2] using dots i 2
      rw [di]
      fin_cases i <;> simp [Matrix.one_apply]
    exact openIsing_satisfies hqJ hqb hc hrb.ne'

/-! ### 2. Open free-end normal-field XY (`xyNormalField`) -/

private noncomputable def xyNormalWitness : Parameters :=
  ⟨Matrix.diagonal ![1, 1, 0], ![0, 0, 1]⟩

private theorem xyNormalWitness_mem : xyNormalField xyNormalWitness := by
  refine ⟨?_, ?_, ?_⟩
  · exact symmetric_iff_entries.mpr fun i j => by fin_cases i <;> fin_cases j <;> simp [xyNormalWitness]
  · have hset : (Finset.univ.filter fun i : Fin 3 => (![(1 : ℝ), 1, 0] i ≠ 0)) = {0, 1} := by
      ext i; fin_cases i <;> simp
    rw [show xyNormalWitness.J = Matrix.diagonal ![(1 : ℝ), 1, 0] from rfl, Matrix.rank_diagonal,
      Fintype.card_subtype, hset]
    decide
  · funext i; fin_cases i <;> simp [xyNormalWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

public theorem openFreeXYNormalField :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.openFree.xyNormalField where
  nonempty := ⟨xyNormalWitness, xyNormalWitness_mem⟩
  applicable p _ := applicable_openFree p
  satisfies p hp := by
    have rank := hp.2.1
    let herm : p.J.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hp.1
    have hdet : p.J.det = 0 := by
      by_contra hn
      have := rank_three_iff_det_ne_zero.mpr hn
      omega
    obtain ⟨i₀, hi₀⟩ : ∃ i, herm.eigenvalues i = 0 := by
      rw [herm.det_eq_prod_eigenvalues, Finset.prod_eq_zero_iff] at hdet
      simpa using hdet
    obtain ⟨j₀, hj₀⟩ : ∃ j, herm.eigenvalues j ≠ 0 := by
      by_contra! h
      have r := herm.rank_eq_rank_diagonal
      rw [show herm.eigenvalues = 0 from funext h] at r
      simp at r; omega
    let U := herm.eigenvectorUnitary
    have Udots (a b : Fin 3) : U.val.col a ⬝ᵥ U.val.col b = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
      have e := congrFun (congrFun (Unitary.coe_star_mul_self U) a) b
      simpa [dotProduct, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Unitary.coe_star, Matrix.col] using e
    have ji : j₀ ≠ i₀ := fun e => hj₀ (e ▸ hi₀)
    let x := U.val.col j₀
    let z := U.val.col i₀
    have xx : x ⬝ᵥ x = 1 := by simpa using Udots j₀ j₀
    have zz : z ⬝ᵥ z = 1 := by simpa using Udots i₀ i₀
    have xz : x ⬝ᵥ z = 0 := by simpa [ji] using Udots j₀ i₀
    have jx : p.J.mulVec x = herm.eigenvalues j₀ • x := by
      simpa [U, x] using herm.mulVec_eigenvectorBasis j₀
    have jz : p.J.mulVec z = 0 := by
      simpa [U, z, hi₀] using herm.mulVec_eigenvectorBasis i₀
    let O := frameMatrix x z
    obtain ⟨horth, horient⟩ := oriented_frame_of_unit_pair xx zz xz
    apply satisfies_openFree_in_oriented_frame p O horth horient
    let q := coordinates p O
    have entry (a b : Fin 3) : q.J a b = O.col a ⬝ᵥ p.J.mulVec (O.col b) := by
      change (O.transpose * p.J * O) a b = _; rw [Matrix.mul_assoc]; rfl
    have symq : q.J.IsSymm := by
      change (O.transpose * p.J * O).transpose = _
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hp.1, ← Matrix.mul_assoc]
      rfl
    have hcol (a : Fin 3) : q.J a 2 = 0 := by
      rw [entry, frameMatrix_col2, jz, dotProduct_zero]
    have hrow (a : Fin 3) : q.J 2 a = 0 := (symq.apply a 2).trans (hcol a)
    have h00 : q.J 0 0 = herm.eigenvalues j₀ := by
      rw [entry, frameMatrix_col0, jx, dotProduct_smul, xx, smul_eq_mul, mul_one]
    have h10 : q.J 1 0 = 0 := by
      rw [entry, frameMatrix_col0, jx, dotProduct_smul, smul_eq_mul]
      have d10 : O.col 1 ⬝ᵥ x = 0 := by
        have h10' : O.col 1 ⬝ᵥ O.col 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 0 :=
          congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 0) horth
        simpa [O, frameMatrix_col0] using h10'
      rw [d10, mul_zero]
    have h01 : q.J 0 1 = 0 := (symq.apply 1 0).trans h10
    have hqJ_diag : q.J = Matrix.diagonal ![q.J 0 0, q.J 1 1, 0] := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal, hcol, hrow, h01, h10]
    have h11_ne : q.J 1 1 ≠ 0 := by
      intro h0
      have hOdet : O.det ≠ 0 := by
        intro hd; have e := congrArg Matrix.det horth; simp [O, Matrix.det_mul, hd] at e
      have hrank : q.J.rank = 2 := by
        change (O.transpose * p.J * O).rank = 2
        rw [Matrix.rank_mul_eq_left_of_det_ne_zero O _ hOdet,
          Matrix.rank_mul_eq_right_of_det_ne_zero O.transpose _ (by simpa using hOdet), rank]
      rw [hqJ_diag, h0, Matrix.rank_diagonal] at hrank
      have hsupp : Finset.univ.filter (fun i : Fin 3 => ![q.J 0 0, (0 : ℝ), 0] i ≠ 0) = {0} := by
        ext i; fin_cases i <;> simp [h00, hj₀]
      simp [Fintype.card_subtype, hsupp] at hrank
    have hqb : q.b = ![0, 0, q.b 2] := by
      have hker : q.J.mulVec q.b = 0 := by
        have hback : O.mulVec q.b = p.b := by
          change O.mulVec (O.transpose.mulVec p.b) = p.b
          rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp horth, Matrix.one_mulVec]
        change (O.transpose * p.J * O).mulVec q.b = 0
        rw [← Matrix.mulVec_mulVec, hback, ← Matrix.mulVec_mulVec, hp.2.2, Matrix.mulVec_zero]
      rw [hqJ_diag] at hker
      have v0 := congrFun hker 0
      have v1 := congrFun hker 1
      simp [Matrix.mulVec_diagonal, h00, hj₀] at v0
      simp [Matrix.mulVec_diagonal, h11_ne] at v1
      funext a; fin_cases a <;> simp [v0, v1]
    have hstep_det : (stepBlock (q.J 0 0) (q.J 0 1) (q.J 1 0) (q.J 1 1)).det ≠ 0 := by
      rw [stepBlock, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, h01, h10, h00]
      have hne : q.J 1 1 * herm.eigenvalues j₀ ≠ 0 := mul_ne_zero h11_ne hj₀
      intro h; apply hne; linarith
    exact openPlanar_satisfies hrow hcol hqb (Or.inl hstep_det)

/-! ### 3. Open free-end chiral planar normal-field (`chiralPlanarNormalField`) -/

private noncomputable def chiralPlanarWitness : Parameters :=
  ⟨!![0, 0, 0; 0, 0, 1; 0, 0, 0], 0⟩

private theorem chiralPlanarWitness_mem : chiralPlanarNormalField chiralPlanarWitness := by
  refine ⟨?_, ![1, 0, 0], ?_, ?_, ?_, 0, by simp [chiralPlanarWitness]⟩
  · intro sym; have e := sym.apply 1 2; norm_num [chiralPlanarWitness] at e
  · intro h; have := congrFun h 0; norm_num at this
  · funext i; fin_cases i <;> norm_num [chiralPlanarWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · funext i; fin_cases i <;> norm_num [chiralPlanarWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

public theorem openFreeChiralPlanarNormalField :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.openFree.chiralPlanarNormalField where
  nonempty := ⟨chiralPlanarWitness, chiralPlanarWitness_mem⟩
  applicable p _ := applicable_openFree p
  satisfies p hp := by
    obtain ⟨hnsym, n, hn, jn, jtn, c, hb⟩ := hp
    obtain ⟨z, r, hr, hnz, zz⟩ := unit_direction n hn
    obtain ⟨x, xx, xz⟩ := perpendicular_unit z
    let O := frameMatrix x z
    obtain ⟨horth, horient⟩ := oriented_frame_of_unit_pair xx zz xz
    apply satisfies_openFree_in_oriented_frame p O horth horient
    let q := coordinates p O
    have jz : p.J.mulVec z = 0 := by
      rw [hnz, Matrix.mulVec_smul] at jn
      exact (smul_eq_zero.mp jn).resolve_left hr.ne'
    have jtz : p.J.transpose.mulVec z = 0 := by
      rw [hnz, Matrix.mulVec_smul] at jtn
      exact (smul_eq_zero.mp jtn).resolve_left hr.ne'
    have entry (a b : Fin 3) : q.J a b = O.col a ⬝ᵥ p.J.mulVec (O.col b) := by
      change (O.transpose * p.J * O) a b = _; rw [Matrix.mul_assoc]; rfl
    have hcol (a : Fin 3) : q.J a 2 = 0 := by
      rw [entry, frameMatrix_col2, jz, dotProduct_zero]
    have hrow (a : Fin 3) : q.J 2 a = 0 := by
      rw [entry, frameMatrix_col2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        jtz, zero_dotProduct]
    have hqb : q.b = ![0, 0, c * r] := by
      funext i
      change O.col i ⬝ᵥ p.b = ![0, 0, c * r] i
      rw [hb, hnz, smul_smul, dotProduct_smul, smul_eq_mul]
      have di : O.col i ⬝ᵥ z = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 := by
        have hi2 : O.col i ⬝ᵥ O.col 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 :=
          congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i 2) horth
        simpa [O, frameMatrix_col2] using hi2
      rw [di]
      fin_cases i <;> simp [Matrix.one_apply]
    have hstep_tr : (stepBlock (q.J 0 0) (q.J 0 1) (q.J 1 0) (q.J 1 1)).trace ≠ 0 := by
      intro htr0
      have heq10 : q.J 1 0 = q.J 0 1 := by
        simp only [stepBlock, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at htr0
        linarith
      have hqsym : q.J.IsSymm := symmetric_iff_entries.mpr fun a b => by
        fin_cases a <;> fin_cases b <;> simp [hrow, hcol, heq10]
      have hpsym : p.J.IsSymm := by
        have hback : p.J = O * q.J * O.transpose := by
          have hO1 : O * O.transpose = 1 := mul_eq_one_comm.mp horth
          change p.J = O * (O.transpose * p.J * O) * O.transpose
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hO1, one_mul, Matrix.mul_assoc, hO1, mul_one]
        change p.J.transpose = p.J
        rw [hback, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          hqsym.eq, Matrix.mul_assoc]
      exact hnsym hpsym
    exact openPlanar_satisfies hrow hcol hqb (Or.inr hstep_tr)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
