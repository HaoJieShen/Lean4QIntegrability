module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges
import Lean4QIntegrability.Knowledge.Pauli.PauliAlgebra
import Lean4QIntegrability.Knowledge.Pauli.RangeReduction
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.CanonicalRows
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.DefectRow
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.Elimination
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.InteriorRows
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.MarkedWindow
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.PhysicalRows
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.RealFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.TensorRows
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.TopShape
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.WindowRows
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Proof of `NoHigherLocalCharges` on open chains with free ends (`openFree`) for the two
Family III (planar rank-two in-plane-field) subdomains of `SpinHalfNearestNeighbor`:

- `xyInPlaneComponent`
- `chiralRankTwoInPlaneField`

Using `PlanarInPlane.rank_two_canonical_frame` and `SpinFrame.hamiltonian_in_frame`, an oriented
spin rotation puts the exchange into `padPlane B` (`B ∈ GL₂(ℂ)`) and aligns the in-plane field
along `X` (`p.b 1 = 0`, `p.b 0 ≠ 0`) while preserving `openFree` locality. On any open window
`s + m ≤ N` (`m ∈ {n + 3, n + 4}`), the missing closing bond at `N - 1` is exterior to `[s, s + m - 1]`,
so `PlanarInPlane.exterior_bond_zero` implies the periodic commutator row vanishes verbatim on
every full open-window probe. Finite-horizon planar shape and single-`Y` forward elimination kill
the entire `endpointTable Q 1` at `s = 1`, and invertibility of `padPlane B` propagates vanishing
of all 9 entries of `endpointTable Q s` rightward to `N - (n + 3)` and leftward to `0`, dropping
`Q` from open range `n + 3` to `n + 2`. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane
open Chain (offset shift)
open XYZZeroField (couplings bondDensity_eq axis_ne_I)

attribute [local instance] LieRing.ofAssociativeRing

/-! ### Open-chain locality and boundary isolation via `exterior_bond_zero` -/

private lemma rangeOpen_le_periodic {N k : ℕ} :
    Chain.rangeLE (Fin 2) .openFree N k ≤ Chain.rangeLE (Fin 2) .periodic N k := by
  apply Submodule.span_le.mpr
  rintro X (rfl | ⟨m, hm, hmk, j, _, A, rfl⟩)
  · exact Chain.one_mem_rangeLE
  · exact Chain.embed_shift_mem_rangeLE hm hmk (Finset.mem_univ j) A

private lemma hamiltonian_periodic_sub_open (p : Parameters) {N : ℕ} (hN : 2 ≤ N) :
    hamiltonian .periodic p N - hamiltonian .openFree p N =
      Op.embed (shift ⟨N - 1, by omega⟩ hN) (bondDensity p) := by
  classical
  unfold hamiltonian
  rw [dite_eq_left hN, dite_eq_left hN]
  rw [add_sub_add_right_eq_sub]
  unfold Chain.translationSum
  have h2 : Boundary.periodic.starts N 2 =
      insert ⟨N - 1, by omega⟩ (Boundary.openFree.starts N 2) := by
    ext j
    simp only [Boundary.starts, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
      Fin.ext_iff, true_iff]
    omega
  have hnot : (⟨N - 1, by omega⟩ : Fin N) ∉ Boundary.openFree.starts N 2 := by
    simp [Boundary.starts]; omega
  rw [h2, Finset.sum_insert hnot, add_sub_cancel_right]

private lemma open_commutator_row_zero {N m k : ℕ} (hN : 2 ≤ N) (p : Parameters)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .openFree k (hamiltonian .openFree p N) Q)
    (s : Fin N) (v : PauliWord m)
    (hclose : ∀ a b : Fin 3, (placed s v).response (placed ⟨N - 1, by omega⟩ ![axis a, axis b]) Q = 0) :
    (placed s v).coeff ⁅hamiltonian .periodic p N, Q⁆ = 0 := by
  have hper : hamiltonian .periodic p N =
      hamiltonian .openFree p N + Op.embed (shift ⟨N - 1, by omega⟩ hN) (bondDensity p) := by
    rw [← hamiltonian_periodic_sub_open p hN, add_sub_cancel]
  rw [hper, add_lie, hQ.2.lie_eq, zero_add]
  unfold bondDensity
  simp only [Op.embed_sum, Op.embed_smul, sum_lie, smul_lie, PauliWord.coeff_sum, PauliWord.coeff_smul]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  have hemb : Op.embed (shift ⟨N - 1, by omega⟩ hN) (PauliWord.matrix ![axis a, axis b]) =
      (placed ⟨N - 1, by omega⟩ (![axis a, axis b] : PauliWord 2)).matrix := by
    exact PauliWord.embed_matrix _ _ _ (fun i => placed_at _ _ hN i)
      (fun i hi => placed_miss _ _ i fun d e => hi ⟨d, e.symm⟩)
  rw [hemb, Ring.lie_def, PauliWord.response_eq, hclose a b, mul_zero]

private lemma open_conservation_row_same {N n : ℕ} (hN : 2 * (n + 3) ≤ N) (p : Parameters)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .openFree (n + 3) (hamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 3) ≤ N) (v : PauliWord (n + 3))
    (hl : v 0 ≠ .I) (hr : v (Fin.last (n + 2)) ≠ .I) :
    (placed s v).coeff ⁅hamiltonian .periodic p N, Q⁆ = 0 := by
  apply open_commutator_row_zero (by omega) p hQ s v
  intro a b
  let d : Fin N := ⟨(N - 1) - s.val, by omega⟩
  have hoff : offset s d.val = ⟨N - 1, by omega⟩ := by
    apply Fin.ext
    simp only [Chain.offset, d]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [← hoff]
  exact exterior_bond_zero (n := n + 1) (by omega) s v hl hr d (by dsimp [d]; omega)
    (axis a) (axis b) (axis_ne_I a) (axis_ne_I b) (rangeOpen_le_periodic hQ.1)

private lemma open_conservation_row_next {N n : ℕ} (hN : 2 * (n + 4) ≤ N) (p : Parameters)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .openFree (n + 3) (hamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 4) ≤ N) (v : PauliWord (n + 4))
    (hl : v 0 ≠ .I) (hr : v (Fin.last (n + 3)) ≠ .I) :
    (placed s v).coeff ⁅hamiltonian .periodic p N, Q⁆ = 0 := by
  apply open_commutator_row_zero (by omega) p hQ s v
  intro a b
  let d : Fin N := ⟨(N - 1) - s.val, by omega⟩
  have hoff : offset s d.val = ⟨N - 1, by omega⟩ := by
    apply Fin.ext
    simp only [Chain.offset, d]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [← hoff]
  have hQ4 : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 4) :=
    Chain.rangeLE_mono (by omega : n + 3 ≤ n + 4) (rangeOpen_le_periodic hQ.1)
  exact exterior_bond_zero (n := n + 2) (by omega) s v hl hr d (by dsimp [d]; omega)
    (axis a) (axis b) (axis_ne_I a) (axis_ne_I b) hQ4

/-! ### Open-chain extension rows and localized marked window rows -/

private lemma open_extension_rows {N n : ℕ} (hN : 2 * (n + 4) ≤ N) (p : Parameters)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .openFree (n + 3) (hamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 4) ≤ N) (x y : Pauli) (m : List Pauli) (hm : m.length = n) :
    couplings p * crossTable x * endpointTable Q (offset s 1) (m ++ [y]) =
      endpointTable Q s (x :: m) * crossTable y * couplings p := by
  have hQper : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3) := rangeOpen_le_periodic hQ.1
  ext i j
  let letters := axis i :: x :: (m ++ [y, axis j])
  have len : letters.length = n + 4 := by simp [letters, hm]
  let v := readList letters len
  have hl : v 0 ≠ .I := by simpa [v, readList, letters] using axis_ne_I i
  have hr : v (Fin.last (n + 3)) ≠ .I := by
    have he : v (Fin.last (n + 3)) = axis j := by
      simp [v, readList, letters, ← hm]
    rw [he]; exact axis_ne_I j
  have hrow := open_conservation_row_next hN p hQ s hs v hl hr
  rw [extension_end_coefficient (n := n + 1) (by omega) p hQper s v hl hr] at hrow
  have hactual : placed s v = placedList s letters := placed_readList s letters len
  rw [hactual] at hrow
  have hL (a b : Fin 3) :
      (placedList s letters).response (placed s ![axis a, axis b]) Q =
        if i = a then (2 * Complex.I) * ∑ t : Fin 3, crossTable x b t *
          endpointTable Q (offset s 1) (m ++ [y]) t j else 0 := by
    have h1 : letters = axis i :: x :: ((m ++ [y]) ++ [axis j]) := by simp [letters, List.append_assoc]
    rw [h1]
    exact left_extension hQper s i j a b x (m ++ [y]) (by simp [hm]) (by omega)
  have hR (a b : Fin 3) :
      (placedList s letters).response (placed (offset s (n + 2)) ![axis a, axis b]) Q =
        if j = b then -(2 * Complex.I) * ∑ t : Fin 3, endpointTable Q s (x :: m) i t *
          crossTable y t a else 0 := by
    have h1 : letters = (axis i :: (x :: m)) ++ [y, axis j] := by simp [letters]
    rw [h1]
    have hlen : (x :: m).length + 1 = n + 2 := by simp [hm]
    rw [← hlen]
    exact right_extension hQper s i j a b y (x :: m) (by simp [hm]) (by omega)
  simp only [hL, hR, mul_add, Finset.sum_add_distrib] at hrow
  have hleft_sum :
      (∑ a : Fin 3, ∑ b : Fin 3, (p.J a b : ℂ) *
        if i = a then (2 * Complex.I) * ∑ t : Fin 3, crossTable x b t *
          endpointTable Q (offset s 1) (m ++ [y]) t j else 0) =
      (2 * Complex.I) * ∑ t : Fin 3, ∑ b : Fin 3, (p.J i b : ℂ) * crossTable x b t *
        endpointTable Q (offset s 1) (m ++ [y]) t j := by
    rw [Finset.sum_comm]
    have hstep (b : Fin 3) : (∑ a : Fin 3, (p.J a b : ℂ) *
        if i = a then (2 * Complex.I) * ∑ t : Fin 3, crossTable x b t *
          endpointTable Q (offset s 1) (m ++ [y]) t j else 0) =
        (p.J i b : ℂ) * ((2 * Complex.I) * ∑ t : Fin 3, crossTable x b t *
          endpointTable Q (offset s 1) (m ++ [y]) t j) := by
      simp [mul_ite]
    simp_rw [hstep, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => by ring
  have hright_sum :
      (∑ a : Fin 3, ∑ b : Fin 3, (p.J a b : ℂ) *
        if j = b then -(2 * Complex.I) * ∑ t : Fin 3, endpointTable Q s (x :: m) i t *
          crossTable y t a else 0) =
      -(2 * Complex.I) * ∑ a : Fin 3, ∑ t : Fin 3, endpointTable Q s (x :: m) i t *
        crossTable y t a * (p.J a j : ℂ) := by
    have hstep (a : Fin 3) : (∑ b : Fin 3, (p.J a b : ℂ) *
        if j = b then -(2 * Complex.I) * ∑ t : Fin 3, endpointTable Q s (x :: m) i t *
          crossTable y t a else 0) =
        (p.J a j : ℂ) * (-(2 * Complex.I) * ∑ t : Fin 3, endpointTable Q s (x :: m) i t *
          crossTable y t a) := by
      simp [mul_ite]
    simp_rw [hstep, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => by ring
  rw [hleft_sum, hright_sum] at hrow
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left h2i
  simp only [couplings, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
  linear_combination hrow

/-! ### Finite-horizon shape, forward elimination, and bidirectional propagation -/

private lemma open_endpoint_shape {N n : ℕ} (hN : 2 * (n + 4) ≤ N) (p : Parameters) (B : Blockˣ)
    (ex : p.J.map Complex.ofReal = padPlane B)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .openFree (n + 3) (hamiltonian .openFree p N) Q)
    (s : Fin N) (hs1 : 1 ≤ s.val) (hs2 : s.val + (n + 4) ≤ N) (m : List Pauli) (hm : m.length = n + 1) :
    padPlane (corner (endpointTable Q s m)) = endpointTable Q s m := by
  have raw (r : Fin N) (hr : r.val + (n + 4) ≤ N) (x y : Pauli) (mid : List Pauli) (hmid : mid.length = n) :
      padPlane B * crossTable x * endpointTable Q (offset r 1) (mid ++ [y]) =
        endpointTable Q r (x :: mid) * crossTable y * padPlane B := by
    simpa only [couplings, ex] using open_extension_rows hN p hQ r hr x y mid hmid
  have hrow : ∀ j, endpointTable Q s m 2 j = 0 := by
    cases m with
    | nil => simp at hm
    | cons x tail =>
      apply first_z_eq_zero (B : Block) (↑B⁻¹ : Block) (Units.mul_inv B)
      intro y j
      have e := congrFun (congrFun (raw s hs2 x y tail (by simpa using hm)) 2) j
      rw [← e]
      simp [padPlane, Matrix.mul_apply, Matrix.vecMul]
  have hcol : ∀ i, endpointTable Q s m i 2 = 0 := by
    have hne : m ≠ [] := by intro h; simp [h] at hm
    obtain ⟨pre, y, hmy⟩ : ∃ pre y, m = pre ++ [y] :=
      ⟨m.dropLast, m.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    subst hmy
    let sp : Fin N := ⟨s.val - 1, by omega⟩
    have hsp : offset sp 1 = s := by
      apply Fin.ext; simp [Chain.offset, sp, Nat.mod_eq_of_lt (by omega : s.val - 1 + 1 < N)]; omega
    apply last_z_eq_zero (B : Block) (↑B⁻¹ : Block) (Units.inv_mul B)
    intro x i
    have e := congrFun (congrFun (raw sp (by dsimp [sp]; omega) x y pre (by simp at hm; omega)) i) 2
    rw [hsp] at e
    rw [e]
    simp [padPlane, Matrix.mul_apply, Fin.sum_univ_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corner, padPlane, hrow, hcol]

private lemma open_interior_eq_zero {N n : ℕ} (hN : 2 * (n + 4) ≤ N) (p : Parameters) (B : Blockˣ)
    (ex : p.J.map Complex.ofReal = padPlane B)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .openFree (n + 3) (hamiltonian .openFree p N) Q) :
    ∀ (pre : List Pauli) (a : Pauli) (tail : List Pauli), a ≠ .Z →
      (pre ++ a :: tail).length = n + 1 →
      ∀ (s : Fin N), 1 ≤ s.val → s.val + pre.length + (n + 5) ≤ N →
        corner (endpointTable Q s (pre ++ a :: tail)) = 0 := by
  let L : Block := (B : Block) * epsilon
  let R : Block := epsilon * (B : Block)
  let Rinv : Block := (↑B⁻¹ : Block) * (-epsilon)
  have hR : R * Rinv = 1 := by
    have he : epsilon * (-epsilon) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [epsilon, Matrix.mul_apply, Fin.sum_univ_two]
    calc
      R * Rinv = epsilon * ((B : Block) * (↑B⁻¹ : Block)) * (-epsilon) := by simp [R, Rinv, Matrix.mul_assoc]
      _ = 1 := by rw [Units.mul_inv, Matrix.mul_one, he]
  have recover (T : Block) (hT : T * R = 0) : T = 0 := by
    simpa [Matrix.mul_assoc, hR] using congrArg (· * Rinv) hT
  have hstep (s : Fin N) (hs1 : 1 ≤ s.val) (hs2 : s.val + (n + 5) ≤ N)
      (q : Pauli) (mid : List Pauli) (hmid : mid.length = n) :
      corner (endpointTable Q s (q :: mid)) * R =
        if q = .Z then L * corner (endpointTable Q (offset s 1) (mid ++ [.Z])) else 0 := by
    have hraw := open_extension_rows hN p hQ s (by omega) q .Z mid hmid
    rw [couplings, ex] at hraw
    have hs_eq := open_endpoint_shape hN p B ex hQ s hs1 (by omega) (q :: mid) (by simp [hmid])
    have hs1_val : (offset s 1).val = s.val + 1 := by
      simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + 1 < N)]
    have hs1_eq := open_endpoint_shape hN p B ex hQ (offset s 1) (by omega) (by omega)
      (mid ++ [.Z]) (by simp [hmid])
    rw [← hs_eq, ← hs1_eq] at hraw
    have hsand (A C : Block) (u : Pauli) :
        corner (padPlane A * crossTable u * padPlane C) =
          if u = .Z then A * epsilon * C else 0 := by
      cases u <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [corner, padPlane, crossTable, epsilon, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    have hproj := congrArg corner hraw
    have hr : corner (padPlane (corner (endpointTable Q s (q :: mid))) * crossTable .Z * padPlane B) =
        corner (endpointTable Q s (q :: mid)) * R := by
      rw [hsand]; simp [R, Matrix.mul_assoc]
    have hl : corner (padPlane B * crossTable q * padPlane (corner (endpointTable Q (offset s 1) (mid ++ [.Z])))) =
        if q = .Z then L * corner (endpointTable Q (offset s 1) (mid ++ [.Z])) else 0 := by
      rw [hsand]
    rw [hr, hl] at hproj
    exact hproj.symm
  intro pre
  induction pre with
  | nil =>
    intro a tail ha hsize s hs1 hs2
    have hs2' : s.val + (n + 5) ≤ N := by simp at hs2; omega
    exact recover _ (by simpa [ha] using hstep s hs1 hs2' a tail (by simpa using hsize))
  | cons q pre ih =>
    intro a tail ha hsize s hs1 hs2
    apply recover
    have hmid_len : (pre ++ a :: tail).length = n := by simpa using hsize
    have hs2' : s.val + (n + 5) ≤ N := by simp at hs2; omega
    change corner (endpointTable Q s (q :: (pre ++ a :: tail))) * R = 0
    rw [hstep s hs1 hs2' q (pre ++ a :: tail) hmid_len]
    split_ifs with hq
    · have hs1_val : (offset s 1).val = s.val + 1 := by
        simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + 1 < N)]
      have hrec := ih a (tail ++ [.Z]) ha (by simp at hsize ⊢; omega) (offset s 1)
        (by omega) (by simp at hs2; omega)
      simpa [List.append_assoc] using congrArg (L * ·) hrec
    · rfl

private lemma open_topShapeAt {N n : ℕ} (hN : 2 * (n + 4) ≤ N) (p : Parameters) (B : Blockˣ)
    (ex : p.J.map Complex.ofReal = padPlane B)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .openFree (n + 3) (hamiltonian .openFree p N) Q)
    (s : Fin N) (hs1 : 1 ≤ s.val) (hs2 : s.val + 2 * (n + 4) ≤ N) :
    TopShapeAt Q n s := by
  have hint_zero := open_interior_eq_zero hN p B ex hQ
  have hshape := open_endpoint_shape hN p B ex hQ s hs1 (by omega)
  intro u hl hr i hi
  have label_of_ne_I {x : Pauli} (h : x ≠ .I) : ∃ a : Fin 3, x = axis a := by
    cases x
    · exact (h rfl).elim
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨a, ha⟩ := label_of_ne_I hl
  obtain ⟨b, hb⟩ := label_of_ne_I hr
  let m := List.ofFn (fun d : Fin (n + 1) => u d.succ.castSucc)
  have hm : m.length = n + 1 := by simp [m]
  have hlist : List.ofFn u = u 0 :: (m ++ [u (Fin.last (n + 2))]) := by
    rw [List.ofFn_succ', List.ofFn_succ, List.concat_eq_append]; rfl
  have hcoeff : (placed s u).coeff Q = endpointTable Q s m a b := by
    have hlen : (List.ofFn u).length = n + 3 := List.length_ofFn
    have heq : readList (List.ofFn u) hlen = u := by funext k; simp only [readList, Fin.getElem_fin, List.getElem_ofFn]
    change (placed s u).coeff Q = listCoeff Q s (axis a :: (m ++ [axis b]))
    rw [← ha, ← hb, ← hlist, listCoeff, ← placed_readList s (List.ofFn u) hlen, heq]
  rw [hcoeff]
  have nonplanar {c : Fin 3} (h : ¬ (axis c = .X ∨ axis c = .Y)) : c = 2 := by
    fin_cases c <;> simp_all [axis]
  by_cases first : i.val = 0
  · have eq : i = 0 := Fin.ext first
    have az := nonplanar (by simpa [Allowed, eq, ha] using hi)
    rw [← hshape m hm, az]; fin_cases b <;> rfl
  by_cases last : i.val + 1 = n + 3
  · have eq : i = Fin.last (n + 2) := Fin.ext (by change i.val = n + 2; omega)
    have bz := nonplanar (by simpa [Allowed, eq, hb] using hi)
    rw [← hshape m hm, bz]; fin_cases a <;> rfl
  · let d : Fin (n + 1) := ⟨i.val - 1, by omega⟩
    have atPos : d.succ.castSucc = i := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
    have hmem : u i ∈ m := List.mem_ofFn.mpr ⟨d, congrArg u atPos⟩
    obtain ⟨pre, tail, split⟩ := List.append_of_mem hmem
    have hpre_len : pre.length ≤ n := by
      have := congrArg List.length split; simp [hm] at this; omega
    have nz : u i ≠ .Z := by simpa only [Allowed, ite_eq_right (not_or.mpr ⟨first, last⟩)] using hi
    have hcz := hint_zero pre (u i) tail nz (split ▸ hm) s hs1 (by omega)
    rw [← hshape m hm, split, hcz]; fin_cases a <;> fin_cases b <;> rfl

private lemma open_top_move {N n : ℕ} (hN : 2 * (n + 4) ≤ N) (p : Parameters) (B : Blockˣ)
    (ex : p.J.map Complex.ofReal = padPlane B)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .openFree (n + 3) (hamiltonian .openFree p N) Q)
    (s : Fin N) (hs1 : 1 ≤ s.val) (hs2 : s.val + (n + 5) ≤ N) :
    ((B : Block) * epsilon) * topBlock Q n (offset s 1) = topBlock Q n s * (epsilon * (B : Block)) := by
  have e := open_extension_rows hN p hQ s (by omega) .Z .Z (zRun n) (zRun_length n)
  rw [couplings, ex, ← zRun_snoc, ← zRun_cons] at e
  have hs1_val : (offset s 1).val = s.val + 1 := by
    simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + 1 < N)]
  rw [← open_endpoint_shape hN p B ex hQ (offset s 1) (by omega) (by omega) _ (zRun_length _),
    ← open_endpoint_shape hN p B ex hQ s hs1 (by omega) _ (zRun_length _)] at e
  have top_eq (s' : Fin N) : corner (endpointTable Q s' (zRun (n + 1))) = topBlock Q n s' := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have lhs_eq (A D : Block) : corner (padPlane A * crossTable .Z * padPlane D) = A * epsilon * D := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [corner, padPlane, crossTable, epsilon, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  have proj := congrArg corner e
  rw [lhs_eq, lhs_eq] at proj
  simpa only [top_eq, Matrix.mul_assoc] using proj

/-! ### Open-chain marked rows at any single valid window `s + (n + 3) ≤ N` -/

private lemma open_canonical_marked_row {N n : ℕ} (hN : 2 * (n + 3) ≤ N) (p : Parameters) (B : Block)
    (ex : p.J.map Complex.ofReal = padPlane B) (hy : p.b 1 = 0)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .openFree (n + 3) (hamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 3) ≤ N) (shape : TopShapeAt Q n s)
    (x l r y mark : Pauli) (tail head pre post : List Pauli)
    (ltail : tail.length = n) (lhead : head.length = n)
    (eqright : x :: l :: (tail ++ [y]) = (x :: head) ++ [r, y])
    (eqmark : x :: l :: (tail ++ [y]) = pre ++ mark :: post)
    (full : ∀ a ∈ x :: l :: (tail ++ [y]), a ≠ .I)
    (bad : ¬ Allowed (n + 3) pre.length mark) :
    let bond (a b : Pauli) :=
      (if a = x then (l.phase b - b.phase l) *
        listCoeff Q (offset s 1) (l.combine b :: (tail ++ [y])) else 0) +
      (if b = y then (r.phase a - a.phase r) *
        listCoeff Q s ((x :: head) ++ [r.combine a]) else 0)
    let field (a : Pauli) := (mark.phase a - a.phase mark) *
      listCoeff Q s (pre ++ mark.combine a :: post)
    (∑ a, ∑ b, B a b * bond (plane a) (plane b)) +
      ((p.b 0 : ℂ) * field .X + (p.b 2 : ℂ) * field .Z) = 0 := by
  -- Identical proof to `PlanarInPlane.canonical_marked_row`, using `open_conservation_row_same`!
  intro bond field
  have hQper : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3) := rangeOpen_le_periodic hQ.1
  let letters := x :: l :: (tail ++ [y])
  have len : letters.length = n + 3 := by simp [letters, ltail, Nat.add_assoc]
  let w := readList letters len
  have good (i : Fin (n + 3)) : w i ≠ .I := full _ (List.getElem_mem _)
  have mfit : pre.length < n + 3 := by
    have e : (pre ++ mark :: post).length = n + 3 := eqmark ▸ len
    simp at e; omega
  let d : Fin (n + 3) := ⟨pre.length, mfit⟩
  have value : w d = mark := by simp [w, readList, letters, eqmark, d]
  have wrong (u : PauliWord (n + 3)) (hl : u 0 ≠ .I) (hr : u (Fin.last (n + 2)) ≠ .I)
      (hm : u d = w d) : (placed s u).coeff Q = 0 := by
    apply shape u hl hr d
    rwa [hm, value]
  -- Derive `maximal_end_row` from `open_conservation_row_same` + `window_row`!
  have hrow := open_conservation_row_same hN p hQ s hs w (good 0) (good (Fin.last (n + 2)))
  rw [maximal_window_coefficient (n := n + 1) hN p hQper s w (good 0) (good (Fin.last (n + 2)))] at hrow
  -- Kill interior bonds `0 < d < n + 1` using `shape.gap` (identical to `WindowRows.maximal_end_row`)
  have hsum_bonds (a b : Fin 3) :
      (∑ k : Fin (n + 2), (placed s w).response (placed (offset s k.val) ![axis a, axis b]) Q) =
        (placed s w).response (placed s ![axis a, axis b]) Q +
        (placed s w).response (placed (offset s (n + 1)) ![axis a, axis b]) Q := by
    have hne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
    rw [← Finset.sum_subset (Finset.subset_univ ({0, Fin.last (n + 1)} : Finset (Fin (n + 2))))]
    · simp [hne, Chain.offset_zero]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk0 : 0 < k.val := Nat.pos_of_ne_zero fun h => hk.1 (Fin.ext h)
      have hkl : k.val + 1 < n + 2 := by
        have hlt := k.isLt
        have hne_l : k.val ≠ n + 1 := fun h => hk.2 (Fin.ext h)
        omega
      exact interior_bond_zero (by omega) s w good k.castSucc hk0 hkl (axis a) (axis b)
        (axis_ne_I a) (axis_ne_I b) Q (fun u hu0 hul hgap => shape.gap u hu0 hul hgap)
  have htrim (a : Fin 3) : (∑ k : Fin (n + 3),
      (placed s w).response (placed (offset s k.val) ![axis a]) Q) =
      (placed s w).response (placed (offset s d.val) ![axis a]) Q := by
    refine Finset.sum_eq_single d (fun k _ ne => ?_) (by simp)
    rw [field_response, placed_at s w (by omega) k]
    by_cases hz : (w k).phase (axis a) - (axis a).phase (w k) = 0
    · rw [hz, zero_mul]
    let u := w.combine (placed k ![axis a])
    have keep (i : Fin (n + 3)) (hi : i ≠ k) : u i = w i := by
      change (w i).combine (placed k ![axis a] i) = w i
      rw [one_site_letters, ite_eq_right hi]; cases w i <;> rfl
    have nonI (i : Fin (n + 3)) : u i ≠ .I := by
      by_cases h : i = k
      · subst i; change (w k).combine (placed k ![axis a] k) ≠ .I
        rw [one_site_letters, ite_eq_left rfl]; exact field_input_nonidentity _ _ hz
      · rw [keep i h]; exact good i
    have z := wrong u (nonI _) (nonI _) (keep d ne.symm)
    rw [← placed_nested s k (![axis a] : PauliWord 1) (by omega) (by omega), placed_combine, z, mul_zero]
  simp only [hsum_bonds, htrim] at hrow
  have actual : placed s w = placedList s letters := placed_readList s letters len
  rw [actual] at hrow
  have hx := full x (by simp)
  have hy' := full y (by simp)
  have hl := full l (by simp)
  have hr := full r (by rw [eqright]; simp)
  have lgap (u : Pauli) (hu : u ≠ .I) : listCoeff Q s (u :: .I :: (tail ++ [y])) = 0 := by
    let lts := u :: .I :: (tail ++ [y])
    have llen : lts.length = n + 3 := by simp [lts, ltail, Nat.add_assoc]
    change (placedList s lts).coeff Q = 0
    rw [← placed_readList s lts llen]
    apply shape.gap (readList lts llen) hu
    · simpa [readList, lts, ← ltail] using hy'
    · exact ⟨1, rfl⟩
  have rgap (u : Pauli) (hu : u ≠ .I) : listCoeff Q s (x :: (head ++ [.I, u])) = 0 := by
    let lts := x :: (head ++ [.I, u])
    have llen : lts.length = n + 3 := by simp [lts, lhead, Nat.add_assoc]
    change (placedList s lts).coeff Q = 0
    rw [← placed_readList s lts llen]
    apply shape.gap (readList lts llen) hx
    · simpa [readList, lts, ← lhead] using hu
    · refine ⟨⟨n + 1, by omega⟩, ?_⟩
      simp [readList, lts, ← lhead]
  have left' (a b : Fin 3) : (placedList s letters).response (placed s ![axis a, axis b]) Q =
      if axis a = x then (l.phase (axis b) - (axis b).phase l) *
        listCoeff Q (offset s 1) (l.combine (axis b) :: (tail ++ [y])) else 0 :=
    trimmed_left_list Q s x l (axis a) (axis b) (tail ++ [y])
      (by simp [ltail]; omega) hx hl (axis_ne_I _) (axis_ne_I _) lgap
  have right' (a b : Fin 3) : (placedList s letters).response
      (placed (offset s (n + 1)) ![axis a, axis b]) Q =
      if axis b = y then (r.phase (axis a) - (axis a).phase r) *
        listCoeff Q s ((x :: head) ++ [r.combine (axis a)]) else 0 := by
    have e := trimmed_right_list Q s r y (axis a) (axis b) (x :: head)
      (by simp [lhead]; omega) hr hy' (axis_ne_I _) (axis_ne_I _) rgap
    have hshift : (x :: head).length = n + 1 := by simp [lhead]
    rw [hshift, ← eqright] at e; exact e
  have field' (a : Fin 3) : (placedList s letters).response (placed (offset s d.val) ![axis a]) Q =
      (mark.phase (axis a) - (axis a).phase mark) * listCoeff Q s (pre ++ mark.combine (axis a) :: post) := by
    have hl : letters = pre ++ mark :: post := eqmark
    have hdval : d.val = pre.length := rfl
    rw [hl, hdval]
    exact field_list_response Q s mark (axis a) pre post (by
      have hlen2 : (pre ++ mark :: post).length = n + 3 := hl ▸ len
      simp at hlen2; omega)
  simp only [left', right', field'] at hrow
  have hcsum : (∑ a, ∑ b, (p.J a b : ℂ) * bond (axis a) (axis b)) =
      ∑ a, ∑ b, B a b * bond (plane a) (plane b) := by
    have entry (a b) : (p.J a b : ℂ) = padPlane B a b := congrFun (congrFun ex a) b
    simp [entry, padPlane, Fin.sum_univ_three, Fin.sum_univ_two, axis, plane]
  have hcfld : (∑ a, (p.b a : ℂ) * field (axis a)) = (p.b 0 : ℂ) * field .X + (p.b 2 : ℂ) * field .Z := by
    simp [Fin.sum_univ_three, hy, axis]
  rw [← hcsum, ← hcfld]
  exact hrow

private lemma open_first_endpoint_row {N n : ℕ} (hN : 2 * (n + 3) ≤ N) (p : Parameters) (B : Block)
    (ex : p.J.map Complex.ofReal = padPlane B) (hy : p.b 1 = 0)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .openFree (n + 3) (hamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 3) ≤ N) (shape : TopShapeAt Q n s) :
    leftStub Q n s * (epsilon * B) = -((p.b 0 : ℂ) • (selectY * topBlock Q n s)) := by
  have probe (b : Fin 2) := open_canonical_marked_row hN p B ex hy hQ s hs shape .Z .Z .Z (plane b) .Z
    (zRun n) (zRun n) [] (zRun (n + 1) ++ [plane b]) (zRun_length _) (zRun_length _)
    (by simpa [List.append_assoc] using congrArg (fun m => Pauli.Z :: (m ++ [plane b]))
          ((zRun_cons n).symm.trans (zRun_snoc n)))
    (by simp [zRun_cons])
    (by intro c hc; have hb := plane_ne_I b; simp [zRun] at hc; aesop)
    (by simp [Allowed])
  ext a b
  have row := probe b
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero)
  fin_cases a <;> fin_cases b <;>
    simp [-mul_eq_zero, Fin.sum_univ_two, plane, Pauli.phase, Pauli.combine, leftStub, epsilon, selectY,
      topBlock, Matrix.mul_apply, Matrix.vecMul, dotProduct, zRun_cons] at row ⊢ <;>
      linear_combination row

private lemma open_last_endpoint_row {N n : ℕ} (hN : 2 * (n + 3) ≤ N) (p : Parameters) (B : Block)
    (ex : p.J.map Complex.ofReal = padPlane B) (hy : p.b 1 = 0)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .openFree (n + 3) (hamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 3) ≤ N) (shape : TopShapeAt Q n s) :
    (B * epsilon) * rightStub Q n (offset s 1) = (p.b 0 : ℂ) • (topBlock Q n s * selectY) := by
  have hrot (b : Pauli) : .Z :: (zRun n ++ [b]) = zRun n ++ [.Z, b] := by
    calc _ = (Pauli.Z :: zRun n) ++ [b] := rfl
      _ = (zRun n ++ [.Z]) ++ [b] := by rw [← zRun_cons, zRun_snoc]
      _ = _ := List.append_assoc _ _ _
  have probe (a : Fin 2) := open_canonical_marked_row hN p B ex hy hQ s hs shape (plane a) .Z .Z .Z .Z
    (zRun n) (zRun n) (plane a :: zRun (n + 1)) [] (zRun_length _) (zRun_length _)
    (congrArg (List.cons (plane a)) (hrot .Z))
    (by simp [zRun_cons])
    (by intro c hc; have ha := plane_ne_I a; simp [zRun] at hc; aesop)
    (by simp [Allowed, Nat.add_assoc])
  ext a b
  have row := probe a
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero)
  fin_cases a <;> fin_cases b <;>
    simp [-mul_eq_zero, Fin.sum_univ_two, plane, Pauli.phase, Pauli.combine, rightStub, epsilon, selectY,
      topBlock, Matrix.mul_apply, zRun_snoc] at row ⊢ <;>
      linear_combination -row

private lemma open_marked_interior_row {N i j : ℕ} (hN : 2 * (i + j + 3) ≤ N) (p : Parameters) (B : Block)
    (ex : p.J.map Complex.ofReal = padPlane B) (hy : p.b 1 = 0)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .openFree (i + j + 3) (hamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (i + j + 3) ≤ N) (shape : TopShapeAt Q (i + j) s) :
    (B * epsilon) * leftSource Q i j (offset s 1) - rightSource Q i j s * (epsilon * B) =
      (p.b 0 : ℂ) • topBlock Q (i + j) s := by
  let neighbor : ℕ → Pauli | 0 => .Y | _ + 1 => .Z
  let remL : ℕ → ℕ → List Pauli | 0, j => zRun j | t + 1, j => zRun t ++ .Y :: zRun j
  let remR : ℕ → ℕ → List Pauli | i, 0 => zRun i | i, t + 1 => zRun i ++ .Y :: zRun t
  have lsplit : neighbor i :: remL i j = zRun i ++ .Y :: zRun j := by cases i <;> rfl
  have rsplit : remR i j ++ [neighbor j] = zRun i ++ .Y :: zRun j := by
    cases j with
    | zero => rfl
    | succ j => simp [remR, neighbor, zRun_snoc j, List.append_assoc]
  have fullWord (a b : Fin 2) :
      plane a :: neighbor i :: (remL i j ++ [plane b]) =
        (plane a :: zRun i) ++ .Y :: (zRun j ++ [plane b]) := by
    simpa [List.append_assoc] using congrArg (fun m => plane a :: (m ++ [plane b])) lsplit
  have both (a b : Fin 2) :
      plane a :: neighbor i :: (remL i j ++ [plane b]) =
        (plane a :: remR i j) ++ [neighbor j, plane b] := by
    simpa [List.append_assoc] using congrArg (fun m => plane a :: (m ++ [plane b]))
      (lsplit.trans rsplit.symm)
  have llen : (remL i j).length = i + j := by cases i <;> simp [remL]; omega
  have rlen : (remR i j).length = i + j := by cases j <;> simp [remR]
  have probe (a b : Fin 2) := open_canonical_marked_row hN p B ex hy hQ s hs shape
    (plane a) (neighbor i) (neighbor j) (plane b) .Y (remL i j) (remR i j)
    (plane a :: zRun i) (zRun j ++ [plane b]) llen rlen (both a b) (fullWord a b)
    (by intro c hc; rw [fullWord] at hc; have ha := plane_ne_I a; have hb := plane_ne_I b; simp [zRun] at hc; aesop)
    (by simp [Allowed]; omega)
  have hrestore (a b : Fin 2) :
      listCoeff Q s ((plane a :: zRun i) ++ .Z :: (zRun j ++ [plane b])) = topBlock Q (i + j) s a b := by
    have join : zRun (i + j + 1) = zRun i ++ .Z :: zRun j := by
      rw [Nat.add_assoc, zRun, List.replicate_add, List.replicate_succ]; rfl
    simp [topBlock, join, List.append_assoc]
  have haxial (a b : Fin 2) :
      listCoeff Q s ((plane a :: zRun i) ++ .X :: (zRun j ++ [plane b])) = 0 := by
    let lts := (plane a :: zRun i) ++ Pauli.X :: (zRun j ++ [plane b])
    have len : lts.length = i + j + 3 := by simp [lts]; omega
    let w := readList lts len
    change (placedList s lts).coeff Q = 0
    rw [← placed_readList s lts len]
    refine shape w (plane_ne_I a) ?_ ⟨i + 1, by omega⟩ ?_
    · have e : w (Fin.last (i + j + 2)) = plane b := by
        simp [w, readList, lts, List.getElem_append_right, show i ≤ i + j + 1 by omega,
          show i + j + 1 - i = j + 1 by omega]
      rw [e]; exact plane_ne_I b
    · have e : w ⟨i + 1, by omega⟩ = .X := by simp [w, readList, lts]
      simp [e, Allowed]; omega
  have hslide (k : ℕ) : zRun k ++ [.Z] = .Z :: zRun k := (zRun_snoc k).symm.trans (zRun_cons k)
  ext a b
  have row := probe a b
  dsimp only at row
  simp only [Pauli.phase, Pauli.combine, hrestore, haxial, mul_zero, add_zero] at row
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero)
  cases i <;> cases j <;> fin_cases a <;> fin_cases b <;>
    simp [-mul_eq_zero, neighbor, remL, remR, leftSource, rightSource, leftStub, rightStub, midBlock,
      Fin.sum_univ_two, plane, Matrix.mul_apply, Matrix.vecMul, dotProduct, epsilon, zRun_cons,
      show zRun 0 = [] from rfl, hslide, List.append_assoc] at row ⊢ <;>
      linear_combination row

/-! ### Finite-horizon elimination at `s = 1` + bidirectional propagation to all `s` -/

private def epsUnit : Blockˣ where
  val := epsilon
  inv := -epsilon
  val_inv := by ext a b; fin_cases a <;> fin_cases b <;> norm_num [epsilon, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext a b; fin_cases a <;> fin_cases b <;> norm_num [epsilon, Matrix.mul_apply, Fin.sum_univ_two]

private lemma cancel_projected_local {P S C : Block} (n : ℕ) (hP : P * P = P) (hS : S * S = S)
    (row : ((n : ℂ) + 1) • C + P * C + C * S = 0) : C = 0 := by
  have bothRow := congrArg (fun M : Block => P * M * S) row
  have leftRow := congrArg (fun M : Block => P * M) row
  have rightRow := congrArg (fun M : Block => M * S) row
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_zero,
    zero_mul, ← Matrix.mul_assoc, hP] at bothRow leftRow rightRow
  have twice : P * C * S * S = P * C * S := by rw [Matrix.mul_assoc (P * C), hS]
  rw [twice] at bothRow
  have both : P * C * S = 0 := by
    have r : ((n : ℂ) + 3) • (P * C * S) = 0 := by convert bothRow using 1; module
    exact (smul_eq_zero.mp r).resolve_left (by exact_mod_cast Nat.succ_ne_zero (n + 2))
  rw [both, add_zero] at leftRow
  have left : P * C = 0 := by
    have r : ((n : ℂ) + 2) • (P * C) = 0 := by convert leftRow using 1; module
    exact (smul_eq_zero.mp r).resolve_left (by exact_mod_cast Nat.succ_ne_zero (n + 1))
  rw [both, add_zero, Matrix.mul_assoc C S S, hS] at rightRow
  have right : C * S = 0 := by
    have r : ((n : ℂ) + 2) • (C * S) = 0 := by convert rightRow using 1; module
    exact (smul_eq_zero.mp r).resolve_left (by exact_mod_cast Nat.succ_ne_zero (n + 1))
  rw [left, right, add_zero, add_zero] at row
  exact (smul_eq_zero.mp row).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

private lemma open_topBlock_one_zero {N n : ℕ} (hN : 3 * (n + 4) + 2 ≤ N) (p : Parameters) (B : Blockˣ)
    (ex : p.J.map Complex.ofReal = padPlane B) (hy : p.b 1 = 0) (hx : p.b 0 ≠ 0)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .openFree (n + 3) (hamiltonian .openFree p N) Q) :
    topBlock Q n ⟨2, by omega⟩ = 0 := by
  let L : Blockˣ := B * epsUnit
  let R : Blockˣ := epsUnit * B
  let C (k : ℕ) : Block := if hk : k < N then topBlock Q n ⟨k, hk⟩ else 0
  let corr (t k : ℕ) : Block :=
    if hk : k < N then
      if t = 0 then leftStub Q n ⟨k, hk⟩
      else if t = n + 1 then rightStub Q n ⟨k, hk⟩
      else midBlock Q (t - 1) (n - t) ⟨k, hk⟩
    else 0
  let P := transport L L selectY
  let S := transport R⁻¹ R⁻¹ selectY
  have hY : selectY * selectY = selectY := by
    ext a b; fin_cases a <;> fin_cases b <;> norm_num [selectY, Matrix.mul_apply, Fin.sum_univ_two]
  have hmul (A D : Block) : transport L R (A * D) = transport L L A * transport L R D := by
    simp [transport, Matrix.mul_assoc]
  have hmulLL (A D : Block) : transport L L (A * D) = transport L L A * transport L L D := by
    simp [transport, Matrix.mul_assoc]
  have htr_idem (m : ℕ) : (transport L L)^[m] P * (transport L L)^[m] P = (transport L L)^[m] P := by
    have hP0 : P * P = P := by unfold P; rw [← hmulLL, hY]
    induction m with
    | zero => simpa using hP0
    | succ m ih => rw [Function.iterate_succ_apply', ← hmulLL, ih]
  have hS0 : S * S = S := by
    have hmulRR (A D : Block) : transport R⁻¹ R⁻¹ (A * D) = transport R⁻¹ R⁻¹ A * transport R⁻¹ R⁻¹ D := by
      simp [transport, Matrix.mul_assoc]
    unfold S; rw [← hmulRR, hY]
  -- Valid range: `1 ≤ k ≤ n + 3`
  have hshape (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n + 3) : TopShapeAt Q n ⟨k, by omega⟩ :=
    open_topShapeAt (by omega) p B ex hQ ⟨k, by omega⟩ hk1 (by dsimp; omega)
  have hmove (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n + 3) : transport L R (C (k + 1)) = C k := by
    have hm := open_top_move (by omega) p B ex hQ ⟨k, by omega⟩ hk1 (by dsimp; omega)
    have hoff : offset (⟨k, by omega⟩ : Fin N) 1 = ⟨k + 1, by omega⟩ := by
      ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : k + 1 < N)]
    rw [hoff] at hm
    simp only [C, show k + 1 < N by omega, show k < N by omega, dite_true, transport]
    change (↑B * epsilon) * topBlock Q n ⟨k + 1, by omega⟩ * (↑R⁻¹) = _
    rw [hm]
    have hRR : (epsilon * (B : Block)) * (↑R⁻¹) = 1 := by
      change (R : Block) * (↑R⁻¹) = 1; exact Units.mul_inv R
    rw [Matrix.mul_assoc, hRR, Matrix.mul_one]
  have hslot (t : ℕ) (ht : t ≤ n) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n + 3) :
      (L : Block) * corr t (k + 1) - corr (t + 1) k * (R : Block) = (p.b 0 : ℂ) • C k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hm := open_marked_interior_row (i := t) (j := j) (by omega) p B ex hy hQ
      ⟨k, by omega⟩ (by dsimp; omega) (hshape k hk1 hk2)
    have hoff : offset (⟨k, by omega⟩ : Fin N) 1 = ⟨k + 1, by omega⟩ := by
      ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : k + 1 < N)]
    rw [hoff] at hm
    have hL_eq : corr t (k + 1) = leftSource Q t j ⟨k + 1, by omega⟩ := by
      simp only [corr, show k + 1 < N by omega, dite_true]
      cases t with
      | zero => simp [leftSource]
      | succ t => simp [leftSource, show t ≠ t + 1 + j by omega]
    have hR_eq : corr (t + 1) k = rightSource Q t j ⟨k, by omega⟩ := by
      simp only [corr, show k < N by omega, dite_true]
      cases j with
      | zero => simp [rightSource]
      | succ j => simp [rightSource, show t + (j + 1) - (t + 1) = j by omega]
    rw [hL_eq, hR_eq]
    simp only [C, show k < N by omega, dite_true]
    change ((B : Block) * epsilon) * leftSource Q t j ⟨k + 1, by omega⟩ -
      rightSource Q t j ⟨k, by omega⟩ * (epsilon * (B : Block)) = _
    exact hm
  have hfront (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n + 2) :
      (L : Block) * corr 0 (k + 1) = -((p.b 0 : ℂ) • (P * C k)) := by
    have hleft := open_first_endpoint_row (by omega) p B ex hy hQ ⟨k + 1, by omega⟩
      (by dsimp; omega) (hshape (k + 1) (by omega) (by omega))
    have hc0 : corr 0 (k + 1) = leftStub Q n ⟨k + 1, by omega⟩ := by
      simp [corr, show k + 1 < N by omega]
    rw [hc0]
    calc
      (L : Block) * leftStub Q n ⟨k + 1, by omega⟩
          = (L : Block) * (leftStub Q n ⟨k + 1, by omega⟩ * (R : Block)) * (↑R⁻¹) := by
              simp [Matrix.mul_assoc]
      _ = -((p.b 0 : ℂ) • transport L R (selectY * C (k + 1))) := by
              change (L : Block) * (leftStub Q n ⟨k + 1, by omega⟩ * (epsilon * (B : Block))) * (↑R⁻¹) = _
              rw [hleft]
              simp [transport, C, show k + 1 < N by omega]
      _ = -((p.b 0 : ℂ) • (P * C k)) := by
              rw [hmul, hmove k hk1 (by omega)]
  have hback : corr (n + 1) 2 * (R : Block) = (p.b 0 : ℂ) • (C 2 * S) := by
    have hright := open_last_endpoint_row (by omega) p B ex hy hQ ⟨1, by omega⟩
      (by dsimp; omega) (hshape 1 le_rfl (by omega))
    have hoff : offset (⟨1, by omega⟩ : Fin N) 1 = ⟨2, by omega⟩ := by
      ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : 2 < N)]
    rw [hoff] at hright
    have hcn : corr (n + 1) 2 = rightStub Q n ⟨2, by omega⟩ := by
      simp [corr, show 2 < N by omega]
    rw [hcn]
    have hm1 := open_top_move (by omega) p B ex hQ ⟨1, by omega⟩ le_rfl (by dsimp; omega)
    rw [hoff] at hm1
    calc
      rightStub Q n ⟨2, by omega⟩ * (R : Block)
          = (↑L⁻¹) * ((L : Block) * rightStub Q n ⟨2, by omega⟩) * (R : Block) := by
              simp [← Matrix.mul_assoc]
      _ = (p.b 0 : ℂ) • ((↑L⁻¹) * ((C 1 * (R : Block)) * (↑R⁻¹) * selectY) * (R : Block)) := by
              change (↑L⁻¹) * (((B : Block) * epsilon) * rightStub Q n ⟨2, by omega⟩) * (R : Block) = _
              rw [hright]
              simp [C, show 1 < N by omega, Matrix.mul_assoc]
      _ = (p.b 0 : ℂ) • (C 2 * S) := by
              have hm1' : C 1 * (R : Block) = (L : Block) * C 2 := by
                simpa [C, L, R, epsUnit, show 1 < N by omega, show 2 < N by omega] using hm1.symm
              rw [hm1']
              simp [S, transport, ← Matrix.mul_assoc]
  -- Forward induction: `corr (t + 1) k * R = -((p.b 0) • ((transport L L)^[t] P * C k + (t + 1) • C k))`
  -- for all `t ≤ n` and `k` with `1 ≤ k` and `k + t ≤ n + 2`!
  have hind : ∀ t ≤ n, ∀ k, 1 ≤ k → k + t ≤ n + 2 →
      corr (t + 1) k * (R : Block) =
        -((p.b 0 : ℂ) • (((transport L L)^[t] P) * C k + ((t : ℂ) + 1) • C k)) := by
    intro t
    induction t with
    | zero =>
      intro _ k hk1 hk2
      have e := hslot 0 (Nat.zero_le n) k hk1 (by omega)
      rw [hfront k hk1 (by omega)] at e
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_add, one_smul]
      rw [smul_add]
      linear_combination (norm := abel) -e
    | succ t ih =>
      intro ht k hk1 hk2
      have e := hslot (t + 1) ht k hk1 (by omega)
      have prev := ih (by omega) (k + 1) (by omega) (by omega)
      have h1 : corr (t + 1 + 1) k * (R : Block) =
          transport L R (corr (t + 1) (k + 1) * (R : Block)) - (p.b 0 : ℂ) • C k := by
        simp only [transport, Matrix.mul_assoc, Units.mul_inv, mul_one]
        linear_combination (norm := abel) -e
      rw [h1, prev]
      simp only [transport, mul_neg, neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      have ht' := hmul ((transport L L)^[t] P) (C (k + 1))
      rw [hmove k hk1 (by omega)] at ht'
      rw [Function.iterate_succ_apply']
      have hmc := hmove k hk1 (by omega)
      change -((p.b 0 : ℂ) • (transport L R (((transport L L)^[t] P) * C (k + 1)) +
        ((t : ℂ) + 1) • transport L R (C (k + 1)))) - (p.b 0 : ℂ) • C k = _
      rw [ht', hmc, Nat.cast_add, Nat.cast_one]
      module
  have hfinal := hind n le_rfl 2 (by omega) (by omega)
  rw [hback] at hfinal
  have hcomb : (p.b 0 : ℂ) • (((n : ℂ) + 1) • C 2 + (transport L L)^[n] P * C 2 + C 2 * S) = 0 := by
    rw [smul_add, smul_add, hfinal, smul_add]
    abel
  have hC2 := cancel_projected_local n (htr_idem n) hS0
    ((smul_eq_zero.mp hcomb).resolve_left (Complex.ofReal_ne_zero.mpr hx))
  simpa [C, show 2 < N by omega] using hC2

private lemma padPlane_left_cancel (B : Blockˣ) (M : Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∀ x : Pauli, padPlane B * crossTable x * M = 0) : M = 0 := by
  have h1 (x : Pauli) : padPlane 1 * crossTable x * M = 0 := by
    have hmul : padPlane (↑B⁻¹ : Block) * padPlane B = padPlane 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [padPlane, Matrix.mul_apply, Fin.sum_univ_three]
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun (Units.inv_mul B) 0) 0
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun (Units.inv_mul B) 0) 1
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun (Units.inv_mul B) 1) 0
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun (Units.inv_mul B) 1) 1
    calc
      padPlane 1 * crossTable x * M = padPlane (↑B⁻¹ : Block) * (padPlane B * crossTable x * M) := by
        simp only [← hmul, Matrix.mul_assoc]
      _ = 0 := by rw [h x, Matrix.mul_zero]
  ext i j
  fin_cases i
  · have := congrFun (congrFun (h1 .Z) 1) j
    simpa [padPlane, crossTable, Matrix.mul_apply, Fin.sum_univ_three] using this
  · have := congrFun (congrFun (h1 .Z) 0) j
    simpa [padPlane, crossTable, Matrix.mul_apply, Fin.sum_univ_three] using this
  · have := congrFun (congrFun (h1 .X) 1) j
    simpa [padPlane, crossTable, Matrix.mul_apply, Fin.sum_univ_three] using this

private lemma padPlane_right_cancel (B : Blockˣ) (M : Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∀ y : Pauli, M * crossTable y * padPlane B = 0) : M = 0 := by
  have h1 (y : Pauli) : M * crossTable y * padPlane 1 = 0 := by
    have hmul : padPlane B * padPlane (↑B⁻¹ : Block) = padPlane 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [padPlane, Matrix.mul_apply, Fin.sum_univ_three]
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun (Units.mul_inv B) 0) 0
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun (Units.mul_inv B) 0) 1
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun (Units.mul_inv B) 1) 0
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun (Units.mul_inv B) 1) 1
    calc
      M * crossTable y * padPlane 1 = (M * crossTable y * padPlane B) * padPlane (↑B⁻¹ : Block) := by
        rw [← hmul, ← Matrix.mul_assoc]
      _ = 0 := by rw [h y, Matrix.zero_mul]
  ext i j
  fin_cases j
  · have := congrFun (congrFun (h1 .Z) i) 1
    simpa [padPlane, crossTable, Matrix.mul_apply, Fin.sum_univ_three] using this
  · have := congrFun (congrFun (h1 .Z) i) 0
    simpa [padPlane, crossTable, Matrix.mul_apply, Fin.sum_univ_three] using this
  · have := congrFun (congrFun (h1 .X) i) 1
    simpa [padPlane, crossTable, Matrix.mul_apply, Fin.sum_univ_three] using this

private lemma open_canonical_drop {N n : ℕ} (hN : 3 * (n + 4) + 2 ≤ N) (p : Parameters) (B : Blockˣ)
    (ex : p.J.map Complex.ofReal = padPlane B) (hy : p.b 1 = 0) (hx : p.b 0 ≠ 0)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .openFree (n + 3) (hamiltonian .openFree p N) Q) :
    Q ∈ Chain.rangeLE (Fin 2) .openFree N (n + 2) := by
  -- Step 1: all 9 entries of `endpointTable Q ⟨2, _⟩ m` vanish for every `m.length = n + 1`!
  have h2_zero (m : List Pauli) (hm : m.length = n + 1) :
      endpointTable Q ⟨2, by omega⟩ m = 0 := by
    have hshape := open_topShapeAt (by omega) p B ex hQ ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have htop := open_topBlock_one_zero hN p B ex hy hx hQ
    ext a b
    change listCoeff Q ⟨2, by omega⟩ (axis a :: (m ++ [axis b])) = 0
    let lts := axis a :: (m ++ [axis b])
    have llen : lts.length = n + 3 := by simp [lts, hm]
    let u := readList lts llen
    change (placedList ⟨2, by omega⟩ lts).coeff Q = 0
    rw [← placed_readList ⟨2, by omega⟩ lts llen]
    have hu0 : u 0 ≠ .I := by simpa [u, readList, lts] using axis_ne_I a
    have hul : u (Fin.last (n + 2)) ≠ .I := by
      have : u (Fin.last (n + 2)) = axis b := by simp [u, readList, lts, ← hm]
      rw [this]; exact axis_ne_I b
    by_cases bad : ∃ i : Fin (n + 3), ¬ Allowed (n + 3) i.val (u i)
    · obtain ⟨i, hi⟩ := bad; exact hshape u hu0 hul i hi
    · push Not at bad
      have allowedPlane {x : Pauli} (h : x = .X ∨ x = .Y) : ∃ i : Fin 2, x = plane i := by
        rcases h with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      obtain ⟨pa, hpa⟩ := allowedPlane (show u 0 = .X ∨ u 0 = .Y by simpa [Allowed] using bad 0)
      obtain ⟨pb, hpb⟩ := allowedPlane (show u (Fin.last (n + 2)) = .X ∨ u (Fin.last (n + 2)) = .Y by
        simpa [Allowed] using bad (Fin.last (n + 2)))
      have hm_z : m = zRun (n + 1) := by
        apply List.eq_replicate_iff.mpr
        refine ⟨hm, fun c hc => ?_⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
        have hk' : k + 1 < n + 3 := by omega
        have huk : u ⟨k + 1, hk'⟩ = m[k] := by
          simp [u, readList, lts, List.getElem_append_left (by omega : k < m.length)]
        have hall := bad ⟨k + 1, hk'⟩
        have hin : ¬ (k + 1 = 0 ∨ k + 1 + 1 = n + 3) := by omega
        simpa only [Allowed, ite_eq_right hin, huk] using hall
      have ha_eq : axis a = plane pa := by simpa [u, readList, lts] using hpa
      have hb_eq : axis b = plane pb := by
        have : u (Fin.last (n + 2)) = axis b := by simp [u, readList, lts, ← hm]
        exact this.symm.trans hpb
      rw [placed_readList ⟨2, by omega⟩ lts llen]
      have hgoal : (placedList ⟨2, by omega⟩ (axis a :: (m ++ [axis b]))).coeff Q =
          (placedList ⟨2, by omega⟩ (plane pa :: (zRun (n + 1) ++ [plane pb]))).coeff Q := by
        have hl : axis a :: (m ++ [axis b]) = plane pa :: (zRun (n + 1) ++ [plane pb]) := by
          rw [ha_eq, hb_eq, hm_z]
        exact congrArg (fun l => (placedList ⟨2, by omega⟩ l).coeff Q) hl
      rw [hgoal]
      exact congrFun (congrFun htop pa) pb
  -- Step 2: propagate rightward from `2` to `N - (n + 3)` and leftward `2 → 1 → 0`
  have hraw (r : Fin N) (hr : r.val + (n + 4) ≤ N) (x y : Pauli) (mid : List Pauli) (hmid : mid.length = n) :
      padPlane B * crossTable x * endpointTable Q (offset r 1) (mid ++ [y]) =
        endpointTable Q r (x :: mid) * crossTable y * padPlane B := by
    simpa only [couplings, ex] using open_extension_rows (by omega) p hQ r hr x y mid hmid
  have hright_prop : ∀ k (hk : k + (n + 3) ≤ N), 2 ≤ k →
      ∀ m : List Pauli, m.length = n + 1 → endpointTable Q ⟨k, by omega⟩ m = 0 := by
    intro k
    induction k with
    | zero => intro _ h2; omega
    | succ k ih =>
      intro hk h2 m hm
      by_cases hk2 : k + 1 = 2
      · have hfin : (⟨k + 1, by omega⟩ : Fin N) = ⟨2, by omega⟩ := Fin.ext hk2
        rw [hfin]; exact h2_zero m hm
      · have hne : m ≠ [] := by intro h; simp [h] at hm
        obtain ⟨mid, y, hmy⟩ : ∃ mid y, m = mid ++ [y] :=
          ⟨m.dropLast, m.getLast hne, (List.dropLast_append_getLast hne).symm⟩
        subst hmy
        apply padPlane_left_cancel B
        intro x
        have hoff : offset (⟨k, by omega⟩ : Fin N) 1 = ⟨k + 1, by omega⟩ := by
          ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : k + 1 < N)]
        rw [← hoff, hraw ⟨k, by omega⟩ (by dsimp; omega) x y mid (by simp at hm; omega),
          ih (by omega) (by omega) (x :: mid) (by simp at hm ⊢; omega), Matrix.zero_mul, Matrix.zero_mul]
  have h1_zero (m : List Pauli) (hm : m.length = n + 1) : endpointTable Q ⟨1, by omega⟩ m = 0 := by
    cases m with
    | nil => simp at hm
    | cons x mid =>
      apply padPlane_right_cancel B
      intro y
      have hoff : offset (⟨1, by omega⟩ : Fin N) 1 = ⟨2, by omega⟩ := by
        ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : 2 < N)]
      rw [← hraw ⟨1, by omega⟩ (by dsimp; omega) x y mid (by simpa using hm), hoff,
        h2_zero (mid ++ [y]) (by simp at hm ⊢; omega), Matrix.mul_zero]
  have h0_zero (m : List Pauli) (hm : m.length = n + 1) : endpointTable Q ⟨0, by omega⟩ m = 0 := by
    cases m with
    | nil => simp at hm
    | cons x mid =>
      apply padPlane_right_cancel B
      intro y
      have hoff : offset (⟨0, by omega⟩ : Fin N) 1 = ⟨1, by omega⟩ := by
        ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : 1 < N)]
      rw [← hraw ⟨0, by omega⟩ (by dsimp; omega) x y mid (by simpa using hm), hoff,
        h1_zero (mid ++ [y]) (by simp at hm ⊢; omega), Matrix.mul_zero]
  -- Step 3: reconstruct `Q` in the Pauli basis and show every nonzero term lies in open range `n + 2`!
  let OpenWithin (w : PauliWord N) (k : ℕ) : Prop :=
    (∀ i, w i = .I) ∨ ∃ s : Fin N, s.val + k ≤ N ∧ ∀ i, w i ≠ .I → ∃ d < k, i = offset s d
  have hmem_open (w : PauliWord N) (hw : OpenWithin w (n + 2)) :
      w.matrix ∈ Chain.rangeLE (Fin 2) .openFree N (n + 2) := by
    rcases hw with hid | ⟨s, hsN, inside⟩
    · rw [show w = fun _ => .I from funext hid, PauliWord.identity_matrix]
      exact Chain.one_mem_rangeLE
    · let v : PauliWord (n + 2) := fun d => w (offset s d.val)
      have hemb : Op.embed (shift s (by omega : n + 2 ≤ N)) v.matrix = w.matrix := by
        refine PauliWord.embed_matrix _ v w (fun d => rfl) (fun i hi => ?_)
        by_contra hne
        obtain ⟨d, hd, ed⟩ := inside i hne
        exact hi ⟨⟨d, hd⟩, ed.symm⟩
      rw [← hemb]
      exact Chain.embed_shift_mem_rangeLE (by omega) le_rfl (by simp [Boundary.starts, hsN]) v.matrix
  have hcoeff_open3 (w : PauliWord N) (hnot : ¬ OpenWithin w (n + 3)) : w.coeff Q = 0 := by
    have hgen : ∀ X ∈ Chain.rangeLE (Fin 2) .openFree N (n + 3), w.coeff X = 0 := by
      intro X hX
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by rw [PauliWord.coeff_add, ha, hb, add_zero])
        (fun c _ _ ha => by rw [PauliWord.coeff_smul, ha, mul_zero]) hX
      rintro _ (rfl | ⟨m, hmN, hm, j, hj, A, rfl⟩)
      · rw [← PauliWord.identity_matrix, PauliWord.coeff_matrix]
        have hne : w ≠ fun _ => .I := fun h => hnot (Or.inl fun i => congrFun h i)
        simp [hne]
      have hjm : j.val + m ≤ N := by simpa [Boundary.starts] using hj
      have hsub : ∃ s : Fin N, s.val + (n + 3) ≤ N ∧
          ∀ a : Fin m, ∃ d < n + 3, shift j (by omega : m ≤ N) a = offset s d := by
        let s0 := min j.val (N - (n + 3))
        refine ⟨⟨s0, by omega⟩, by dsimp [s0]; omega, fun a => ?_⟩
        refine ⟨j.val + a.val - s0, by dsimp [s0]; omega, ?_⟩
        ext
        simp only [shift, Function.Embedding.coeFn_mk, Chain.offset,
          Nat.mod_eq_of_lt (by omega : j.val + a.val < N),
          Nat.mod_eq_of_lt (by dsimp [s0]; omega : s0 + (j.val + a.val - s0) < N)]
        dsimp [s0]; omega
      obtain ⟨s, hsN, hfit⟩ := hsub
      have hout : ∃ i, w i ≠ .I ∧ i ∉ Set.range (shift j (by omega : m ≤ N)) := by
        by_contra hall
        push Not at hall
        apply hnot
        refine Or.inr ⟨s, hsN, fun i hi => ?_⟩
        obtain ⟨a, ha⟩ := hall i hi
        obtain ⟨d, hd, hda⟩ := hfit a
        exact ⟨d, hd, ha.symm.trans hda⟩
      have hA_mem : A ∈ Chain.rangeLE (Fin 2) .periodic m m := by
        cases m with
        | zero =>
          have hA1 : A = A (fun x => x.elim0) (fun x => x.elim0) • (1 : Op (Fin 2) (Fin 0)) := by
            ext x y; simp [Subsingleton.elim x (fun z => z.elim0), Subsingleton.elim y (fun z => z.elim0)]
          rw [hA1]; exact Submodule.smul_mem _ _ Chain.one_mem_rangeLE
        | succ m' =>
          have hid : Op.embed (shift (0 : Fin (m' + 1)) le_rfl) A = A := by
            have hsh : shift (0 : Fin (m' + 1)) le_rfl = Function.Embedding.refl _ := by
              ext a; simp [shift, Chain.offset, Nat.mod_eq_of_lt a.isLt]
            rw [hsh]; ext x y; simp [Op.embed_apply, Function.comp_def]
          rw [← hid]
          exact Chain.embed_shift_mem_rangeLE le_rfl le_rfl (Finset.mem_univ 0) A
      rw [← PauliWord.reconstruct hA_mem, Op.embed_sum, PauliWord.coeff_sum]
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [Op.embed_smul, PauliWord.coeff_smul]
      let u : PauliWord N := fun i =>
        if h : ∃ a : Fin m, shift j (by omega : m ≤ N) a = i then v h.choose else .I
      have hu : Op.embed (shift j (by omega : m ≤ N)) v.matrix = u.matrix := by
        refine PauliWord.embed_matrix _ v u (fun a => ?_) (fun i hi => ?_)
        · have hex : ∃ b : Fin m, shift j (by omega : m ≤ N) b = shift j (by omega : m ≤ N) a := ⟨a, rfl⟩
          have heq := (shift j (by omega : m ≤ N)).injective hex.choose_spec
          simp only [u, hex, dite_true, heq]
        · have hno : ¬ ∃ b : Fin m, shift j (by omega : m ≤ N) b = i := fun ⟨b, hb⟩ => hi ⟨b, hb⟩
          simp only [u, hno, dite_false]
      rw [hu, PauliWord.coeff_matrix]
      obtain ⟨i, hwi, hiout⟩ := hout
      have hne : w ≠ u := by
        intro heq
        have hno : ¬ ∃ b : Fin m, shift j (by omega : m ≤ N) b = i := fun ⟨b, hb⟩ => hiout ⟨b, hb⟩
        have hui : u i = .I := by simp only [u, hno, dite_false]
        exact hwi ((congrFun heq i).trans hui)
      simp [hne]
    exact hgen Q hQ.1
  rw [← PauliWord.reconstruct hQ.1]
  refine Submodule.sum_mem _ fun w _ => ?_
  by_cases hw2 : OpenWithin w (n + 2)
  · exact Submodule.smul_mem _ _ (hmem_open w hw2)
  · suffices hz : w.coeff Q = 0 by rw [hz, zero_smul]; exact Submodule.zero_mem _
    by_cases hw3 : OpenWithin w (n + 3)
    · rcases hw3 with hid | ⟨s, hsN, inside⟩
      · exact (hw2 (Or.inl hid)).elim
      · have hws : w s ≠ .I := by
          intro hI
          apply hw2
          refine Or.inr ⟨⟨s.val + 1, by omega⟩, by dsimp; omega, fun i hi => ?_⟩
          obtain ⟨d, hd, ed⟩ := inside i hi
          have hd0 : d ≠ 0 := by
            intro h0; subst h0; rw [Chain.offset_zero] at ed; exact hi (ed ▸ hI)
          refine ⟨d - 1, by omega, ?_⟩
          rw [ed]; ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + d < N),
            Nat.mod_eq_of_lt (by omega : s.val + 1 + (d - 1) < N)]; omega
        have hwe : w ⟨s.val + (n + 2), by omega⟩ ≠ .I := by
          intro hI
          apply hw2
          refine Or.inr ⟨s, by omega, fun i hi => ?_⟩
          obtain ⟨d, hd, ed⟩ := inside i hi
          have hdl : d ≠ n + 2 := by
            intro hl; subst hl
            have heq : offset s (n + 2) = ⟨s.val + (n + 2), by omega⟩ := by
              ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + (n + 2) < N)]
            exact hi (ed ▸ heq ▸ hI)
          exact ⟨d, by omega, ed⟩
        have hax (x : Pauli) (hx : x ≠ .I) : ∃ i : Fin 3, x = axis i := by
          cases x
          · exact (hx rfl).elim
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        obtain ⟨a, ha⟩ := hax _ hws
        obtain ⟨b, hb⟩ := hax _ hwe
        let f : PauliWord (n + 3) := fun k => w (offset s k.val)
        let m : List Pauli := List.ofFn (fun d : Fin (n + 1) => f d.succ.castSucc)
        have hm : m.length = n + 1 := by simp [m]
        have hf0 : f 0 = axis a := by simpa [f, Chain.offset_zero] using ha
        have hfl : f (Fin.last (n + 2)) = axis b := by
          have hoff : offset s (n + 2) = ⟨s.val + (n + 2), by omega⟩ := by
            ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + (n + 2) < N)]
          simpa [f, hoff] using hb
        have hlist : List.ofFn f = axis a :: (m ++ [axis b]) := by
          rw [List.ofFn_succ', List.ofFn_succ, List.concat_eq_append, Fin.castSucc_zero, hf0, hfl]; rfl
        have hw_eq : w = placedList s (axis a :: (m ++ [axis b])) := by
          have hlen : (List.ofFn f).length = n + 3 := List.length_ofFn
          have hread : readList (List.ofFn f) hlen = f := by
            funext k; simp only [readList, Fin.getElem_fin, List.getElem_ofFn]
          rw [← hlist, ← placed_readList s (List.ofFn f) hlen, hread]
          funext i
          by_cases hmem : (i - s).val < n + 3
          · have he : i = offset s (i - s).val := (offset_relative s i).symm
            conv_rhs => rw [he]
            rw [placed_at s f (by omega) ⟨(i - s).val, hmem⟩]
            exact congrArg w he
          · rw [placed_outside s f i (by omega)]
            by_contra hne
            obtain ⟨d, hd, ed⟩ := inside i hne
            have hrel : (i - s).val = d := by
              rw [ed, relative_offset]; exact Nat.mod_eq_of_lt (by omega)
            omega
        rw [hw_eq]
        change endpointTable Q s m a b = 0
        have hs_zero : endpointTable Q s m = 0 := by
          by_cases h0 : s.val = 0
          · have hs0 : s = ⟨0, by omega⟩ := Fin.ext h0; rw [hs0]; exact h0_zero m hm
          · by_cases h1 : s.val = 1
            · have hs1 : s = ⟨1, by omega⟩ := Fin.ext h1; rw [hs1]; exact h1_zero m hm
            · exact hright_prop s.val hsN (by omega) m hm
        rw [hs_zero]; rfl
    · exact hcoeff_open3 w hw3

/-! ### Frame reduction, interaction range, and main theorems -/

private lemma open_interactionRange_planar {p : Parameters} (hpos : 0 < p.J.rank) :
    Lean4QIntegrability.NoHigherLocalCharges.IsInteractionRange
      (SpinHalfNearestNeighbor.openFree.family p) 2 := by
  refine ⟨⟨0, fun N _ _ => hamiltonian_mem_rangeLE .openFree p N⟩, ?_⟩
  rintro t ⟨M, ht⟩
  by_contra hlt
  let N := max M 3
  have hN : N ∈ (SpinHalfNearestNeighbor.openFree.family p).sizes := by change 1 ≤ max M 3; omega
  have hmem1 : hamiltonian .openFree p N ∈ Chain.rangeLE (Fin 2) .openFree N 1 :=
    Chain.rangeLE_mono (by omega : t ≤ 1) (ht N hN (le_max_left M 3))
  obtain ⟨a, b, hab⟩ := rank_pos_iff_entry.mp hpos
  let w : PauliWord N := fun i =>
    if i.val = 0 then axis a else if i.val = 1 then axis b else .I
  have hnot1 : ¬ w.Within 1 := by
    rintro (hid | ⟨s, inside⟩)
    · exact axis_ne_I a (by simpa [w] using hid ⟨0, by omega⟩)
    · obtain ⟨d0, hd0, e0⟩ := inside ⟨0, by omega⟩ (by simpa [w] using axis_ne_I a)
      obtain ⟨d1, hd1, e1⟩ := inside ⟨1, by omega⟩ (by simpa [w] using axis_ne_I b)
      have : d0 = d1 := by omega
      have h01 : (⟨0, by omega⟩ : Fin N) = ⟨1, by omega⟩ := by rw [e0, this, ← e1]
      have := congrArg Fin.val h01; dsimp at this; omega
  have hw0 := PauliWord.coeff_eq_zero_of_not_within hmem1 w hnot1
  have hham : hamiltonian .openFree p N =
      (∑ j ∈ Boundary.openFree.starts N 2, Op.embed (shift j (by omega : 2 ≤ N)) (bondDensity p)) +
      (∑ α : Fin 3, (p.b α : ℂ) • ∑ j : Fin N, Op.site (axis α).matrix j) := by
    unfold hamiltonian Chain.translationSum; rw [dite_eq_left (by omega : 2 ≤ N)]
  rw [hham, PauliWord.coeff_add] at hw0
  have hfield0 : w.coeff (∑ α : Fin 3, (p.b α : ℂ) • ∑ j : Fin N, Op.site (axis α).matrix j) = 0 := by
    have hfm : (∑ α : Fin 3, (p.b α : ℂ) • ∑ j : Fin N, Op.site (axis α).matrix j) ∈
        Chain.rangeLE (Fin 2) .openFree N 1 := by
      refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => ?_)
      have hj : j ∈ Boundary.openFree.starts N 1 := by simp [Boundary.starts]
      have hsite : Op.site (axis α).matrix j = Op.embed (shift j (by omega : 1 ≤ N)) (Op.site (axis α).matrix (0 : Fin 1)) := by
        ext s t
        simp only [Op.embed_apply, Op.site, Op.tensor_apply, Fin.prod_univ_one, Function.comp_apply]
        have h0 : shift j (by omega : 1 ≤ N) 0 = j := by
          ext; simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt j.isLt]
        rw [h0]
        by_cases hall : ∀ i : Fin N, i ≠ j → s i = t i
        · have hc : ∀ i : Fin N, (∀ c : Fin 1, shift j (by omega : 1 ≤ N) c ≠ i) → s i = t i :=
            fun i hi => hall i (fun h => hi 0 (h0.trans h.symm))
          rw [ite_eq_left hc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
          have hp : ∏ i ∈ Finset.univ.erase j,
              Function.update (fun _ : Fin N => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j (axis α).matrix i (s i) (t i) = 1 :=
            Finset.prod_eq_one fun i hi => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
                hall i (Finset.ne_of_mem_erase hi), Matrix.one_apply_eq]
          rw [hp, mul_one]; rfl
        · push Not at hall
          obtain ⟨i, hij, hne⟩ := hall
          have hp : ∏ k : Fin N,
              Function.update (fun _ : Fin N => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j (axis α).matrix k (s k) (t k) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Function.update_of_ne hij, Matrix.one_apply_ne hne])
          have hnc : ¬ ∀ k : Fin N, (∀ c : Fin 1, shift j (by omega : 1 ≤ N) c ≠ k) → s k = t k := by
            intro hc; exact hne (hc i fun c hc' => hij (by rw [Subsingleton.elim c 0, h0] at hc'; exact hc'.symm))
          rw [hp, ite_eq_right hnc]
      rw [hsite]; exact Chain.embed_shift_mem_rangeLE (by omega) le_rfl hj _
    exact PauliWord.coeff_eq_zero_of_not_within hfm w hnot1
  rw [hfield0, add_zero, PauliWord.coeff_sum] at hw0
  have hex : ∑ j ∈ Boundary.openFree.starts N 2, w.coeff (Op.embed (shift j (by omega : 2 ≤ N)) (bondDensity p)) =
      (p.J a b : ℂ) := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)]
    · unfold bondDensity
      simp only [Op.embed_sum, Op.embed_smul, PauliWord.coeff_sum, PauliWord.coeff_smul]
      have hterm (u v : Fin 3) :
          w.coeff (Op.embed (shift ⟨0, by omega⟩ (by omega : 2 ≤ N)) (PauliWord.matrix ![axis u, axis v])) =
            if a = u ∧ b = v then 1 else 0 := by
        have hemb : Op.embed (shift ⟨0, by omega⟩ (by omega : 2 ≤ N)) (PauliWord.matrix ![axis u, axis v]) =
            PauliWord.matrix (fun i : Fin N => if i.val = 0 then axis u else if i.val = 1 then axis v else .I) := by
          refine PauliWord.embed_matrix _ ![axis u, axis v] _ (fun k => ?_) (fun i hi => ?_)
          · fin_cases k <;> simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt (by omega : 1 < N)]
          · have hi0 : i.val ≠ 0 := fun h => hi ⟨0, Fin.ext (by simp [Chain.shift_apply, Chain.offset, h])⟩
            have hi1 : i.val ≠ 1 := fun h => hi ⟨1, Fin.ext (by simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt (by omega : 1 < N), h])⟩
            simp [hi0, hi1]
        rw [hemb, PauliWord.coeff_matrix]
        by_cases h1 : a = u ∧ b = v
        · rcases h1 with ⟨rfl, rfl⟩; simp [w]
        · rw [ite_eq_right h1, ite_eq_right]
          intro heq; apply h1
          have c0 := congrFun heq ⟨0, by omega⟩; have c1 := congrFun heq ⟨1, by omega⟩
          simp only [w, ↓reduceIte, Nat.one_ne_zero] at c0 c1
          exact ⟨by fin_cases a <;> fin_cases u <;> simp_all [axis],
            by fin_cases b <;> fin_cases v <;> simp_all [axis]⟩
      simp_rw [hterm]
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three]
    · intro j hj hne
      have hj2 : j.val + 2 ≤ N := by simpa [Boundary.starts] using hj
      have hjpos : 1 ≤ j.val := by by_contra h0; exact hne (Fin.ext (by dsimp; omega))
      unfold bondDensity
      simp only [Op.embed_sum, Op.embed_smul, PauliWord.coeff_sum, PauliWord.coeff_smul]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      have hemb : Op.embed (shift j (by omega : 2 ≤ N)) (PauliWord.matrix ![axis u, axis v]) =
          PauliWord.matrix (fun i : Fin N => if i.val = j.val then axis u else if i.val = j.val + 1 then axis v else .I) := by
        refine PauliWord.embed_matrix _ ![axis u, axis v] _ (fun k => ?_) (fun i hi => ?_)
        · fin_cases k
          · simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt j.isLt]
          · simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt (by omega : j.val + 1 < N)]
        · have hi0 : i.val ≠ j.val := fun h => hi ⟨0, Fin.ext (by simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt j.isLt, h])⟩
          have hi1 : i.val ≠ j.val + 1 := fun h => hi ⟨1, Fin.ext (by simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt (by omega : j.val + 1 < N), h])⟩
          simp [hi0, hi1]
      rw [hemb, PauliWord.coeff_matrix, ite_eq_right, mul_zero]
      intro heq
      have c0 := congrFun heq ⟨0, by omega⟩
      simp only [w, ↓reduceIte, show (0 : ℕ) ≠ j.val by omega, show (0 : ℕ) ≠ j.val + 1 by omega] at c0
      exact axis_ne_I a c0
    · intro hnot; exact (hnot (by simp [Boundary.starts]; omega)).elim
  rw [hex] at hw0
  exact hab (Complex.ofReal_eq_zero.mp hw0)

private lemma open_satisfies_rank_two_common_kernel (p : Parameters) (rank : p.J.rank = 2)
    (common : ∀ v, p.J.mulVec v = 0 ↔ p.J.transpose.mulVec v = 0) (field : p.J.mulVec p.b ≠ 0) :
    Lean4QIntegrability.NoHigherLocalCharges.Satisfies (SpinHalfNearestNeighbor.openFree.family p) := by
  obtain ⟨O, B, orth, hand, ex, hy, hx⟩ := rank_two_canonical_frame p rank common field
  obtain ⟨S, T, inv, form⟩ := SpinFrame.hamiltonian_in_frame p O orth hand
  refine ⟨2, open_interactionRange_planar (by omega), fun k hk => ⟨3 * (k + 2) + 2, fun N _ room Q hQ => ?_⟩⟩
  have charge : Chain.IsLocalCharge .openFree k (hamiltonian .openFree p N) Q := hQ
  have moved := IsingMixed.isLocalCharge_conj inv charge
  rw [form .openFree N] at moved
  have hstep : ∀ j : ℕ, 2 ≤ j → 3 * (j + 2) + 2 ≤ N → ∀ P : Op (Fin 2) (Fin N),
      Chain.IsLocalCharge .openFree j (hamiltonian .openFree (SpinFrame.coordinates p O) N) P →
      P ∈ Chain.rangeLE (Fin 2) .openFree N 2 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ _ hP => hP.1
    | succ j hj ih =>
      intro hroom P hP
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
      exact ih (by omega) P ⟨open_canonical_drop (by omega) (SpinFrame.coordinates p O) B ex hy hx hP, hP.2⟩
  have low := hstep k hk.le room _ moved
  have back := IsingMixed.conj_mem_rangeLE (mul_eq_one_comm.mp inv) low
  have undo : IsingMixed.conj T S (IsingMixed.conj S T Q) = Q :=
    IsingMixed.conj_conj inv (Q : Op (Fin 2) (Fin N))
  rwa [undo] at back

private lemma open_applicable_planar (p : Parameters) :
    Lean4QIntegrability.NoHigherLocalCharges.Applicable
      (SpinHalfNearestNeighbor.openFree.family p) :=
  ⟨le_rfl, fun M => ⟨max 2 M, by change 1 ≤ max 2 M; omega, le_max_right 2 M⟩,
    fun N _ => hamiltonian_isHermitian .openFree p N,
    2, 0, fun N _ _ => hamiltonian_mem_rangeLE .openFree p N⟩

/-- Open-chain `NoHigherLocalCharges` on `xyInPlaneComponent`. -/
public theorem openXYInPlaneComponent :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.openFree.xyInPlaneComponent where
  nonempty := by
    let p : Parameters := ⟨Matrix.diagonal ![1, 1, 0], ![1, 0, 0]⟩
    refine ⟨p, Matrix.isSymm_diagonal _, rank_two_iff_minor_and_det.mpr ⟨?_, ?_⟩, ?_⟩
    · exact ⟨0, 1, 0, 1, by norm_num [p, Matrix.diagonal]⟩
    · simp [p, Matrix.det_diagonal, Fin.prod_univ_three]
    · intro zero
      have entry := congrFun zero 0
      norm_num [p, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at entry
  applicable p _ := open_applicable_planar p
  satisfies p hp := open_satisfies_rank_two_common_kernel p hp.2.1
    (fun _ => by rw [show p.J.transpose = p.J from hp.1]) hp.2.2

/-- Open-chain `NoHigherLocalCharges` on `chiralRankTwoInPlaneField`. -/
public theorem openChiralRankTwoInPlaneField :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.openFree.chiralRankTwoInPlaneField where
  nonempty := by
    let p : Parameters := ⟨!![0, 1, 0; -1, 0, 0; 0, 0, 0], ![1, 0, 0]⟩
    refine ⟨p, ?_, rank_two_iff_minor_and_det.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · intro h; have e := h.apply 0 1; norm_num [p] at e
    · exact ⟨0, 1, 0, 1, by norm_num [p]⟩
    · norm_num [p, Matrix.det_fin_three]
    · have anti : p.J.transpose = -p.J := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [p]
      intro v; rw [anti, Matrix.neg_mulVec, neg_eq_zero]
    · intro zero; have e := congrFun zero 1; norm_num [p, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e
  applicable p _ := open_applicable_planar p
  satisfies p hp := open_satisfies_rank_two_common_kernel p hp.2.1 hp.2.2.1 hp.2.2.2

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
