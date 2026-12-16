module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.ParameterFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.NativeOpen
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.ForwardElimination
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Open-chain `LocalConservedQuantityHierarchy` refutation on `chiralRankOneInPlaneField`:
1. `open_range_of_canonical` reduces any `chiralRankOneInPlaneField` open-chain local charge to
   canonical parameters `(c, d, s, t, g)` with `c^2 + d^2 = 1`, `0 < d`, `s ≠ 0` via spin-frame
   rotation and open-chain site reflection.
2. Interior window elimination (`open_interior_drop`) reuses the periodic local reverse and forward
   elimination on an interior subinterval `[L, R]` away from both open boundaries, descending from
   range `k` to range `2` on a central interval `[M_L, M_R]`.
3. Range-two proportionality on `[M_L, M_R]` subtracts a multiple of the Hamiltonian and identity to
   split the remainder at a central cut site `M_mid` into disjoint left and right open segments
   commuting with `L_{M_mid - 1}` and `Z_0`, respectively.
4. A unified finite-segment commutant theorem (`commutant_Z0_scalar` for `s ≠ 0` or `g ≠ 0`, and
   `commutant_Z0_support_tail3` via controlled-Z induction for `s = 0, g = 0`) classifies both
   boundary remainders into open range at most `3`, dropping every open charge of range `k ≥ 4` to
   range at most `k - 1` and ruling out any infinite hierarchy of strictly increasing ranges. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
open Chain (offset shift)
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed (termResponse)
open scoped Matrix

/-! ### Section 1: Open-chain span predicate and interior window range -/

private def OpenSpan {N : ℕ} (w : PauliWord N) (k : ℕ) : Prop :=
  (∀ i, w i = .I) ∨ ∃ s : Fin N, s.val + k ≤ N ∧ ∀ i, w i ≠ .I → ∃ d < k, i = offset s d

private lemma openSpan_mem_rangeOpen {N k : ℕ} (hk : k ≤ N) (w : PauliWord N)
    (hw : OpenSpan w k) : w.matrix ∈ Chain.rangeLE (Fin 2) .openFree N k := by
  rcases hw with hid | ⟨s, hsN, inside⟩
  · rw [show w = fun _ => .I from funext hid, PauliWord.identity_matrix]
    exact Chain.one_mem_rangeLE
  · let v : PauliWord k := fun d => w (offset s d.val)
    have hemb : Op.embed (shift s hk) v.matrix = w.matrix := by
      refine PauliWord.embed_matrix _ v w (fun d => rfl) (fun i hi => ?_)
      by_contra hne
      obtain ⟨d, hd, ed⟩ := inside i hne
      exact hi ⟨⟨d, hd⟩, ed.symm⟩
    rw [← hemb]
    exact Chain.embed_shift_mem_rangeLE hk le_rfl (by simp [Boundary.starts, hsN]) v.matrix

private lemma coeff_eq_zero_of_not_openSpan {N k : ℕ} (hk : k ≤ N) {Q : Op (Fin 2) (Fin N)}
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .openFree N k) (w : PauliWord N) (hnot : ¬ OpenSpan w k) :
    w.coeff Q = 0 := by
  classical
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => by rw [PauliWord.coeff_add, ha, hb, add_zero])
    (fun c _ _ ha => by rw [PauliWord.coeff_smul, ha, mul_zero]) hQ
  rintro _ (rfl | ⟨m, hmN, hm, j, hj, A, rfl⟩)
  · rw [← PauliWord.identity_matrix, PauliWord.coeff_matrix]
    have hne : w ≠ fun _ => .I := fun h => hnot (Or.inl fun i => congrFun h i)
    simp [hne]
  · have hjm : j.val + m ≤ N := by simpa [Boundary.starts] using hj
    have hsub : ∃ s : Fin N, s.val + k ≤ N ∧
        ∀ a : Fin m, ∃ d < k, shift j hmN a = offset s d := by
      let s0 := min j.val (N - k)
      refine ⟨⟨s0, by omega⟩, by dsimp [s0]; omega, fun a => ?_⟩
      refine ⟨j.val + a.val - s0, by dsimp [s0]; omega, ?_⟩
      ext
      simp only [shift, Function.Embedding.coeFn_mk, Chain.offset,
        Nat.mod_eq_of_lt (by omega : j.val + a.val < N),
        Nat.mod_eq_of_lt (by dsimp [s0]; omega : s0 + (j.val + a.val - s0) < N)]
      dsimp [s0]; omega
    obtain ⟨s, hsN, hfit⟩ := hsub
    have hout : ∃ i, w i ≠ .I ∧ i ∉ Set.range (shift j hmN) := by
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
      if h : ∃ a : Fin m, shift j hmN a = i then v h.choose else .I
    have hu : Op.embed (shift j hmN) v.matrix = u.matrix := by
      refine PauliWord.embed_matrix _ v u (fun a => ?_) (fun i hi => ?_)
      · have hex : ∃ b : Fin m, shift j hmN b = shift j hmN a := ⟨a, rfl⟩
        have heq := (shift j hmN).injective hex.choose_spec
        simp only [u, hex, dite_true, heq]
      · have hno : ¬ ∃ b : Fin m, shift j hmN b = i := fun ⟨b, hb⟩ => hi ⟨b, hb⟩
        simp only [u, hno, dite_false]
    rw [hu, PauliWord.coeff_matrix]
    obtain ⟨i, hwi, hiout⟩ := hout
    have hne : w ≠ u := by
      intro heq
      have hno : ¬ ∃ b : Fin m, shift j hmN b = i := fun ⟨b, hb⟩ => hiout ⟨b, hb⟩
      have hui : u i = .I := by simp only [u, hno, dite_false]
      exact hwi ((congrFun heq i).trans hui)
    simp [hne]

private lemma not_openSpan_of_pair {N k : ℕ} (w : PauliWord N) (a b : Fin N)
    (ha : w a ≠ .I) (hb : w b ≠ .I) (hsep : a.val + k ≤ b.val) : ¬ OpenSpan w k := by
  rintro (hid | ⟨s, hsN, inside⟩)
  · exact ha (hid a)
  · obtain ⟨da, hda, ea⟩ := inside a ha
    obtain ⟨db, hdb, eb⟩ := inside b hb
    have hva : a.val = s.val + da := by
      have := congrArg Fin.val ea
      simpa [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + da < N)] using this
    have hvb : b.val = s.val + db := by
      have := congrArg Fin.val eb
      simpa [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + db < N)] using this
    omega

/-- Every Pauli word touching `[L, R]` has open span at most `r`. -/
private def WindowRangeLE {N : ℕ} (Q : Op (Fin 2) (Fin N)) (L R r : ℕ) : Prop :=
  ∀ w : PauliWord N, (∃ i : Fin N, L ≤ i.val ∧ i.val ≤ R ∧ w i ≠ .I) →
    (∃ a b : Fin N, w a ≠ .I ∧ w b ≠ .I ∧ a.val + r ≤ b.val) → w.coeff Q = 0

private lemma windowRangeLE_of_rangeLE {N k : ℕ} (hk : k ≤ N) {Q : Op (Fin 2) (Fin N)}
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .openFree N k) (L R : ℕ) :
    WindowRangeLE Q L R k := by
  intro w _ ⟨a, b, ha, hb, hsep⟩
  exact coeff_eq_zero_of_not_openSpan hk hQ w (not_openSpan_of_pair w a b ha hb hsep)

private lemma windowRangeLE_sub {N L R r : ℕ} {P Q : Op (Fin 2) (Fin N)}
    (hP : WindowRangeLE P L R r) (hQ : WindowRangeLE Q L R r) :
    WindowRangeLE (P - Q) L R r := by
  intro w htouch hpair
  rw [PauliWord.coeff_sub, hP w htouch hpair, hQ w htouch hpair, sub_self]

private lemma windowRangeLE_smul {N L R r : ℕ} (c : ℂ) {Q : Op (Fin 2) (Fin N)}
    (hQ : WindowRangeLE Q L R r) : WindowRangeLE (c • Q) L R r := by
  intro w htouch hpair
  rw [PauliWord.coeff_smul, hQ w htouch hpair, mul_zero]

private lemma coeff_placed_zero_of_window {N m L R r : ℕ} {Q : Op (Fin 2) (Fin N)}
    (hW : WindowRangeLE Q L R r) (s : Fin N) (hsN : s.val + m ≤ N)
    (u : PauliWord m) (i : Fin m) (hiL : L ≤ s.val + i.val) (hiR : s.val + i.val ≤ R) (hi : u i ≠ .I)
    (a b : Fin m) (ha : u a ≠ .I) (hb : u b ≠ .I) (hsep : a.val + r ≤ b.val) :
    (placed s u).coeff Q = 0 := by
  have hm : m ≤ N := by omega
  have atIdx (d : Fin m) : (offset s d.val).val = s.val + d.val := by
    simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + d.val < N)]
  apply hW (placed s u)
  · exact ⟨offset s i.val, by rw [atIdx]; exact hiL, by rw [atIdx]; exact hiR,
      by rw [placed_at s u hm i]; exact hi⟩
  · exact ⟨offset s a.val, offset s b.val, by rw [placed_at s u hm a]; exact ha,
      by rw [placed_at s u hm b]; exact hb, by rw [atIdx, atIdx]; omega⟩

/-! ### Section 2: Open-chain Pauli commutator equations -/

private lemma embed_placed_open {N m : ℕ} (hm : m ≤ N) (j : Fin N) (v : PauliWord m) :
    Op.embed (Chain.shift j hm) v.matrix = (placed j v).matrix := by
  apply PauliWord.embed_matrix
  · exact placed_at j v hm
  · intro i outside
    exact placed_miss j v i fun d eq => outside ⟨d, eq.symm⟩

private lemma site_placed_open {N : ℕ} (j : Fin N) (a : Pauli) :
    Op.site a.matrix j = (placed j (![a] : PauliWord 1)).matrix := by
  apply congrArg Op.tensor
  funext i
  by_cases same : i = j
  · subst i
    have e := placed_at j (![a] : PauliWord 1) (show 1 ≤ N from j.pos) 0
    simpa [Chain.offset_zero] using congrArg Pauli.matrix e.symm
  · have off := placed_miss j (![a] : PauliWord 1) i (fun d => by fin_cases d; simpa using same)
    simp [Function.update_of_ne same, off, Pauli.matrix]

private noncomputable def commTest {N : ℕ} (w : PauliWord N) (Q : Op (Fin 2) (Fin N)) :
    Op (Fin 2) (Fin N) →ₗ[ℂ] ℂ where
  toFun H := w.coeff (H * Q - Q * H)
  map_add' A B := by simp [add_mul, mul_add, add_sub_add_comm, PauliWord.coeff_add]
  map_smul' a A := by simp [← smul_sub, PauliWord.coeff_smul]

private lemma open_comm_coeff {N : ℕ} (hN : 2 ≤ N) (p : Parameters)
    {Q : Op (Fin 2) (Fin N)} (hc : Commute (hamiltonian .openFree p N) Q) (w : PauliWord N) :
    (∑ a : Fin 3, ∑ b : Fin 3, (p.J a b : ℂ) *
      ∑ d : Fin (N - 1), termResponse (·.coeff Q) w
        (placed ⟨d.val, by omega⟩ (![axis a, axis b] : PauliWord 2))) +
    (∑ a : Fin 3, (p.b a : ℂ) *
      ∑ d : Fin N, termResponse (·.coeff Q) w (placed d (![axis a] : PauliWord 1))) = 0 := by
  have zero : commTest w Q (hamiltonian .openFree p N) = 0 := by
    change w.coeff (_ - _) = 0
    rw [sub_eq_zero.mpr hc.eq, PauliWord.coeff_zero]
  unfold hamiltonian Chain.translationSum bondDensity at zero
  simp only [dite_eq_left hN, Op.embed_sum, Op.embed_smul, map_add, map_sum, map_smul,
    smul_eq_mul] at zero
  have hresp (v : PauliWord N) : commTest w Q v.matrix = termResponse (·.coeff Q) w v := by
    change w.coeff (_ - _) = _
    rw [PauliWord.response_eq]
    rfl
  simp only [embed_placed_open, site_placed_open, hresp] at zero
  have hbond : (∑ j ∈ Boundary.openFree.starts N 2, ∑ a : Fin 3, ∑ b : Fin 3,
      (p.J a b : ℂ) * termResponse (·.coeff Q) w (placed j (![axis a, axis b] : PauliWord 2))) =
      ∑ a : Fin 3, ∑ b : Fin 3, (p.J a b : ℂ) *
        ∑ d : Fin (N - 1), termResponse (·.coeff Q) w
          (placed ⟨d.val, by omega⟩ (![axis a, axis b] : PauliWord 2)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun (j : Fin N) (hj : j ∈ Boundary.openFree.starts N 2) =>
      (⟨j.val, by simp [Boundary.starts] at hj; omega⟩ : Fin (N - 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
      (fun d _ => ⟨⟨d.val, by omega⟩, by simp [Boundary.starts]; omega, Fin.ext rfl⟩)
      (fun j _ => rfl))
  rw [hbond] at zero
  exact zero

private lemma termResponse_disjoint_zero {N : ℕ} (c : PauliWord N → ℂ) (w u : PauliWord N)
    (h : ∀ i : Fin N, w i = .I ∨ u i = .I) : termResponse c w u = 0 := by
  have h1 : w.phase u = 1 := Finset.prod_eq_one fun i _ => by
    rcases h i with hw | hu
    · simp [hw, Pauli.phase]
    · simp [hu, Pauli.phase]
  have h2 : u.phase w = 1 := Finset.prod_eq_one fun i _ => by
    rcases h i with hw | hu
    · simp [hw, Pauli.phase]
    · simp [hu, Pauli.phase]
  simp [termResponse, h1, h2]

private lemma termResponse_placed_open {N m k : ℕ} (Q : Op (Fin 2) (Fin N))
    (s : Fin N) (hsN : s.val + m ≤ N) (d : Fin m) (hd : d.val + k ≤ m)
    (w : PauliWord m) (v : PauliWord k) :
    termResponse (·.coeff Q) (placed s w) (placed ⟨s.val + d.val, by omega⟩ v) =
      termResponse (fun u => (placed s u).coeff Q) w (placed d v) := by
  have hsd : (⟨s.val + d.val, by omega⟩ : Fin N) = offset s d.val :=
    Fin.ext (by simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + d.val < N)])
  rw [hsd, ← placed_nested s d v hd (by omega : m ≤ N)]
  simp only [termResponse, placed_combine, placed_phase s _ _ (by omega : m ≤ N)]

private lemma placed_bond_eq {N : ℕ} (j : Fin N) (hj : j.val + 2 ≤ N) (a b : Pauli) (i : Fin N) :
    placed j (![a, b] : PauliWord 2) i =
      if i.val = j.val then a else if i.val = j.val + 1 then b else .I := by
  rw [placed_on_interval j (![a, b] : PauliWord 2) hj i]
  by_cases h0 : i.val = j.val
  · have hmem : j.val ≤ i.val ∧ i.val < j.val + 2 := by omega
    rw [dite_eq_left hmem, ite_eq_left h0]
    have : (⟨i.val - j.val, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
    rw [this]; rfl
  · by_cases h1 : i.val = j.val + 1
    · have hmem : j.val ≤ i.val ∧ i.val < j.val + 2 := by omega
      rw [dite_eq_left hmem, ite_eq_right h0, ite_eq_left h1]
      have : (⟨i.val - j.val, by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
      rw [this]; rfl
    · have hnot : ¬ (j.val ≤ i.val ∧ i.val < j.val + 2) := by omega
      rw [dite_eq_right hnot, ite_eq_right h0, ite_eq_right h1]

private lemma placed_field_eq {N : ℕ} (j : Fin N) (a : Pauli) (i : Fin N) :
    placed j (![a] : PauliWord 1) i = if i = j then a else .I := by
  by_cases hij : i = j
  · subst hij
    simpa [Chain.offset_zero] using placed_at i (![a] : PauliWord 1) i.pos 0
  · rw [ite_eq_right hij]
    exact placed_miss j (![a] : PauliWord 1) i fun d => by fin_cases d; simpa using hij


private lemma placed_bond_0 {N : ℕ} (j : Fin N) (hj : j.val + 2 ≤ N) (a b : Pauli) :
    placed j (![a, b] : PauliWord 2) j = a := by
  rw [placed_bond_eq j hj, ite_eq_left rfl]

private lemma placed_bond_1 {N : ℕ} (j : Fin N) (hj : j.val + 2 ≤ N) (a b : Pauli) (i : Fin N)
    (hi : i.val = j.val + 1) :
    placed j (![a, b] : PauliWord 2) i = b := by
  rw [placed_bond_eq j hj, ite_eq_right (by omega), ite_eq_left hi]

private lemma placed_bond_out {N : ℕ} (j : Fin N) (hj : j.val + 2 ≤ N) (a b : Pauli) (i : Fin N)
    (h0 : i.val ≠ j.val) (h1 : i.val ≠ j.val + 1) :
    placed j (![a, b] : PauliWord 2) i = .I := by
  rw [placed_bond_eq j hj, ite_eq_right h0, ite_eq_right h1]

private lemma combine_I_r_open (a : Pauli) : a.combine .I = a := by cases a <;> rfl
private lemma combine_I_l_open (a : Pauli) : Pauli.I.combine a = a := by cases a <;> rfl
private lemma phase_I_r_open (a : Pauli) : a.phase .I = 1 := by cases a <;> rfl
private lemma phase_I_l_open (a : Pauli) : Pauli.I.phase a = 1 := by cases a <;> rfl
private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma commute_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U Ui A B : Matrix ι ι ℂ} (hUiU : Ui * U = 1) (hAB : Commute A B) :
    Commute (U * A * Ui) (U * B * Ui) := by
  rw [Commute, SemiconjBy]
  calc (U * A * Ui) * (U * B * Ui) = U * A * (Ui * U) * B * Ui := by simp only [Matrix.mul_assoc]
    _ = U * (A * B) * Ui := by rw [hUiU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * (B * A) * Ui := by rw [hAB.eq]
    _ = U * B * (Ui * U) * A * Ui := by rw [hUiU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (U * B * Ui) * (U * A * Ui) := by simp only [Matrix.mul_assoc]

private lemma commute_mul_l {ι : Type*} [Fintype ι]
    {A B C : Matrix ι ι ℂ} (hA : Commute A C) (hB : Commute B C) : Commute (A * B) C := by
  rw [Commute, SemiconjBy, Matrix.mul_assoc, hB.eq, ← Matrix.mul_assoc, hA.eq, Matrix.mul_assoc]


private lemma axis_ne_I_open (a : Fin 3) : axis a ≠ .I := by fin_cases a <;> decide
private lemma axis_inj_open (a b : Fin 3) : axis a = axis b ↔ a = b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma pauli_combine_ne_I_of_ne {x y : Pauli} (h : x ≠ y) : x.combine y ≠ .I := by
  cases x <;> cases y <;> simp_all [Pauli.combine]

/-- Open-chain local conservation equation on a segment `[s, s + m - 1]` for a word `w` with
non-identity endpoints when `WindowRangeLE Q L R m` holds on `[L, R]` covering `[s, s + m - 1]`. -/
private lemma open_open_equation {N n L R : ℕ} (hN : 2 ≤ N)
    (p : Parameters) {Q : Op (Fin 2) (Fin N)} (hc : Commute (hamiltonian .openFree p N) Q)
    (hW : WindowRangeLE Q L R (n + 3))
    (s : Fin N) (hsL : L ≤ s.val) (hsR : s.val + (n + 2) ≤ R) (hsN : s.val + (n + 3) ≤ N)
    (w : PauliWord (n + 3)) (hw0 : w 0 ≠ .I) (hwl : w (Fin.last (n + 2)) ≠ .I) :
    action p (fun u => (placed s u).coeff Q) w = 0 := by
  have eq := open_comm_coeff hN p hc (placed s w)
  have atW (d : Fin (n + 3)) : placed s w ⟨s.val + d.val, by omega⟩ = w d := by
    have : (⟨s.val + d.val, by omega⟩ : Fin N) = offset s d.val :=
      Fin.ext (by simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + d.val < N)])
    rw [this, placed_at s w (by omega) d]
  have outW (i : Fin N) (hi : i.val < s.val ∨ s.val + (n + 3) ≤ i.val) : placed s w i = .I := by
    rw [placed_on_interval s w hsN i]
    exact dite_eq_right (by omega)
  have hfield (a : Fin 3) :
      (∑ d : Fin N, termResponse (·.coeff Q) (placed s w) (placed d (![axis a] : PauliWord 1))) =
      ∑ i : Fin (n + 3), termResponse (fun u => (placed s u).coeff Q) w
        (placed i (![axis a] : PauliWord 1)) := by
    rw [← Finset.sum_subset (s₁ := Finset.image (fun i : Fin (n + 3) => (⟨s.val + i.val, by omega⟩ : Fin N)) Finset.univ)
      (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact termResponse_placed_open Q s hsN i (by have := i.isLt; omega) w (![axis a] : PauliWord 1)
    · intro d _ hd
      apply termResponse_disjoint_zero
      intro i
      by_cases hid : i = d
      · subst hid
        refine Or.inl (outW i ?_)
        by_contra hmem
        push Not at hmem
        exact hd (Finset.mem_image.mpr ⟨⟨i.val - s.val, by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp; omega)⟩)
      · exact Or.inr (by rw [placed_field_eq, ite_eq_right hid])
  have hbond (a b : Fin 3) :
      (∑ d : Fin (N - 1), termResponse (·.coeff Q) (placed s w)
        (placed ⟨d.val, by omega⟩ (![axis a, axis b] : PauliWord 2))) =
      ∑ i : Fin (n + 2), termResponse (fun u => (placed s u).coeff Q) w
        (placed i.castSucc (![axis a, axis b] : PauliWord 2)) := by
    rw [← Finset.sum_subset (s₁ := Finset.image (fun i : Fin (n + 2) => (⟨s.val + i.val, by omega⟩ : Fin (N - 1))) Finset.univ)
      (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact termResponse_placed_open Q s hsN i.castSucc (by have := i.isLt; change i.val + 2 ≤ n + 3; omega)
        w (![axis a, axis b] : PauliWord 2)
    · intro d _ hd
      have hdlt : d.val < N - 1 := d.isLt
      let dj : Fin N := ⟨d.val, by omega⟩
      have hdj2 : dj.val + 2 ≤ N := by dsimp [dj]; omega
      by_cases hleft : d.val + 1 = s.val
      · -- bond (s - 1, s): combine has axis a at s - 1 and w (last) at s + n + 2, distance n + 3
        let u := (placed s w).combine (placed dj (![axis a, axis b] : PauliWord 2))
        have hu : u.coeff Q = 0 := by
          apply hW u
          · refine ⟨⟨s.val + (n + 2), by omega⟩, by dsimp; omega, hsR, ?_⟩
            have h1 : placed s w ⟨s.val + (n + 2), by omega⟩ = w (Fin.last (n + 2)) := atW (Fin.last (n + 2))
            have h2 : placed dj (![axis a, axis b] : PauliWord 2) ⟨s.val + (n + 2), by omega⟩ = .I := by
              exact placed_bond_out dj hdj2 _ _ _ (by dsimp [dj]; omega) (by dsimp [dj]; omega)
            simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using hwl
          · refine ⟨dj, ⟨s.val + (n + 2), by omega⟩, ?_, ?_, by dsimp [dj]; omega⟩
            · have h1 : placed s w dj = .I := outW dj (Or.inl (by dsimp [dj]; omega))
              have h2 : placed dj (![axis a, axis b] : PauliWord 2) dj = axis a := by
                exact placed_bond_0 dj hdj2 _ _
              simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open a
            · have h1 : placed s w ⟨s.val + (n + 2), by omega⟩ = w (Fin.last (n + 2)) := atW (Fin.last (n + 2))
              have h2 : placed dj (![axis a, axis b] : PauliWord 2) ⟨s.val + (n + 2), by omega⟩ = .I := by
                exact placed_bond_out dj hdj2 _ _ _ (by dsimp [dj]; omega) (by dsimp [dj]; omega)
              simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using hwl
        rw [termResponse]; exact mul_eq_zero_of_right _ hu
      · by_cases hright : d.val = s.val + (n + 2)
        · -- bond (s + n + 2, s + n + 3): combine has w 0 at s and axis b at s + n + 3
          let u := (placed s w).combine (placed dj (![axis a, axis b] : PauliWord 2))
          have hu : u.coeff Q = 0 := by
            apply hW u
            · refine ⟨s, hsL, by omega, ?_⟩
              have h1 : placed s w s = w 0 := by
                simpa [Chain.offset_zero] using placed_at s w (by omega) 0
              have h2 : placed dj (![axis a, axis b] : PauliWord 2) s = .I := by
                exact placed_bond_out dj hdj2 _ _ _ (by dsimp [dj]; omega) (by dsimp [dj]; omega)
              simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using hw0
            · refine ⟨s, ⟨d.val + 1, by omega⟩, ?_, ?_, by dsimp; omega⟩
              · have h1 : placed s w s = w 0 := by
                  simpa [Chain.offset_zero] using placed_at s w (by omega) 0
                have h2 : placed dj (![axis a, axis b] : PauliWord 2) s = .I := by
                  exact placed_bond_out dj hdj2 _ _ _ (by dsimp [dj]; omega) (by dsimp [dj]; omega)
                simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using hw0
              · have h1 : placed s w ⟨d.val + 1, by omega⟩ = .I := outW _ (Or.inr (by dsimp; omega))
                have h2 : placed dj (![axis a, axis b] : PauliWord 2) ⟨d.val + 1, by omega⟩ = axis b := by
                  exact placed_bond_1 dj hdj2 _ _ _ (by dsimp [dj])
                simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open b
          rw [termResponse]; exact mul_eq_zero_of_right _ hu
        · apply termResponse_disjoint_zero
          intro i
          by_cases hi : i.val = d.val ∨ i.val = d.val + 1
          · refine Or.inl (outW i ?_)
            by_contra hmem
            push Not at hmem
            have hd_in : s.val ≤ d.val ∧ d.val < s.val + (n + 2) := by omega
            exact hd (Finset.mem_image.mpr ⟨⟨d.val - s.val, by omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp; omega)⟩)
          · refine Or.inr ?_
            exact placed_bond_out dj hdj2 _ _ _ (by dsimp [dj]; omega) (by dsimp [dj]; omega)
  unfold action
  simpa only [hbond, hfield] using eq

/-- Open-chain highest-span transfer equation at `s` when `WindowRangeLE Q L R (n + 3)` holds. -/
private lemma open_transfer_equation {N n L R : ℕ} (hN : 2 ≤ N)
    (p : Parameters) {Q : Op (Fin 2) (Fin N)} (hc : Commute (hamiltonian .openFree p N) Q)
    (hW : WindowRangeLE Q L R (n + 3))
    (s : Fin N) (hsL : L ≤ s.val) (hsR : s.val + (n + 3) ≤ R) (hsN : s.val + (n + 4) ≤ N)
    (i j : Fin 3) (y z : Pauli) (mid : PauliWord n) :
    (∑ b : Fin 3, (p.J i b : ℂ) * skew y (axis b) *
      entry Q (offset s 1) (y.combine (axis b)) (Fin.snoc mid z) (axis j)) +
    (∑ a : Fin 3, (p.J a j : ℂ) * skew z (axis a) *
      entry Q s (axis i) (Fin.cons y mid) (z.combine (axis a))) = 0 := by
  let w : PauliWord (n + 4) := Fin.cons (axis i) (Fin.cons y (Fin.snoc (Fin.snoc mid z) (axis j)))
  have hw0 : w 0 = axis i := rfl
  have hw1 : w 1 = y := rfl
  have hwn2 : w ⟨n + 2, by omega⟩ = z := by
    have hsn : w = Fin.snoc (Fin.snoc (Fin.cons (axis i) (Fin.cons y mid)) z) (axis j) := by
      simp only [w, Fin.cons_snoc_eq_snoc_cons]
    rw [hsn]
    have hidx : (⟨n + 2, by omega⟩ : Fin (n + 4)) = (Fin.last (n + 2)).castSucc := Fin.ext rfl
    rw [hidx, Fin.snoc_castSucc, Fin.snoc_last]
  have hwl : w (Fin.last (n + 3)) = axis j := by
    have hsn : w = Fin.snoc (Fin.snoc (Fin.cons (axis i) (Fin.cons y mid)) z) (axis j) := by
      simp only [w, Fin.cons_snoc_eq_snoc_cons]
    rw [hsn, Fin.snoc_last]
  have eq := open_comm_coeff hN p hc (placed s w)
  have atW (d : Fin (n + 4)) : placed s w ⟨s.val + d.val, by omega⟩ = w d := by
    have : (⟨s.val + d.val, by omega⟩ : Fin N) = offset s d.val :=
      Fin.ext (by simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + d.val < N)])
    rw [this, placed_at s w (by omega) d]
  have outW (k : Fin N) (hk : k.val < s.val ∨ s.val + (n + 4) ≤ k.val) : placed s w k = .I := by
    rw [placed_on_interval s w hsN k]; exact dite_eq_right (by omega)
  have hfields_zero (a : Fin 3) (d : Fin N) :
      termResponse (·.coeff Q) (placed s w) (placed d (![axis a] : PauliWord 1)) = 0 := by
    by_cases hmem : s.val ≤ d.val ∧ d.val < s.val + (n + 4)
    · by_cases hsame : placed s w d = axis a
      · have h1 : (placed s w).phase (placed d (![axis a] : PauliWord 1)) = 1 :=
          Finset.prod_eq_one fun t _ => by
            by_cases ht : t = d
            · subst t; rw [placed_field_eq, ite_eq_left rfl, hsame]; cases axis a <;> rfl
            · rw [placed_field_eq, ite_eq_right ht, phase_I_r_open]
        have h2 : (placed d (![axis a] : PauliWord 1)).phase (placed s w) = 1 :=
          Finset.prod_eq_one fun t _ => by
            by_cases ht : t = d
            · subst t; rw [placed_field_eq, ite_eq_left rfl, hsame]; cases axis a <;> rfl
            · rw [placed_field_eq, ite_eq_right ht, phase_I_l_open]
        simp [termResponse, h1, h2]
      · let u := (placed s w).combine (placed d (![axis a] : PauliWord 1))
        have hu0 : u s ≠ .I := by
          by_cases hd0 : d = s
          · subst d
            have h2 : placed s (![axis a] : PauliWord 1) s = axis a := by rw [placed_field_eq, ite_eq_left rfl]
            dsimp only [u]; rw [PauliWord.combine, h2]; exact pauli_combine_ne_I_of_ne hsame
          · have h1 : placed s w s = axis i := by
              simpa [Chain.offset_zero, hw0] using placed_at s w (by omega) 0
            have h2 : placed d (![axis a] : PauliWord 1) s = .I := by
              rw [placed_field_eq, ite_eq_right (Ne.symm hd0)]
            simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open i
        have hul : u ⟨s.val + (n + 3), by omega⟩ ≠ .I := by
          by_cases hdl : d = ⟨s.val + (n + 3), by omega⟩
          · rw [← hdl]
            have h2 : placed d (![axis a] : PauliWord 1) d = axis a := by rw [placed_field_eq, ite_eq_left rfl]
            dsimp only [u]; rw [PauliWord.combine, h2]; exact pauli_combine_ne_I_of_ne hsame
          · have h1 : placed s w ⟨s.val + (n + 3), by omega⟩ = axis j := by
              simpa [hwl] using atW (Fin.last (n + 3))
            have h2 : placed d (![axis a] : PauliWord 1) ⟨s.val + (n + 3), by omega⟩ = .I := by
              rw [placed_field_eq, ite_eq_right (Ne.symm hdl)]
            simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open j
        have hu : u.coeff Q = 0 :=
          hW u ⟨s, hsL, by omega, hu0⟩ ⟨s, ⟨s.val + (n + 3), by omega⟩, hu0, hul, by dsimp; omega⟩
        rw [termResponse]; exact mul_eq_zero_of_right _ hu
    · apply termResponse_disjoint_zero
      intro t
      by_cases ht : t = d
      · subst ht; exact Or.inl (outW t (by omega))
      · exact Or.inr (by rw [placed_field_eq, ite_eq_right ht])
  have hbond_other (a b : Fin 3) (d : Fin (N - 1))
      (hd1 : d.val ≠ s.val) (hd2 : d.val ≠ s.val + (n + 2)) :
      termResponse (·.coeff Q) (placed s w)
        (placed ⟨d.val, Nat.lt_of_lt_of_le d.isLt (Nat.sub_le N 1)⟩ (![axis a, axis b] : PauliWord 2)) = 0 := by
    have hdlt : d.val < N - 1 := d.isLt
    let dj : Fin N := ⟨d.val, Nat.lt_of_lt_of_le d.isLt (Nat.sub_le N 1)⟩
    have hdj2 : dj.val + 2 ≤ N := by dsimp [dj]; omega
    by_cases hdisj : d.val + 1 < s.val ∨ s.val + (n + 4) ≤ d.val
    · apply termResponse_disjoint_zero
      intro t
      by_cases ht : t.val = d.val ∨ t.val = d.val + 1
      · exact Or.inl (outW t (by omega))
      · refine Or.inr ?_; exact placed_bond_out dj hdj2 _ _ t (by dsimp [dj]; omega) (by dsimp [dj]; omega)
    · let u := (placed s w).combine (placed dj (![axis a, axis b] : PauliWord 2))
      have hu : u.coeff Q = 0 := by
        by_cases hL : d.val + 1 = s.val
        · have hu_l : u dj ≠ .I := by
            have h1 := outW dj (Or.inl (by dsimp [dj]; omega))
            have h2 : placed dj (![axis a, axis b] : PauliWord 2) dj = axis a := by
              exact placed_bond_0 dj hdj2 _ _
            simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open a
          have hu_r : u ⟨s.val + (n + 3), by omega⟩ ≠ .I := by
            have h1 : placed s w ⟨s.val + (n + 3), by omega⟩ = axis j := by
              simpa [hwl] using atW (Fin.last (n + 3))
            have h2 : placed dj (![axis a, axis b] : PauliWord 2) ⟨s.val + (n + 3), by omega⟩ = .I := by
              exact placed_bond_out dj hdj2 _ _ _ (by dsimp [dj]; omega) (by dsimp [dj]; omega)
            simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open j
          exact hW u ⟨⟨s.val + (n + 3), by omega⟩, by dsimp; omega, hsR, hu_r⟩
            ⟨dj, ⟨s.val + (n + 3), by omega⟩, hu_l, hu_r, by dsimp [dj]; omega⟩
        · by_cases hR : d.val = s.val + (n + 3)
          · have hu_l : u s ≠ .I := by
              have h1 : placed s w s = axis i := by
                simpa [Chain.offset_zero, hw0] using placed_at s w (by omega) 0
              have h2 : placed dj (![axis a, axis b] : PauliWord 2) s = .I := by
                exact placed_bond_out dj hdj2 _ _ _ (by dsimp [dj]; omega) (by dsimp [dj]; omega)
              simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open i
            have hu_r : u ⟨d.val + 1, by omega⟩ ≠ .I := by
              have h1 := outW ⟨d.val + 1, by omega⟩ (Or.inr (by dsimp; omega))
              have h2 : placed dj (![axis a, axis b] : PauliWord 2) ⟨d.val + 1, by omega⟩ = axis b := by
                exact placed_bond_1 dj hdj2 _ _ _ (by dsimp [dj])
              simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open b
            exact hW u ⟨s, hsL, by omega, hu_l⟩ ⟨s, ⟨d.val + 1, by omega⟩, hu_l, hu_r, by dsimp; omega⟩
          · -- strictly interior bond: s < d and d + 1 < s + n + 3
            have hu_l : u s ≠ .I := by
              have h1 : placed s w s = axis i := by
                simpa [Chain.offset_zero, hw0] using placed_at s w (by omega) 0
              have h2 : placed dj (![axis a, axis b] : PauliWord 2) s = .I := by
                exact placed_bond_out dj hdj2 _ _ _ (by dsimp [dj]; omega) (by dsimp [dj]; omega)
              simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open i
            have hu_r : u ⟨s.val + (n + 3), by omega⟩ ≠ .I := by
              have h1 : placed s w ⟨s.val + (n + 3), by omega⟩ = axis j := by
                simpa [hwl] using atW (Fin.last (n + 3))
              have h2 : placed dj (![axis a, axis b] : PauliWord 2) ⟨s.val + (n + 3), by omega⟩ = .I := by
                exact placed_bond_out dj hdj2 _ _ _ (by dsimp [dj]; omega) (by dsimp [dj]; omega)
              simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open j
            exact hW u ⟨s, hsL, by omega, hu_l⟩
              ⟨s, ⟨s.val + (n + 3), by omega⟩, hu_l, hu_r, by dsimp; omega⟩
      rw [termResponse]; exact mul_eq_zero_of_right _ hu
  -- Evaluate the two surviving bonds: d = s and d = s + n + 2
  have hleft_bond (a b : Fin 3) :
      termResponse (·.coeff Q) (placed s w)
        (placed s (![axis a, axis b] : PauliWord 2)) =
      if a = i then skew y (axis b) *
        entry Q (offset s 1) (y.combine (axis b)) (Fin.snoc mid z) (axis j) else 0 := by
    have hdj2 : s.val + 2 ≤ N := by omega
    by_cases hai : a = i
    · subst hai
      rw [ite_eq_left rfl]
      let p1 : PauliWord N := placed s w
      let p2 : PauliWord N := placed s (![axis a, axis b] : PauliWord 2)
      have hp_comb : p1.combine p2 =
          placed (offset s 1) (frame (y.combine (axis b)) (Fin.snoc mid z) (axis j)) := by
        funext t
        by_cases ht0 : t.val = s.val
        · have ht : t = s := Fin.ext ht0
          subst t
          have h1 : p1 s = axis a := by simpa [p1, Chain.offset_zero, hw0] using placed_at s w (by omega) 0
          have h2 : p2 s = axis a := by dsimp only [p2]; exact placed_bond_0 s hdj2 _ _
          have h3 : placed (offset s 1) (frame (y.combine (axis b)) (Fin.snoc mid z) (axis j)) s = .I := by
            rw [placed_on_interval (offset s 1) _ (by simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + 1 < N)]; omega)]
            exact dite_eq_right (by simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + 1 < N)])
          rw [PauliWord.combine, h1, h2, h3]; cases axis a <;> rfl
        · by_cases ht1 : t.val = s.val + 1
          · have h1 : p1 t = y := by
              have : t = ⟨s.val + 1, by omega⟩ := Fin.ext ht1
              rw [this]; simpa [p1, hw1] using atW 1
            have h2 : p2 t = axis b := by dsimp only [p2]; rw [placed_bond_eq s hdj2, ite_eq_right ht0, ite_eq_left ht1]
            have h3 : placed (offset s 1) (frame (y.combine (axis b)) (Fin.snoc mid z) (axis j)) t =
                y.combine (axis b) := by
              have : t = offset (offset s 1) (0 : Fin (n + 3)).val := Fin.ext (by simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + 1 < N), ht1])
              rw [this, placed_at (offset s 1) _ (by omega) 0]; rfl
            rw [PauliWord.combine, h1, h2, h3]
          · have h2 : p2 t = .I := by dsimp only [p2]; rw [placed_bond_eq s hdj2, ite_eq_right ht0, ite_eq_right ht1]
            rw [PauliWord.combine, h2, combine_I_r_open]
            by_cases hin : s.val + 2 ≤ t.val ∧ t.val < s.val + (n + 4)
            · have ht_eq : t = ⟨s.val + (t.val - s.val), by omega⟩ := Fin.ext (by dsimp; omega)
              have h1 : p1 t = w ⟨t.val - s.val, by omega⟩ := by
                conv_lhs => rw [ht_eq]; exact atW ⟨t.val - s.val, by omega⟩
              have ht_off : t = offset (offset s 1) (t.val - s.val - 1) := Fin.ext (by
                simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + 1 < N),
                  Nat.mod_eq_of_lt (by omega : s.val + 1 + (t.val - s.val - 1) < N)]; omega)
              have h3 : placed (offset s 1) (frame (y.combine (axis b)) (Fin.snoc mid z) (axis j)) t =
                  frame (y.combine (axis b)) (Fin.snoc mid z) (axis j) ⟨t.val - s.val - 1, by omega⟩ := by
                conv_lhs => rw [ht_off]
                exact placed_at (offset s 1) _ (by omega) ⟨t.val - s.val - 1, by omega⟩
              rw [h1, h3]
              have idx1 : (⟨t.val - s.val, by omega⟩ : Fin (n + 4)) =
                  (⟨t.val - s.val - 2, by omega⟩ : Fin (n + 2)).succ.succ := Fin.ext (by dsimp; omega)
              have idx2 : (⟨t.val - s.val - 1, by omega⟩ : Fin (n + 3)) =
                  (⟨t.val - s.val - 2, by omega⟩ : Fin (n + 2)).succ := Fin.ext (by dsimp; omega)
              rw [idx1, idx2]
              rfl
            · have h1 : p1 t = .I := outW t (by omega)
              have h3 : placed (offset s 1) (frame (y.combine (axis b)) (Fin.snoc mid z) (axis j)) t = .I := by
                rw [placed_on_interval (offset s 1) _ (by simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + 1 < N)]; omega)]
                exact dite_eq_right (by simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + 1 < N)]; omega)
              rw [h1, h3]
      have hph1 : p1.phase p2 = y.phase (axis b) := by
        rw [PauliWord.phase, Finset.prod_eq_single (⟨s.val + 1, by omega⟩ : Fin N)]
        · have h1 : p1 ⟨s.val + 1, by omega⟩ = y := by simpa [p1, hw1] using atW 1
          have h2 : p2 ⟨s.val + 1, by omega⟩ = axis b := by
            dsimp only [p2]
            exact placed_bond_1 s hdj2 _ _ _ rfl
          rw [h1, h2]
        · intro t _ hne
          by_cases ht0 : t.val = s.val
          · have ht : t = s := Fin.ext ht0; subst t
            have h1 : p1 s = axis a := by simpa [p1, Chain.offset_zero, hw0] using placed_at s w (by omega) 0
            have h2 : p2 s = axis a := by dsimp only [p2]; exact placed_bond_0 s hdj2 _ _
            rw [h1, h2]; cases axis a <;> rfl
          · have h2 : p2 t = .I := by
              dsimp only [p2]; rw [placed_bond_eq s hdj2, ite_eq_right ht0, ite_eq_right (fun h => hne (Fin.ext h))]
            rw [h2]; cases p1 _ <;> rfl
        · simp
      have hph2 : p2.phase p1 = (axis b).phase y := by
        rw [PauliWord.phase, Finset.prod_eq_single (⟨s.val + 1, by omega⟩ : Fin N)]
        · have h1 : p1 ⟨s.val + 1, by omega⟩ = y := by simpa [p1, hw1] using atW 1
          have h2 : p2 ⟨s.val + 1, by omega⟩ = axis b := by
            dsimp only [p2]
            exact placed_bond_1 s hdj2 _ _ _ rfl
          rw [h1, h2]
        · intro t _ hne
          by_cases ht0 : t.val = s.val
          · have ht : t = s := Fin.ext ht0; subst t
            have h1 : p1 s = axis a := by simpa [p1, Chain.offset_zero, hw0] using placed_at s w (by omega) 0
            have h2 : p2 s = axis a := by dsimp only [p2]; exact placed_bond_0 s hdj2 _ _
            rw [h1, h2]; cases axis a <;> rfl
          · have h2 : p2 t = .I := by
              dsimp only [p2]; rw [placed_bond_eq s hdj2, ite_eq_right ht0, ite_eq_right (fun h => hne (Fin.ext h))]
            rw [h2]; cases p1 _ <;> rfl
        · simp
      simp only [termResponse, p1, p2] at *
      rw [hph1, hph2, hp_comb]; rfl
    · rw [ite_eq_right hai]
      let u := (placed s w).combine (placed s (![axis a, axis b] : PauliWord 2))
      have hu0 : u s ≠ .I := by
        have h1 : placed s w s = axis i := by simpa [Chain.offset_zero, hw0] using placed_at s w (by omega) 0
        have h2 : placed s (![axis a, axis b] : PauliWord 2) s = axis a := by exact placed_bond_0 s hdj2 _ _
        dsimp only [u]; rw [PauliWord.combine, h1, h2]
        exact pauli_combine_ne_I_of_ne (fun h => hai ((axis_inj_open a i).mp h.symm))
      have hul : u ⟨s.val + (n + 3), by omega⟩ ≠ .I := by
        have h1 : placed s w ⟨s.val + (n + 3), by omega⟩ = axis j := by simpa [hwl] using atW (Fin.last (n + 3))
        have h2 : placed s (![axis a, axis b] : PauliWord 2) ⟨s.val + (n + 3), by omega⟩ = .I := by
          exact placed_bond_out s hdj2 _ _ _ (by dsimp; omega) (by dsimp; omega)
        simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open j
      have hu : u.coeff Q = 0 :=
        hW u ⟨s, hsL, by omega, hu0⟩ ⟨s, ⟨s.val + (n + 3), by omega⟩, hu0, hul, by dsimp; omega⟩
      rw [termResponse]; exact mul_eq_zero_of_right _ hu
  have hright_bond (a b : Fin 3) :
      termResponse (·.coeff Q) (placed s w)
        (placed ⟨s.val + (n + 2), by omega⟩ (![axis a, axis b] : PauliWord 2)) =
      if b = j then skew z (axis a) *
        entry Q s (axis i) (Fin.cons y mid) (z.combine (axis a)) else 0 := by
    let rj : Fin N := ⟨s.val + (n + 2), by omega⟩
    have hrj2 : rj.val + 2 ≤ N := by dsimp [rj]; omega
    by_cases hbj : b = j
    · subst hbj
      rw [ite_eq_left rfl]
      let p1 : PauliWord N := placed s w
      let p2 : PauliWord N := placed rj (![axis a, axis b] : PauliWord 2)
      have hp_comb : p1.combine p2 =
          placed s (frame (axis i) (Fin.cons y mid) (z.combine (axis a))) := by
        funext t
        by_cases ht1 : t.val = s.val + (n + 3)
        · have h1 : p1 t = axis b := by
            have : t = ⟨s.val + (n + 3), by omega⟩ := Fin.ext ht1
            rw [this]; simpa [p1, hwl] using atW (Fin.last (n + 3))
          have h2 : p2 t = axis b := by
            exact placed_bond_1 rj hrj2 _ _ _ (by dsimp [rj]; omega)
          have h3 : placed s (frame (axis i) (Fin.cons y mid) (z.combine (axis a))) t = .I := by
            rw [placed_on_interval s _ (by omega)]; exact dite_eq_right (by omega)
          rw [PauliWord.combine, h1, h2, h3]; cases axis b <;> rfl
        · by_cases ht0 : t.val = s.val + (n + 2)
          · have h1 : p1 t = z := by
              have : t = ⟨s.val + (n + 2), by omega⟩ := Fin.ext ht0
              rw [this]; simpa [p1, hwn2] using atW ⟨n + 2, by omega⟩
            have h2 : p2 t = axis a := by
              dsimp only [p2]; rw [show t = rj from Fin.ext ht0]; exact placed_bond_0 rj hrj2 _ _
            have h3 : placed s (frame (axis i) (Fin.cons y mid) (z.combine (axis a))) t =
                z.combine (axis a) := by
              have : t = offset s (Fin.last (n + 2)).val := Fin.ext (by simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + (n + 2) < N), ht0])
              rw [this, placed_at s _ (by omega) (Fin.last (n + 2))]
              simp [frame]
            rw [PauliWord.combine, h1, h2, h3]
          · have h2 : p2 t = .I := by
              dsimp only [p2]
              exact placed_bond_out rj hrj2 _ _ t (by dsimp [rj]; omega) (by dsimp [rj]; omega)
            rw [PauliWord.combine, h2, combine_I_r_open]
            by_cases hin : s.val ≤ t.val ∧ t.val < s.val + (n + 2)
            · have ht_eq : t = ⟨s.val + (t.val - s.val), by omega⟩ := Fin.ext (by dsimp; omega)
              have h1 : p1 t = w ⟨t.val - s.val, by omega⟩ := by
                conv_lhs => rw [ht_eq]; exact atW ⟨t.val - s.val, by omega⟩
              have ht_off : t = offset s (t.val - s.val) := Fin.ext (by
                simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + (t.val - s.val) < N)]; omega)
              have h3 : placed s (frame (axis i) (Fin.cons y mid) (z.combine (axis a))) t =
                  frame (axis i) (Fin.cons y mid) (z.combine (axis a)) ⟨t.val - s.val, by omega⟩ := by
                conv_lhs => rw [ht_off]
                exact placed_at s _ (by omega) ⟨t.val - s.val, by omega⟩
              rw [h1, h3]
              have hsn : w = Fin.snoc (Fin.snoc (Fin.cons (axis i) (Fin.cons y mid)) z) (axis b) := by
                simp only [w, Fin.cons_snoc_eq_snoc_cons]
              rw [hsn, frame_as_snoc]
              have idx1 : (⟨t.val - s.val, by omega⟩ : Fin (n + 4)) =
                  ((⟨t.val - s.val, by omega⟩ : Fin (n + 2)).castSucc).castSucc := Fin.ext rfl
              have idx2 : (⟨t.val - s.val, by omega⟩ : Fin (n + 3)) =
                  (⟨t.val - s.val, by omega⟩ : Fin (n + 2)).castSucc := Fin.ext rfl
              rw [idx1, idx2, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
            · have h1 : p1 t = .I := outW t (by omega)
              have h3 : placed s (frame (axis i) (Fin.cons y mid) (z.combine (axis a))) t = .I := by
                rw [placed_on_interval s _ (by omega)]; exact dite_eq_right (by omega)
              rw [h1, h3]
      have hph1 : p1.phase p2 = z.phase (axis a) := by
        rw [PauliWord.phase, Finset.prod_eq_single rj]
        · have h1 : p1 rj = z := by simpa [p1, rj, hwn2] using atW ⟨n + 2, by omega⟩
          have h2 : p2 rj = axis a := by dsimp only [p2]; exact placed_bond_0 rj hrj2 _ _
          rw [h1, h2]
        · intro t _ hne
          by_cases ht1 : t.val = s.val + (n + 3)
          · have h1 : p1 t = axis b := by
              have : t = ⟨s.val + (n + 3), by omega⟩ := Fin.ext ht1
              rw [this]; simpa [p1, hwl] using atW (Fin.last (n + 3))
            have h2 : p2 t = axis b := by
              exact placed_bond_1 rj hrj2 _ _ _ (by dsimp [rj]; omega)
            rw [h1, h2]; cases axis b <;> rfl
          · have h2 : p2 t = .I := by
              dsimp only [p2]
              exact placed_bond_out rj hrj2 _ _ t (fun h => hne (Fin.ext h)) (by dsimp [rj]; omega)
            rw [h2]; cases p1 _ <;> rfl
        · simp
      have hph2 : p2.phase p1 = (axis a).phase z := by
        rw [PauliWord.phase, Finset.prod_eq_single rj]
        · have h1 : p1 rj = z := by simpa [p1, rj, hwn2] using atW ⟨n + 2, by omega⟩
          have h2 : p2 rj = axis a := by dsimp only [p2]; exact placed_bond_0 rj hrj2 _ _
          rw [h1, h2]
        · intro t _ hne
          by_cases ht1 : t.val = s.val + (n + 3)
          · have h1 : p1 t = axis b := by
              have : t = ⟨s.val + (n + 3), by omega⟩ := Fin.ext ht1
              rw [this]; simpa [p1, hwl] using atW (Fin.last (n + 3))
            have h2 : p2 t = axis b := by
              exact placed_bond_1 rj hrj2 _ _ _ (by dsimp [rj]; omega)
            rw [h1, h2]; cases axis b <;> rfl
          · have h2 : p2 t = .I := by
              dsimp only [p2]
              exact placed_bond_out rj hrj2 _ _ t (fun h => hne (Fin.ext h)) (by dsimp [rj]; omega)
            rw [h2]; cases p1 _ <;> rfl
        · simp
      simp only [termResponse, p1, p2] at *
      rw [hph1, hph2, hp_comb]; rfl
    · rw [ite_eq_right hbj]
      let u := (placed s w).combine (placed rj (![axis a, axis b] : PauliWord 2))
      have hu0 : u s ≠ .I := by
        have h1 : placed s w s = axis i := by simpa [Chain.offset_zero, hw0] using placed_at s w (by omega) 0
        have h2 : placed rj (![axis a, axis b] : PauliWord 2) s = .I := by
          exact placed_bond_out rj hrj2 _ _ _ (by dsimp [rj]; omega) (by dsimp [rj]; omega)
        simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open i
      have hul : u ⟨s.val + (n + 3), by omega⟩ ≠ .I := by
        have h1 : placed s w ⟨s.val + (n + 3), by omega⟩ = axis j := by simpa [hwl] using atW (Fin.last (n + 3))
        have h2 : placed rj (![axis a, axis b] : PauliWord 2) ⟨s.val + (n + 3), by omega⟩ = axis b := by
          exact placed_bond_1 rj hrj2 _ _ _ (by dsimp [rj]; omega)
        dsimp only [u]; rw [PauliWord.combine, h1, h2]
        exact pauli_combine_ne_I_of_ne (fun h => hbj ((axis_inj_open b j).mp h.symm))
      have hu : u.coeff Q = 0 :=
        hW u ⟨s, hsL, by omega, hu0⟩ ⟨s, ⟨s.val + (n + 3), by omega⟩, hu0, hul, by dsimp; omega⟩
      rw [termResponse]; exact mul_eq_zero_of_right _ hu
  have hsum_fields : (∑ a : Fin 3, (p.b a : ℂ) *
      ∑ d : Fin N, termResponse (·.coeff Q) (placed s w) (placed d (![axis a] : PauliWord 1))) = 0 := by
    apply Finset.sum_eq_zero; intro a _
    rw [Finset.sum_eq_zero (fun d _ => hfields_zero a d), mul_zero]
  rw [hsum_fields, add_zero] at eq
  have hsum_bonds (a b : Fin 3) :
      (∑ d : Fin (N - 1), termResponse (·.coeff Q) (placed s w)
        (placed ⟨d.val, by omega⟩ (![axis a, axis b] : PauliWord 2))) =
      termResponse (·.coeff Q) (placed s w) (placed s (![axis a, axis b] : PauliWord 2)) +
      termResponse (·.coeff Q) (placed s w)
        (placed ⟨s.val + (n + 2), by omega⟩ (![axis a, axis b] : PauliWord 2)) := by
    let d1 : Fin (N - 1) := ⟨s.val, by omega⟩
    let d2 : Fin (N - 1) := ⟨s.val + (n + 2), by omega⟩
    have hne : d1 ≠ d2 := by intro h; have := congrArg Fin.val h; dsimp [d1, d2] at this; omega
    rw [← Finset.sum_subset (s₁ := {d1, d2}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
    · intro d _ hd
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      exact hbond_other a b d (fun h => hd.1 (Fin.ext h)) (fun h => hd.2 (Fin.ext h))
  simp only [hsum_bonds, hleft_bond, hright_bond, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero] at eq
  simpa [Finset.sum_ite_irrel, ← mul_assoc] using eq

private lemma open_rank_one_transfer {N n L R : ℕ} (hN : 2 ≤ N)
    (c d s t g : ℝ) {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (hamiltonian .openFree (canonical c d s t g) N) Q)
    (hW : WindowRangeLE Q L R (n + 3))
    (pos : Fin N) (hpL : L ≤ pos.val) (hpR : pos.val + (n + 3) ≤ R) (hpN : pos.val + (n + 4) ≤ N)
    (i j : Fin 3) (y z : Pauli) (mid : PauliWord n) :
    ((![d, 0, c] i : ℝ) : ℂ) * skew y .Z *
        entry Q (offset pos 1) (y.combine .Z) (Fin.snoc mid z) (axis j) +
      (if j = 2 then (d : ℂ) * skew z .X * entry Q pos (axis i) (Fin.cons y mid) (z.combine .X) +
        (c : ℂ) * skew z .Z * entry Q pos (axis i) (Fin.cons y mid) (z.combine .Z) else 0) = 0 := by
  have eq := open_transfer_equation hN (canonical c d s t g) hc hW pos hpL hpR hpN i j y z mid
  fin_cases i <;> fin_cases j <;>
    first | (simp [axis]; done) | simpa [canonical, axis, Fin.sum_univ_three] using eq

private lemma open_endpoint_shape {N n L R : ℕ} (hN : 2 ≤ N)
    (c d s t g : ℝ) (hd : d ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (hamiltonian .openFree (canonical c d s t g) N) Q)
    (hW : WindowRangeLE Q L R (n + 3))
    (pos : Fin N) (hpL : L + 1 ≤ pos.val) (hpR : pos.val + (n + 3) ≤ R) (hpN : pos.val + (n + 4) ≤ N)
    (w : PauliWord (n + 1)) :
    Shape c d (fun x z => entry Q pos x w z) := by
  let prev : Fin N := ⟨pos.val - 1, by omega⟩
  have back : offset prev 1 = pos :=
    Fin.ext (by simp [prev, Chain.offset, Nat.mod_eq_of_lt (by omega : pos.val - 1 + 1 < N)]; omega)
  have atRight : Fin.snoc (Fin.init w) (w (Fin.last n)) = w := Fin.snoc_init_self w
  have atLeft : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
  have NZ : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have dropLeft (j : Fin 3) (hj : j ≠ 2) (y : Pauli) :
      (d : ℂ) * skew y .Z * entry Q pos (y.combine .Z) w (axis j) = 0 := by
    simpa [hj, atRight, back] using
      open_rank_one_transfer hN c d s t g hc hW prev (by dsimp [prev]; omega)
        (by dsimp [prev]; omega) (by dsimp [prev]; omega) 0 j y (w (Fin.last n)) (Fin.init w)
  have minusI : -Complex.I - Complex.I ≠ 0 := by
    intro zero; have eq := congrArg Complex.im zero; norm_num at eq
  have plusI : Complex.I - -Complex.I ≠ 0 := by
    intro zero; have eq := congrArg Complex.im zero; norm_num at eq
  have noX (j : Fin 3) (hj : j ≠ 2) : entry Q pos .X w (axis j) = 0 := by
    have eq := dropLeft j hj .Y
    exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero NZ plusI)
  have noY (j : Fin 3) (hj : j ≠ 2) : entry Q pos .Y w (axis j) = 0 := by
    have eq := dropLeft j hj .X
    exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero NZ minusI)
  have xx := noX 0 (by decide)
  have xy := noX 1 (by decide)
  have yx := noY 0 (by decide)
  have yy := noY 1 (by decide)
  change entry Q pos .X w .X = 0 at xx
  change entry Q pos .X w .Y = 0 at xy
  change entry Q pos .Y w .X = 0 at yx
  change entry Q pos .Y w .Y = 0 at yy
  have right (i : Fin 3) (z : Pauli) :=
    open_rank_one_transfer hN c d s t g hc hW pos (by omega) hpR hpN i 2 (w 0) z (Fin.tail w)
  simp only [atLeft, ↓reduceIte] at right
  have yz : entry Q pos .Y w .Z = 0 := by
    have eq := right 1 .Y
    simpa [axis, skew, Pauli.phase, Pauli.combine, yx, hd, minusI] using eq
  have parallel (z : Pauli) :
      (d : ℂ) * skew z .X * ((c : ℂ) * entry Q pos .X w (z.combine .X) - (d : ℂ) * entry Q pos .Z w (z.combine .X)) +
      (c : ℂ) * skew z .Z * ((c : ℂ) * entry Q pos .X w (z.combine .Z) - (d : ℂ) * entry Q pos .Z w (z.combine .Z)) = 0 := by
    have ex := right 0 z
    have ez := right 2 z
    simp [axis] at ex ez
    linear_combination (c : ℂ) * ex - (d : ℂ) * ez
  have zy : entry Q pos .Z w .Y = 0 := by
    have eq := parallel .Z
    simpa [skew, Pauli.phase, Pauli.combine, xy, plusI, hd] using eq
  have zz : (d : ℂ) * entry Q pos .Z w .Z = (c : ℂ) * (entry Q pos .X w .Z + entry Q pos .Z w .X) := by
    have eq := parallel .Y
    simp only [skew, Pauli.phase, Pauli.combine, sub_neg_eq_add, xx, mul_zero, zero_sub, mul_neg] at eq
    apply (mul_left_injective₀ (mul_ne_zero NZ (show (2 : ℂ) * Complex.I ≠ 0 by norm_num)))
    linear_combination eq
  exact ⟨xx, xy, yx, yy, yz, zy, zz⟩

private lemma open_row_edges {N n L R : ℕ} (hN : 2 ≤ N)
    (c d s t g : ℝ) {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (hamiltonian .openFree (canonical c d s t g) N) Q)
    (hW : WindowRangeLE Q L R (n + 3))
    (pos : Fin N) (hpL : L ≤ pos.val) (hpR : pos.val + (n + 2) ≤ R) (hpN : pos.val + (n + 3) ≤ N)
    (x y : Pauli) (hx : x ≠ .I) (hy : y ≠ .I) (w : PauliWord (n + 1)) :
    action (canonical c d s t g) (fun u => entry Q pos x u y) w +
      edges c d s t g (entry Q pos) x y w = 0 := by
  have z := open_open_equation hN (canonical c d s t g) hc hW pos hpL hpR hpN
    (frame x w y) (by simpa using hx) (by simpa using hy)
  rw [action_frame] at z
  simpa [canonical, axis, Fin.sum_univ_three, edges, RankOnePeriodic.L, RankOnePeriodic.R, F, entry, skew,
    leftResponse, rightResponse, add_assoc] using z

/-! ### Section 3: Interior reverse and forward elimination (`open_interior_drop`) -/

private lemma open_reverse_zero {N n L R : ℕ} (hN : 2 ≤ N)
    (c d s t g : ℝ) (hd : d ≠ 0) (hs : s ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (hamiltonian .openFree (canonical c d s t g) N) Q)
    (hW : WindowRangeLE Q L R (n + 3))
    (pos : Fin N) (hpL : L + 1 ≤ pos.val) (hpR : pos.val + (n + 3) ≤ R) (hpN : pos.val + (n + 4) ≤ N)
    (w : PauliWord (n + 1)) :
    entry Q pos .Z w .X = 0 := by
  have both (u : PauliWord (n + 1)) :
      action (canonical c d s t g) (fun v => entry Q pos .Z v .X) u = 0 ∧
      axisSum (fun v => entry Q pos .Z v .X) u = (-2 * (s : ℂ)) * entry Q pos .Z u .X := by
    let sh := open_endpoint_shape hN c d s t g hd hc hW pos hpL hpR hpN
    have YX := open_row_edges hN c d s t g hc hW pos (by omega) (by omega) (by omega) .Y .X (by decide) (by decide) u
    have ZX := open_row_edges hN c d s t g hc hW pos (by omega) (by omega) (by omega) .Z .X (by decide) (by decide) u
    have XX := open_row_edges hN c d s t g hc hW pos (by omega) (by omega) (by omega) .X .X (by decide) (by decide) u
    have yx : (fun v : PauliWord (n + 1) => entry Q pos .Y v .X) = fun _ => 0 := funext fun v => (sh v).yx
    have xx : (fun v : PauliWord (n + 1) => entry Q pos .X v .X) = fun _ => 0 := funext fun v => (sh v).xx
    have nz : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
    rw [yx, action_zero, zero_add, edges_anticommutator c d s t g _ sh] at YX
    rw [xx, action_zero, zero_add] at XX
    have none := edges_reverse c d s t g (entry Q pos) sh u
    rw [XX, mul_zero, sub_zero] at none
    rw [(mul_eq_zero.mp none).resolve_left nz, add_zero] at ZX
    refine ⟨ZX, ?_⟩
    have pure := (mul_eq_zero.mp YX).resolve_left (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) nz)
    linear_combination pure
  let M := synthesize (fun u : PauliWord (n + 1) => entry Q pos .Z u .X)
  let H := nativeSegment (n := n) (canonical c d s t g)
  have hcomm : H * M = M * H := by
    apply sub_eq_zero.mp
    apply eq_of_coeff_eq
    intro u
    dsimp only [H, M]; simpa only [coeff_native_comm, PauliWord.coeff_zero] using (both u).1
  have hanti : (firstZ n).matrix * M + M * (firstZ n).matrix = ((-2 * s : ℝ) : ℂ) • M := by
    apply eq_of_coeff_eq
    intro u
    dsimp only [M]; simpa only [coeff_firstZ_anti, PauliWord.coeff_smul, coeff_synthesize, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_ofNat] using (both u).2
  have comm := congrArg (spinBasis (n + 1)) hcomm
  have bound := congrArg (spinBasis (n + 1)) hanti
  dsimp only [H] at comm; simp only [map_mul, native_in_spin_basis] at comm
  simp only [map_add, map_mul, map_smul, first_axis] at bound
  have none := RankOneOpen.eq_zero_of_open_equations (m := n + 1) (Nat.succ_pos n) s t g c d hs hd
    (spinBasis (n + 1) M) comm bound
  have original : M = 0 := (spinBasis (n + 1)).injective (by simpa only [map_zero] using none)
  have eq := congrArg w.coeff original
  simpa only [M, coeff_synthesize, PauliWord.coeff_zero] using eq

private lemma open_forward_transfer {N n L R : ℕ} (hN : 2 ≤ N)
    (c d s t g : ℝ) (hd : d ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (hamiltonian .openFree (canonical c d s t g) N) Q)
    (hW : WindowRangeLE Q L R (n + 3))
    (pos : Fin N) (hpL : L + 1 ≤ pos.val) (hpR : pos.val + (n + 4) ≤ R) (hpN : pos.val + (n + 5) ≤ N)
    (y z : Pauli) (mid : PauliWord n) :
    (if y = .Y then entry Q (offset pos 1) .X (Fin.snoc mid z) .Z else 0) =
    (if z = .Y then entry Q pos .X (Fin.cons y mid) .Z else 0) := by
  have row := open_rank_one_transfer hN c d s t g hc hW pos (by omega) (by omega) (by omega) 0 2 y z mid
  change (d : ℂ) * skew y .Z * entry Q (offset pos 1) (y.combine .Z) (Fin.snoc mid z) .Z +
    ((d : ℂ) * skew z .X * entry Q pos .X (Fin.cons y mid) (z.combine .X) +
     (c : ℂ) * skew z .Z * entry Q pos .X (Fin.cons y mid) (z.combine .Z)) = 0 at row
  have hoff_val : (offset pos 1).val = pos.val + 1 :=
    Nat.mod_eq_of_lt (by omega : pos.val + 1 < N)
  have yz : entry Q (offset pos 1) .Y (Fin.snoc mid z) .Z = 0 :=
    (open_endpoint_shape hN c d s t g hd hc hW (offset pos 1)
      (by rw [hoff_val]; omega) (by rw [hoff_val]; omega) (by rw [hoff_val]; omega) (Fin.snoc mid z)).yz
  have front := open_endpoint_shape hN c d s t g hd hc hW pos hpL (by omega) (by omega) (Fin.cons y mid)
  have xx : entry Q pos .X (Fin.cons y mid) .X = 0 := front.xx
  have xy : entry Q pos .X (Fin.cons y mid) .Y = 0 := front.xy
  have nz : (d : ℂ) * (2 * Complex.I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) (by norm_num)
  apply mul_left_injective₀ nz
  cases y <;> cases z <;>
    simp only [skew, Pauli.phase, Pauli.combine, eq_self, ↓reduceIte, reduceCtorEq, xx, xy, yz,
      zero_mul, mul_zero, sub_self, zero_add, add_zero] at row ⊢ <;>
    linear_combination row

private lemma snoc_allY (n : ℕ) : Fin.snoc (allY n) .Y = allY (n + 1) := by
  funext i; refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp [allY]

private lemma cons_allY (n : ℕ) : Fin.cons .Y (allY n) = allY (n + 1) := by
  funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp [allY]

/-- On an open interior interval, every non-`allY` forward entry vanishes by shifting right. -/
private lemma open_forward_nonAllY {N n L R : ℕ} (hN : 2 ≤ N)
    (c d s t g : ℝ) (hd : d ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (hamiltonian .openFree (canonical c d s t g) N) Q)
    (hW : WindowRangeLE Q L R (n + 3))
    (j : ℕ) (hj : j < n + 1) :
    ∀ (pos : Fin N), L + 1 ≤ pos.val → pos.val + j + (n + 4) ≤ R → pos.val + j + (n + 5) ≤ N →
      ∀ (w : PauliWord (n + 1)), w ⟨j, hj⟩ ≠ .Y → entry Q pos .X w .Z = 0 := by
  induction j with
  | zero =>
    intro pos hpL hpR hpN w hw0
    have hw0' : w 0 ≠ .Y := hw0
    have eq := open_forward_transfer hN c d s t g hd hc hW pos hpL (by omega) (by omega)
      (w 0) .Y (Fin.tail w)
    rw [ite_eq_right hw0', ite_eq_left rfl, Fin.cons_self_tail] at eq
    exact eq.symm
  | succ j ih =>
    intro pos hpL hpR hpN w hwj
    by_cases hw0 : w 0 = .Y
    · have eq := open_forward_transfer hN c d s t g hd hc hW pos hpL (by omega) (by omega)
        .Y .Y (Fin.tail w)
      rw [ite_eq_left rfl, ite_eq_left rfl, ← hw0, Fin.cons_self_tail] at eq
      rw [← eq]
      have hoff : (offset pos 1).val = pos.val + 1 := Nat.mod_eq_of_lt (by omega : pos.val + 1 < N)
      apply ih (by omega) (offset pos 1) (by rw [hoff]; omega) (by rw [hoff]; omega) (by rw [hoff]; omega)
      have hidx : (⟨j, by omega⟩ : Fin (n + 1)) = (⟨j, by omega⟩ : Fin n).castSucc := rfl
      rw [hidx, Fin.snoc_castSucc]
      exact hwj
    · have eq := open_forward_transfer hN c d s t g hd hc hW pos hpL (by omega) (by omega)
        (w 0) .Y (Fin.tail w)
      rw [ite_eq_right hw0, ite_eq_left rfl, Fin.cons_self_tail] at eq
      exact eq.symm

private lemma open_forward_const {N n L R : ℕ} (hN : 2 ≤ N)
    (c d s t g : ℝ) (hd : d ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (hamiltonian .openFree (canonical c d s t g) N) Q)
    (hW : WindowRangeLE Q L R (n + 3))
    (p₁ p₂ : Fin N) (hle : p₁.val ≤ p₂.val)
    (hp1L : L + 1 ≤ p₁.val) (hp2R : p₂.val + (n + 3) ≤ R) (hp2N : p₂.val + (n + 4) ≤ N) :
    entry Q p₁ .X (allY (n + 1)) .Z = entry Q p₂ .X (allY (n + 1)) .Z := by
  obtain ⟨k, hk⟩ : ∃ k, p₂.val = p₁.val + k := ⟨p₂.val - p₁.val, by omega⟩
  induction k generalizing p₂ with
  | zero =>
    have : p₁ = p₂ := Fin.ext (by omega)
    subst this; rfl
  | succ k ih =>
    let prev : Fin N := ⟨p₁.val + k, by omega⟩
    have hstep : offset prev 1 = p₂ :=
      Fin.ext (by simp [prev, Chain.offset, Nat.mod_eq_of_lt (by omega : p₁.val + k + 1 < N)]; omega)
    have htr := open_forward_transfer hN c d s t g hd hc hW prev
      (by dsimp [prev]; omega) (by dsimp [prev]; omega) (by dsimp [prev]; omega) .Y .Y (allY n)
    rw [ite_eq_left rfl, ite_eq_left rfl, hstep, snoc_allY, cons_allY] at htr
    exact (ih prev (by dsimp [prev]; omega) (by dsimp [prev]; omega) (by dsimp [prev]; omega) rfl).trans htr.symm

private lemma open_forward_shape {N n L R : ℕ} (hN : 2 ≤ N)
    (c d s t g : ℝ) (hd : d ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (hamiltonian .openFree (canonical c d s t g) N) Q)
    (hW : WindowRangeLE Q L R (n + 3))
    (ref pos : Fin N) (hle : ref.val ≤ pos.val)
    (hrefL : L + 1 ≤ ref.val) (hpR : pos.val + (2 * n + 4) ≤ R) (hpN : pos.val + (2 * n + 5) ≤ N)
    (w : PauliWord (n + 1)) :
    entry Q pos .X w .Z = if w = allY (n + 1) then entry Q ref .X (allY (n + 1)) .Z else 0 := by
  by_cases hall : w = allY (n + 1)
  · rw [ite_eq_left hall, hall]
    exact (open_forward_const hN c d s t g hd hc hW ref pos hle hrefL (by omega) (by omega)).symm
  · rw [ite_eq_right hall]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hall
    exact open_forward_nonAllY hN c d s t g hd hc hW j.val j.isLt pos
      (by omega) (by have := j.isLt; omega) (by have := j.isLt; omega) w hj

private lemma open_alpha_at {N n L R : ℕ} (hN : 2 ≤ N)
    (c d s t g : ℝ) (hd : d ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (hamiltonian .openFree (canonical c d s t g) N) Q)
    (hW : WindowRangeLE Q L R (n + 3))
    (ref pos : Fin N) (hle : ref.val + 1 ≤ pos.val)
    (hrefL : L + 1 ≤ ref.val) (hpR : pos.val + (n + 3) ≤ R) (hpN : pos.val + (n + 4) ≤ N) :
    alpha Q pos n = (s : ℂ) * entry Q ref .X (allY (n + 1)) .Z := by
  let pred : Fin N := ⟨pos.val - 1, by omega⟩
  have move : offset pred 1 = pos :=
    Fin.ext (by simp [pred, Chain.offset, Nat.mod_eq_of_lt (by omega : pos.val - 1 + 1 < N)]; omega)
  have sh := open_endpoint_shape hN c d s t g hd hc hW pred
    (by dsimp [pred]; omega) (by dsimp [pred]; omega) (by dsimp [pred]; omega)
  have input := open_row_edges hN c d s t g hc hW pred
    (by dsimp [pred]; omega) (by dsimp [pred]; omega) (by dsimp [pred]; omega)
    .X .Y (by decide) (by decide) (allY (n + 1))
  have vanish : (fun u : PauliWord (n + 1) => entry Q pred .X u .Y) = fun _ => 0 :=
    funext fun u => (sh u).xy
  rw [vanish, action_zero, zero_add, edges_xy c d s t g _ sh (allY (n + 1)) rfl] at input
  have nz : (d : ℂ) * (2 * Complex.I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) (by norm_num)
  have link := sub_eq_zero.mp ((mul_eq_zero.mp input).resolve_left nz)
  rw [entry_left_I _ _ _ _ (by omega), move, ← Fin.cons_snoc_eq_snoc_cons] at link
  change (placed pos (Fin.cons .X (Fin.snoc (allY n) .Y))).coeff Q = _ at link
  rw [snoc_allY] at link
  have hconst := open_forward_const hN c d s t g hd hc hW ref pred
    (by dsimp [pred]; omega) hrefL (by dsimp [pred]; omega) (by dsimp [pred]; omega)
  exact link.trans (congrArg (fun z => (s : ℂ) * z) hconst.symm)

private lemma open_defect_equation {N n L R : ℕ} (hN : 2 ≤ N)
    (c d s t g : ℝ) (hd : d ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (hamiltonian .openFree (canonical c d s t g) N) Q)
    (hW : WindowRangeLE Q L R (n + 3))
    (ref pos : Fin N) (hle : ref.val ≤ pos.val)
    (hrefL : L + 1 ≤ ref.val) (hpR : pos.val + (2 * n + 4) ≤ R) (hpN : pos.val + (2 * n + 5) ≤ N)
    (i : Fin (n + 1)) :
    let w := oneZ i
    ((s * d : ℝ) : ℂ) * entry Q ref .X (allY (n + 1)) .Z +
      (if i = 0 then 0 else lowerPair Q (offset pos 1) c d (Fin.tail w)) +
      (if i = Fin.last n then (d : ℂ) * alpha Q pos n else -lowerPair Q pos c d (Fin.init w)) = 0 := by
  classical
  let A := entry Q ref .X (allY (n + 1)) .Z
  let w := oneZ i
  have sh := open_endpoint_shape hN c d s t g hd hc hW pos (by omega) (by omega) (by omega)
  have xz := open_row_edges hN c d s t g hc hW pos (by omega) (by omega) (by omega) .X .Z (by decide) (by decide) w
  have xx := open_row_edges hN c d s t g hc hW pos (by omega) (by omega) (by omega) .X .X (by decide) (by decide) w
  have absent : (fun u : PauliWord (n + 1) => entry Q pos .X u .X) = fun _ => 0 := funext fun u => (sh u).xx
  have forward : (fun u : PauliWord (n + 1) => entry Q pos .X u .Z) = uniformCoeff A :=
    funext fun u => open_forward_shape hN c d s t g hd hc hW ref pos hle hrefL hpR hpN u
  rw [absent, action_zero, zero_add] at xx
  rw [forward, oneZ_action] at xz
  have eq := edges_forward c d s t g (entry Q pos) sh w
  rw [xx, mul_zero, sub_zero, show edges c d s t g (entry Q pos) .X .Z w = -(((s * d : ℝ) : ℂ) * (2 * Complex.I) * A) by
    linear_combination xz] at eq
  have left (h : i ≠ 0) : w 0 = .Y := by simp [w, oneZ, allY, Ne.symm h]
  have right (h : i ≠ Fin.last n) : w (Fin.last n) = .Y := by simp [w, oneZ, allY, Ne.symm h]
  have l (y : Pauli) :
      entry Q pos .I (Fin.cons .X (Fin.tail w)) y =
      (placed (offset pos 1) (frame .X (Fin.tail w) y)).coeff Q := by
    rw [entry_left_I _ _ _ _ (by omega), frame_as_snoc]
  have r (y : Pauli) :
      entry Q pos .X (Fin.snoc (Fin.init w) y) .I =
      (placed pos (frame .X (Fin.init w) y)).coeff Q := by
    rw [entry_right_I _ _ _ _ (by omega), frame]
  have rightmost (h : i = Fin.last n) : Fin.snoc (Fin.init w) .Y = allY (n + 1) := by
    have inh : Fin.init w = allY n := by
      funext a
      have ne : a.castSucc ≠ i := by rw [h]; exact Fin.castSucc_ne_last a
      simp [Fin.init, w, oneZ, allY, Function.update_of_ne ne]
    rw [inh, snoc_allY]
  have newAlpha (h : i = Fin.last n) : entry Q pos .X (Fin.snoc (Fin.init w) .Y) .I = alpha Q pos n := by
    rw [rightmost h, entry_right_I _ _ _ _ (by omega)]; rfl
  have nz : (d : ℂ) * (2 * Complex.I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) (by norm_num)
  apply mul_left_injective₀ nz
  dsimp only
  change ((((s * d : ℝ) : ℂ) * A + (if i = 0 then 0 else lowerPair Q (offset pos 1) c d (Fin.tail w))) +
    (if i = Fin.last n then (d : ℂ) * alpha Q pos n else -lowerPair Q pos c d (Fin.init w))) * _ = _
  by_cases first : i = 0 <;> by_cases last : i = Fin.last n
  all_goals
    first | rw [ite_eq_left first] | rw [ite_eq_right first]
    first | rw [ite_eq_left last] | rw [ite_eq_right last]
    first | have head : w 0 = .Z := by simp [w, oneZ, first] | have head := left first
    first | have tail : w (Fin.last n) = .Z := by simp [w, oneZ, last] | have tail := right last
    simp only [head, tail, skew, Pauli.phase, Pauli.combine, l, r,
      sub_self, zero_mul, mul_zero, zero_add, add_zero, A, lowerPair] at eq ⊢
    try rw [← r, newAlpha last] at eq
    linear_combination -eq

private lemma truncate_first_open {n} (i : Fin n) : Fin.tail (oneZ i.succ) = oneZ i := by
  funext j
  by_cases same : j = i
  · subst j; simp [Fin.tail, oneZ]
  · have ne : j.succ ≠ i.succ := fun e => same (Fin.succ_injective _ e)
    simp [Fin.tail, oneZ, allY, Function.update_of_ne same, Function.update_of_ne ne]

private lemma truncate_last_open {n} (i : Fin n) : Fin.init (oneZ i.castSucc) = oneZ i := by
  funext j
  by_cases same : j = i
  · subst j; simp [Fin.init, oneZ]
  · have ne : j.castSucc ≠ i.castSucc := fun e => same (Fin.ext (congrArg (fun q : Fin (n + 1) => q.val) e))
    simp [Fin.init, oneZ, allY, Function.update_of_ne same, Function.update_of_ne ne]

private lemma open_forward_zero {N n L R : ℕ} (hN : 2 ≤ N)
    (c d s t g : ℝ) (hd : d ≠ 0) (hs : s ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (hamiltonian .openFree (canonical c d s t g) N) Q)
    (hW : WindowRangeLE Q L R (n + 3))
    (pos : Fin N) (hpL : L + 2 ≤ pos.val) (hpR : pos.val + (3 * n + 5) ≤ R) (hpN : pos.val + (3 * n + 6) ≤ N)
    (w : PauliWord (n + 1)) :
    entry Q pos .X w .Z = 0 := by
  classical
  let ref : Fin N := ⟨pos.val - 1, by omega⟩
  let A := entry Q ref .X (allY (n + 1)) .Z
  let B := ((s * d : ℝ) : ℂ) * A
  have hrow (j : Fin N) (hj1 : ref.val ≤ j.val) (hj2 : j.val + (2 * n + 4) ≤ R) (hj3 : j.val + (2 * n + 5) ≤ N)
      (i : Fin (n + 1)) :
      B + (if i = 0 then 0 else lowerPair Q (offset j 1) c d (Fin.tail (oneZ i))) +
        (if i = Fin.last n then (d : ℂ) * alpha Q j n else -lowerPair Q j c d (Fin.init (oneZ i))) = 0 :=
    open_defect_equation hN c d s t g hd hc hW ref j hj1 (by dsimp [ref]; omega) hj2 hj3 i
  have interior (k : ℕ) (bound : k < n) :
      ∀ (j : Fin N), ref.val ≤ j.val → j.val + k + (2 * n + 4) ≤ R → j.val + k + (2 * n + 5) ≤ N →
        lowerPair Q j c d (oneZ (⟨k, bound⟩ : Fin n)) = ((k : ℂ) + 1) * B := by
    induction k with
    | zero =>
      intro j hj1 hj2 hj3
      let i : Fin n := ⟨0, bound⟩
      have eq := hrow j hj1 (by omega) (by omega) i.castSucc
      rw [ite_eq_left (show i.castSucc = 0 from Fin.ext rfl), ite_eq_right (Fin.castSucc_ne_last i),
        truncate_last_open] at eq
      change lowerPair Q j c d (oneZ i) = _
      push_cast; linear_combination -eq
    | succ k ih =>
      intro j hj1 hj2 hj3
      let i : Fin n := ⟨k + 1, bound⟩
      let previous : Fin n := ⟨k, by omega⟩
      have other : i.castSucc ≠ 0 := by intro z; have e := congrArg Fin.val z; change k + 1 = 0 at e; omega
      have eq := hrow j hj1 (by omega) (by omega) i.castSucc
      rw [ite_eq_right other, ite_eq_right (Fin.castSucc_ne_last i), truncate_last_open] at eq
      have prior : Fin.tail (oneZ i.castSucc) = oneZ previous := truncate_first_open previous
      have hoff : (offset j 1).val = j.val + 1 := Nat.mod_eq_of_lt (by omega : j.val + 1 < N)
      rw [prior, ih (by omega) (offset j 1) (by rw [hoff]; omega) (by rw [hoff]; omega) (by rw [hoff]; omega)] at eq
      change lowerPair Q j c d (oneZ i) = _
      push_cast; linear_combination -eq
  have leftTerm (i : Fin (n + 1)) :
      (if i = 0 then 0 else lowerPair Q (offset pos 1) c d (Fin.tail (oneZ i))) = (i.val : ℂ) * B := by
    refine Fin.cases ?_ (fun prev => ?_) i
    · simp
    · have hoff : (offset pos 1).val = pos.val + 1 := Nat.mod_eq_of_lt (by omega : pos.val + 1 < N)
      rw [ite_eq_right (Fin.succ_ne_zero prev), truncate_first_open,
        interior prev.val prev.isLt (offset pos 1) (by rw [hoff]; dsimp [ref]; omega)
          (by rw [hoff]; have := prev.isLt; omega) (by rw [hoff]; have := prev.isLt; omega)]
      simp
  have last := hrow pos (by dsimp [ref]; omega) (by omega) (by omega) (Fin.last n)
  rw [leftTerm, ite_eq_left rfl,
    open_alpha_at hN c d s t g hd hc hW ref pos (by dsimp [ref]; omega) (by dsimp [ref]; omega) (by omega) (by omega)] at last
  have vanishes : ((n : ℂ) + 2) * B = 0 := by
    change B + (n : ℂ) * B + (d : ℂ) * ((s : ℂ) * A) = 0 at last
    dsimp [B] at last ⊢; push_cast at last ⊢; linear_combination last
  have bzero := (mul_eq_zero.mp vanishes).resolve_left (by exact_mod_cast (show (n : ℝ) + 2 ≠ 0 by positivity))
  have azero : A = 0 := (mul_eq_zero.mp bzero).resolve_left (Complex.ofReal_ne_zero.mpr (mul_ne_zero hs hd))
  have form := open_forward_shape hN c d s t g hd hc hW ref pos (by dsimp [ref]; omega)
    (by dsimp [ref]; omega) (by omega) (by omega) w
  dsimp only [A] at azero; simpa only [azero, ite_self] using form

/-- One step of interior range reduction: `WindowRangeLE Q L R r` shrinks to
`WindowRangeLE Q (L + r + 2) (R - (3 * r + 1)) (r - 1)` for `r ≥ 3`. -/
private lemma open_interior_drop_step {N n L R : ℕ} (hN : 2 ≤ N)
    (c d s t g : ℝ) (hd : d ≠ 0) (hs : s ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (hamiltonian .openFree (canonical c d s t g) N) Q)
    (hW : WindowRangeLE Q L R (n + 3)) (hRN : R + 1 < N) :
    WindowRangeLE Q (L + (n + 5)) (R - (3 * n + 6)) (n + 2) := by
  intro w ⟨i, hiL, hiR, hwi⟩ ⟨a, b, ha, hb, hsep⟩
  by_cases hbig : a.val + (n + 3) ≤ b.val
  · exact hW w ⟨i, by omega, by omega, hwi⟩ ⟨a, b, ha, hb, hbig⟩
  · by_cases hout : ∃ x : Fin N, w x ≠ .I ∧ (x.val < a.val ∨ b.val < x.val)
    · obtain ⟨x, hx, hlt | hgt⟩ := hout
      · exact hW w ⟨i, by omega, by omega, hwi⟩ ⟨x, b, hx, hb, by omega⟩
      · exact hW w ⟨i, by omega, by omega, hwi⟩ ⟨a, x, ha, hx, by omega⟩
    · push Not at hout
      have hba : b.val = a.val + (n + 2) := by omega
      have hia : a.val ≤ i.val ∧ i.val ≤ b.val := hout i hwi
      have haL : L + 2 ≤ a.val := by omega
      have haR : a.val + (3 * n + 5) ≤ R := by omega
      have haN : a.val + (3 * n + 6) ≤ N := by omega
      let v : PauliWord (n + 3) := fun t => w (offset a t.val)
      have hv0 : v 0 ≠ .I := by simpa [v, Chain.offset_zero] using ha
      have hvl : v (Fin.last (n + 2)) ≠ .I := by
        have : offset a (n + 2) = b := Fin.ext (by
          simp [Chain.offset, Nat.mod_eq_of_lt (by omega : a.val + (n + 2) < N), hba])
        simpa [v, this] using hb
      have hw_eq : w = placed a v := by
        funext t
        rw [placed_on_interval a v (by omega) t]
        by_cases hmem : a.val ≤ t.val ∧ t.val < a.val + (n + 3)
        · rw [dite_eq_left hmem]
          have : offset a (t.val - a.val) = t := Fin.ext (by
            simp [Chain.offset, Nat.mod_eq_of_lt (by omega : a.val + (t.val - a.val) < N)]; omega)
          simpa [v] using (congrArg w this).symm
        · rw [dite_eq_right hmem]
          by_contra hne
          have := hout t hne
          omega
      rw [hw_eq]
      let mid : PauliWord (n + 1) := Fin.init (Fin.tail v)
      have hframed : frame (v 0) mid (v (Fin.last (n + 2))) = v := by
        unfold frame mid
        have hlast : Fin.tail v (Fin.last (n + 1)) = v (Fin.last (n + 2)) := rfl
        rw [← hlast, Fin.snoc_init_self, Fin.cons_self_tail]
      rw [← hframed]
      change entry Q a (v 0) mid (v (Fin.last (n + 2))) = 0
      have H := open_endpoint_shape hN c d s t g hd hc hW a (by omega) (by omega) (by omega) mid
      have f := open_forward_zero hN c d s t g hd hs hc hW a haL haR haN mid
      have r := open_reverse_zero hN c d s t g hd hs hc hW a (by omega) (by omega) (by omega) mid
      have zz := H.zz
      simp only [f, r, add_zero, mul_zero] at zz
      have zz' := (mul_eq_zero.mp zz).resolve_left (Complex.ofReal_ne_zero.mpr hd)
      cases hx : v 0 <;> cases hz : v (Fin.last (n + 2))
      all_goals try exact (hv0 hx).elim
      all_goals try exact (hvl hz).elim
      · exact H.xx
      · exact H.xy
      · exact f
      · exact H.yx
      · exact H.yy
      · exact H.yz
      · exact r
      · exact H.zy
      · exact zz'

/-- Descending induction: any open-chain local charge of range `k ≥ 2` on a chain of length
`N ≥ 4 * k * k + 10 * k + 20` has range at most `2` on a central window `[M_L, M_R]`. -/
private lemma open_descend_to_range_two {N k : ℕ} (hk : 2 ≤ k) (hN : 4 * k * k + 10 * k + 20 ≤ N)
    (c d s t g : ℝ) (hd : d ≠ 0) (hs : s ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (hamiltonian .openFree (canonical c d s t g) N) Q)
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .openFree N k) :
    ∃ L R : ℕ, 2 ≤ L ∧ L + k + 16 ≤ R ∧ R + 2 < N ∧ WindowRangeLE Q L R 2 := by
  have hstep : ∀ j : ℕ, 2 ≤ j → j ≤ k →
      ∃ L R : ℕ, L ≤ (k - j) * (k + 2) ∧ N - 2 - (k - j) * (3 * k) ≤ R ∧ R + 1 < N ∧
        WindowRangeLE Q L R j := by
    intro j hj hjk
    obtain ⟨m, hm⟩ : ∃ m, j = k - m := ⟨k - j, by omega⟩
    induction m generalizing j with
    | zero =>
      have : j = k := by omega
      subst this
      refine ⟨0, N - 2, by omega, by omega, by omega,
        windowRangeLE_of_rangeLE (by omega) hQ 0 (N - 2)⟩
    | succ m ih =>
      have hjm : k - m = j + 1 := by omega
      have hjk1 : j + 1 ≤ k := by omega
      obtain ⟨L0, R0, hL0, hR0, hR0N, hW0⟩ := ih (j + 1) (by omega) hjk1 hjm.symm
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
      have hW1 := open_interior_drop_step (by omega) c d s t g hd hs hc hW0 hR0N
      have hn3k : n + 3 ≤ k := by omega
      refine ⟨L0 + (n + 5), R0 - (3 * n + 6), ?_, ?_, by omega, hW1⟩
      · have hkj : k - (n + 2) = (k - (n + 3)) + 1 := by omega
        rw [hkj, add_mul, one_mul]
        have : L0 ≤ (k - (n + 3)) * (k + 2) := by simpa [show n + 2 + 1 = n + 3 by omega] using hL0
        omega
      · have hkj : k - (n + 2) = (k - (n + 3)) + 1 := by omega
        rw [hkj, add_mul, one_mul]
        have : N - 2 - (k - (n + 3)) * (3 * k) ≤ R0 := by simpa [show n + 2 + 1 = n + 3 by omega] using hR0
        omega
  obtain ⟨L, R, hL, hR, hRN, hW⟩ := hstep 2 le_rfl hk
  refine ⟨L + 2, R - 2, by omega, ?_, by omega, ?_⟩
  · have h1 : (k - 2) * (k + 2) ≤ k * k := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      simp only [Nat.add_sub_cancel]; nlinarith
    have h2 : (k - 2) * (3 * k) ≤ 3 * k * k := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      simp only [Nat.add_sub_cancel]; nlinarith
    have hL' : L ≤ k * k := le_trans hL h1
    have hR' : N - 2 - 3 * k * k ≤ R := le_trans (Nat.sub_le_sub_left h2 _) hR
    have h4 : 4 * k * k = k * k + 3 * k * k := by ring
    omega
  · intro w ⟨i, hiL, hiR, hwi⟩ hpair
    exact hW w ⟨i, by omega, by omega, hwi⟩ hpair

/-! ### Section 4: Range-two proportionality and central-cut splitting -/

private lemma open_range2_transfer {N L R : ℕ} (hN : 2 ≤ N)
    (c d s t g : ℝ) {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (hamiltonian .openFree (canonical c d s t g) N) Q)
    (hW : WindowRangeLE Q L R 2)
    (pos : Fin N) (hpL : L ≤ pos.val) (hpR : pos.val + 2 ≤ R) (hpN : pos.val + 3 ≤ N)
    (i j : Fin 3) (y : Pauli) :
    ((![d, 0, c] i : ℝ) : ℂ) * skew y .Z *
        (placed (offset pos 1) (![y.combine .Z, axis j] : PauliWord 2)).coeff Q +
      (if j = 2 then
        (d : ℂ) * skew y .X * (placed pos (![axis i, y.combine .X] : PauliWord 2)).coeff Q +
        (c : ℂ) * skew y .Z * (placed pos (![axis i, y.combine .Z] : PauliWord 2)).coeff Q else 0) = 0 := by
  let w : PauliWord 3 := ![axis i, y, axis j]
  have eq := open_comm_coeff hN (canonical c d s t g) hc (placed pos w)
  have atW (t : Fin 3) : placed pos w ⟨pos.val + t.val, by omega⟩ = w t := by
    have : (⟨pos.val + t.val, by omega⟩ : Fin N) = offset pos t.val :=
      Fin.ext (by simp [Chain.offset, Nat.mod_eq_of_lt (by omega : pos.val + t.val < N)])
    rw [this, placed_at pos w (by omega) t]
  have outW (k : Fin N) (hk : k.val < pos.val ∨ pos.val + 3 ≤ k.val) : placed pos w k = .I := by
    rw [placed_on_interval pos w hpN k]; exact dite_eq_right (by omega)
  have hfields_zero (a : Fin 3) (t : Fin N) :
      termResponse (·.coeff Q) (placed pos w) (placed t (![axis a] : PauliWord 1)) = 0 := by
    by_cases hmem : pos.val ≤ t.val ∧ t.val < pos.val + 3
    · by_cases hsame : placed pos w t = axis a
      · have h1 : (placed pos w).phase (placed t (![axis a] : PauliWord 1)) = 1 :=
          Finset.prod_eq_one fun r _ => by
            by_cases hr : r = t
            · subst r; rw [placed_field_eq, ite_eq_left rfl, hsame]; cases axis a <;> rfl
            · rw [placed_field_eq, ite_eq_right hr, phase_I_r_open]
        have h2 : (placed t (![axis a] : PauliWord 1)).phase (placed pos w) = 1 :=
          Finset.prod_eq_one fun r _ => by
            by_cases hr : r = t
            · subst r; rw [placed_field_eq, ite_eq_left rfl, hsame]; cases axis a <;> rfl
            · rw [placed_field_eq, ite_eq_right hr, phase_I_l_open]
        simp [termResponse, h1, h2]
      · let u := (placed pos w).combine (placed t (![axis a] : PauliWord 1))
        have hu0 : u pos ≠ .I := by
          by_cases ht0 : t = pos
          · subst t
            have h2 : placed pos (![axis a] : PauliWord 1) pos = axis a := by rw [placed_field_eq, ite_eq_left rfl]
            dsimp only [u]; rw [PauliWord.combine, h2]; exact pauli_combine_ne_I_of_ne hsame
          · have h1 : placed pos w pos = axis i := by simpa [w, Chain.offset_zero] using placed_at pos w (by omega) 0
            have h2 : placed t (![axis a] : PauliWord 1) pos = .I := by rw [placed_field_eq, ite_eq_right (Ne.symm ht0)]
            simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open i
        have hul : u ⟨pos.val + 2, by omega⟩ ≠ .I := by
          by_cases htl : t = ⟨pos.val + 2, by omega⟩
          · rw [← htl]
            have h2 : placed t (![axis a] : PauliWord 1) t = axis a := by rw [placed_field_eq, ite_eq_left rfl]
            dsimp only [u]; rw [PauliWord.combine, h2]; exact pauli_combine_ne_I_of_ne hsame
          · have h1 : placed pos w ⟨pos.val + 2, by omega⟩ = axis j := by simpa [w] using atW 2
            have h2 : placed t (![axis a] : PauliWord 1) ⟨pos.val + 2, by omega⟩ = .I := by
              rw [placed_field_eq, ite_eq_right (Ne.symm htl)]
            simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open j
        have hu : u.coeff Q = 0 :=
          hW u ⟨pos, hpL, by omega, hu0⟩ ⟨pos, ⟨pos.val + 2, by omega⟩, hu0, hul, by dsimp; omega⟩
        rw [termResponse]; exact mul_eq_zero_of_right _ hu
    · apply termResponse_disjoint_zero
      intro r
      by_cases hr : r = t
      · subst hr; exact Or.inl (outW r (by omega))
      · exact Or.inr (by rw [placed_field_eq, ite_eq_right hr])
  have hbond_other (a b : Fin 3) (t : Fin (N - 1)) (ht1 : t.val ≠ pos.val) (ht2 : t.val ≠ pos.val + 1) :
      termResponse (·.coeff Q) (placed pos w)
        (placed ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le N 1)⟩ (![axis a, axis b] : PauliWord 2)) = 0 := by
    have htlt : t.val < N - 1 := t.isLt
    let tj : Fin N := ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le N 1)⟩
    have htj2 : tj.val + 2 ≤ N := by dsimp [tj]; omega
    by_cases hdisj : t.val + 1 < pos.val ∨ pos.val + 3 ≤ t.val
    · apply termResponse_disjoint_zero
      intro r
      by_cases hr : r.val = t.val ∨ r.val = t.val + 1
      · exact Or.inl (outW r (by omega))
      · refine Or.inr ?_; exact placed_bond_out tj htj2 _ _ _ (by dsimp [tj]; omega) (by dsimp [tj]; omega)
    · let u := (placed pos w).combine (placed tj (![axis a, axis b] : PauliWord 2))
      have hu : u.coeff Q = 0 := by
        by_cases hL : t.val + 1 = pos.val
        · have hu_l : u tj ≠ .I := by
            have h1 := outW tj (Or.inl (by dsimp [tj]; omega))
            have h2 : placed tj (![axis a, axis b] : PauliWord 2) tj = axis a := by
              exact placed_bond_0 tj htj2 _ _
            simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open a
          have hu_r : u ⟨pos.val + 2, by omega⟩ ≠ .I := by
            have h1 : placed pos w ⟨pos.val + 2, by omega⟩ = axis j := by simpa [w] using atW 2
            have h2 : placed tj (![axis a, axis b] : PauliWord 2) ⟨pos.val + 2, by omega⟩ = .I := by
              exact placed_bond_out tj htj2 _ _ _ (by dsimp [tj]; omega) (by dsimp [tj]; omega)
            simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open j
          exact hW u ⟨⟨pos.val + 2, by omega⟩, by dsimp; omega, hpR, hu_r⟩
            ⟨tj, ⟨pos.val + 2, by omega⟩, hu_l, hu_r, by dsimp [tj]; omega⟩
        · have hR : t.val = pos.val + 2 := by omega
          have hu_l : u pos ≠ .I := by
            have h1 : placed pos w pos = axis i := by simpa [w, Chain.offset_zero] using placed_at pos w (by omega) 0
            have h2 : placed tj (![axis a, axis b] : PauliWord 2) pos = .I := by
              exact placed_bond_out tj htj2 _ _ _ (by dsimp [tj]; omega) (by dsimp [tj]; omega)
            simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open i
          have hu_r : u ⟨t.val + 1, by omega⟩ ≠ .I := by
            have h1 := outW ⟨t.val + 1, by omega⟩ (Or.inr (by dsimp; omega))
            have h2 : placed tj (![axis a, axis b] : PauliWord 2) ⟨t.val + 1, by omega⟩ = axis b := by
              exact placed_bond_1 tj htj2 _ _ _ (by dsimp [tj])
            simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open b
          exact hW u ⟨pos, hpL, by omega, hu_l⟩ ⟨pos, ⟨t.val + 1, by omega⟩, hu_l, hu_r, by dsimp; omega⟩
      rw [termResponse]; exact mul_eq_zero_of_right _ hu
  have hleft_bond (a b : Fin 3) :
      termResponse (·.coeff Q) (placed pos w) (placed pos (![axis a, axis b] : PauliWord 2)) =
      if a = i then skew y (axis b) *
        (placed (offset pos 1) (![y.combine (axis b), axis j] : PauliWord 2)).coeff Q else 0 := by
    have hp2 : pos.val + 2 ≤ N := by omega
    by_cases hai : a = i
    · subst hai; rw [ite_eq_left rfl]
      let p1 := placed pos w
      let p2 := placed pos (![axis a, axis b] : PauliWord 2)
      have hp_comb : p1.combine p2 = placed (offset pos 1) (![y.combine (axis b), axis j] : PauliWord 2) := by
        funext r
        have hoff : (offset pos 1).val = pos.val + 1 := Nat.mod_eq_of_lt (by omega : pos.val + 1 < N)
        simp only [PauliWord.combine, p2]
        rw [placed_bond_eq pos hp2, placed_bond_eq (offset pos 1) (by rw [hoff]; omega)]
        rw [hoff]
        by_cases h0 : r.val = pos.val
        · have hr : r = pos := Fin.ext h0; subst r
          have h1 : p1 pos = axis a := by simpa [p1, w, Chain.offset_zero] using placed_at pos w (by omega) 0
          rw [h1, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]; cases axis a <;> rfl
        · by_cases h1 : r.val = pos.val + 1
          · have hp1 : p1 r = y := by
              have : r = ⟨pos.val + 1, by omega⟩ := Fin.ext h1; rw [this]; simpa [p1, w] using atW 1
            rw [hp1, ite_eq_right h0, ite_eq_left h1, ite_eq_left h1]
          · by_cases h2 : r.val = pos.val + 2
            · have hp1 : p1 r = axis j := by
                have : r = ⟨pos.val + 2, by omega⟩ := Fin.ext h2; rw [this]; simpa [p1, w] using atW 2
              rw [hp1, ite_eq_right h0, ite_eq_right h1, ite_eq_right h1, ite_eq_left (by omega), combine_I_r_open]
            · have hp1 : p1 r = .I := outW r (by omega)
              rw [hp1, ite_eq_right h0, ite_eq_right h1, ite_eq_right h1, ite_eq_right (by omega)]; rfl
      have hph1 : p1.phase p2 = y.phase (axis b) := by
        rw [PauliWord.phase, Finset.prod_eq_single (⟨pos.val + 1, by omega⟩ : Fin N)]
        · have h1 : p1 ⟨pos.val + 1, by omega⟩ = y := by simpa [p1, w] using atW 1
          have h2 : p2 ⟨pos.val + 1, by omega⟩ = axis b := by
            dsimp only [p2]
            exact placed_bond_1 pos hp2 _ _ _ rfl
          rw [h1, h2]
        · intro r _ hne
          by_cases h0 : r.val = pos.val
          · have hr : r = pos := Fin.ext h0; subst r
            have h1 : p1 pos = axis a := by simpa [p1, w, Chain.offset_zero] using placed_at pos w (by omega) 0
            have h2 : p2 pos = axis a := by dsimp only [p2]; exact placed_bond_0 pos hp2 _ _
            rw [h1, h2]; cases axis a <;> rfl
          · have h2 : p2 r = .I := by dsimp only [p2]; rw [placed_bond_eq pos hp2, ite_eq_right h0, ite_eq_right (fun h => hne (Fin.ext h))]
            rw [h2]; cases p1 _ <;> rfl
        · simp
      have hph2 : p2.phase p1 = (axis b).phase y := by
        rw [PauliWord.phase, Finset.prod_eq_single (⟨pos.val + 1, by omega⟩ : Fin N)]
        · have h1 : p1 ⟨pos.val + 1, by omega⟩ = y := by simpa [p1, w] using atW 1
          have h2 : p2 ⟨pos.val + 1, by omega⟩ = axis b := by
            dsimp only [p2]
            exact placed_bond_1 pos hp2 _ _ _ rfl
          rw [h1, h2]
        · intro r _ hne
          by_cases h0 : r.val = pos.val
          · have hr : r = pos := Fin.ext h0; subst r
            have h1 : p1 pos = axis a := by simpa [p1, w, Chain.offset_zero] using placed_at pos w (by omega) 0
            have h2 : p2 pos = axis a := by dsimp only [p2]; exact placed_bond_0 pos hp2 _ _
            rw [h1, h2]; cases axis a <;> rfl
          · have h2 : p2 r = .I := by dsimp only [p2]; rw [placed_bond_eq pos hp2, ite_eq_right h0, ite_eq_right (fun h => hne (Fin.ext h))]
            rw [h2]; cases p1 _ <;> rfl
        · simp
      simp only [termResponse, p1, p2] at *; rw [hph1, hph2, hp_comb]; rfl
    · rw [ite_eq_right hai]
      let u := (placed pos w).combine (placed pos (![axis a, axis b] : PauliWord 2))
      have hu0 : u pos ≠ .I := by
        have h1 : placed pos w pos = axis i := by simpa [w, Chain.offset_zero] using placed_at pos w (by omega) 0
        have h2 : placed pos (![axis a, axis b] : PauliWord 2) pos = axis a := by exact placed_bond_0 pos hp2 _ _
        dsimp only [u]; rw [PauliWord.combine, h1, h2]
        exact pauli_combine_ne_I_of_ne (fun h => hai ((axis_inj_open a i).mp h.symm))
      have hul : u ⟨pos.val + 2, by omega⟩ ≠ .I := by
        have h1 : placed pos w ⟨pos.val + 2, by omega⟩ = axis j := by simpa [w] using atW 2
        have h2 : placed pos (![axis a, axis b] : PauliWord 2) ⟨pos.val + 2, by omega⟩ = .I := by
          exact placed_bond_out pos hp2 _ _ _ (by dsimp; omega) (by dsimp; omega)
        simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open j
      have hu : u.coeff Q = 0 :=
        hW u ⟨pos, hpL, by omega, hu0⟩ ⟨pos, ⟨pos.val + 2, by omega⟩, hu0, hul, by dsimp; omega⟩
      rw [termResponse]; exact mul_eq_zero_of_right _ hu
  have hright_bond (a b : Fin 3) :
      termResponse (·.coeff Q) (placed pos w)
        (placed ⟨pos.val + 1, by omega⟩ (![axis a, axis b] : PauliWord 2)) =
      if b = j then skew y (axis a) *
        (placed pos (![axis i, y.combine (axis a)] : PauliWord 2)).coeff Q else 0 := by
    let rj : Fin N := ⟨pos.val + 1, by omega⟩
    have hrj2 : rj.val + 2 ≤ N := by dsimp [rj]; omega
    by_cases hbj : b = j
    · subst hbj; rw [ite_eq_left rfl]
      let p1 := placed pos w
      let p2 := placed rj (![axis a, axis b] : PauliWord 2)
      have hp_comb : p1.combine p2 = placed pos (![axis i, y.combine (axis a)] : PauliWord 2) := by
        funext r
        simp only [PauliWord.combine, p2]
        rw [placed_bond_eq rj hrj2, placed_bond_eq pos (by omega)]
        dsimp [rj]
        by_cases h0 : r.val = pos.val
        · have hr : r = pos := Fin.ext h0; subst r
          have h1 : p1 pos = axis i := by simpa [p1, w, Chain.offset_zero] using placed_at pos w (by omega) 0
          rw [h1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, combine_I_r_open]
        · by_cases h1 : r.val = pos.val + 1
          · have hp1 : p1 r = y := by
              have : r = ⟨pos.val + 1, by omega⟩ := Fin.ext h1; rw [this]; simpa [p1, w] using atW 1
            rw [hp1, ite_eq_left h1, ite_eq_right h0, ite_eq_left h1]
          · by_cases h2 : r.val = pos.val + 2
            · have hp1 : p1 r = axis b := by
                have : r = ⟨pos.val + 2, by omega⟩ := Fin.ext h2; rw [this]; simpa [p1, w] using atW 2
              rw [hp1, ite_eq_right h1, ite_eq_left (by omega), ite_eq_right h0, ite_eq_right h1]; cases axis b <;> rfl
            · have hp1 : p1 r = .I := outW r (by omega)
              rw [hp1, ite_eq_right h1, ite_eq_right (by omega), ite_eq_right h0, ite_eq_right h1]; rfl
      have hph1 : p1.phase p2 = y.phase (axis a) := by
        rw [PauliWord.phase, Finset.prod_eq_single rj]
        · have h1 : p1 rj = y := by simpa [p1, rj, w] using atW 1
          have h2 : p2 rj = axis a := by dsimp only [p2]; exact placed_bond_0 rj hrj2 _ _
          rw [h1, h2]
        · intro r _ hne
          by_cases h2 : r.val = pos.val + 2
          · have h1 : p1 r = axis b := by
              have : r = ⟨pos.val + 2, by omega⟩ := Fin.ext h2; rw [this]; simpa [p1, w] using atW 2
            have h2' : p2 r = axis b := by
              dsimp only [p2]; exact placed_bond_1 rj hrj2 _ _ _ (by dsimp [rj]; omega)
            rw [h1, h2']; cases axis b <;> rfl
          · have h2' : p2 r = .I := by
              dsimp only [p2]; rw [placed_bond_eq rj hrj2]; dsimp [rj]; rw [ite_eq_right (fun h => hne (Fin.ext h)), ite_eq_right (by omega)]
            rw [h2']; cases p1 _ <;> rfl
        · simp
      have hph2 : p2.phase p1 = (axis a).phase y := by
        rw [PauliWord.phase, Finset.prod_eq_single rj]
        · have h1 : p1 rj = y := by simpa [p1, rj, w] using atW 1
          have h2 : p2 rj = axis a := by dsimp only [p2]; exact placed_bond_0 rj hrj2 _ _
          rw [h1, h2]
        · intro r _ hne
          by_cases h2 : r.val = pos.val + 2
          · have h1 : p1 r = axis b := by
              have : r = ⟨pos.val + 2, by omega⟩ := Fin.ext h2; rw [this]; simpa [p1, w] using atW 2
            have h2' : p2 r = axis b := by
              dsimp only [p2]; exact placed_bond_1 rj hrj2 _ _ _ (by dsimp [rj]; omega)
            rw [h1, h2']; cases axis b <;> rfl
          · have h2' : p2 r = .I := by
              dsimp only [p2]; rw [placed_bond_eq rj hrj2]; dsimp [rj]; rw [ite_eq_right (fun h => hne (Fin.ext h)), ite_eq_right (by omega)]
            rw [h2']; cases p1 _ <;> rfl
        · simp
      simp only [termResponse, p1, p2] at *; rw [hph1, hph2, hp_comb]; rfl
    · rw [ite_eq_right hbj]
      let u := (placed pos w).combine (placed rj (![axis a, axis b] : PauliWord 2))
      have hu0 : u pos ≠ .I := by
        have h1 : placed pos w pos = axis i := by simpa [w, Chain.offset_zero] using placed_at pos w (by omega) 0
        have h2 : placed rj (![axis a, axis b] : PauliWord 2) pos = .I := by
          exact placed_bond_out rj hrj2 _ _ _ (by dsimp [rj]; omega) (by dsimp [rj]; omega)
        simpa [u, PauliWord.combine, h1, h2, combine_I_r_open, combine_I_l_open] using axis_ne_I_open i
      have hul : u ⟨pos.val + 2, by omega⟩ ≠ .I := by
        have h1 : placed pos w ⟨pos.val + 2, by omega⟩ = axis j := by simpa [w] using atW 2
        have h2 : placed rj (![axis a, axis b] : PauliWord 2) ⟨pos.val + 2, by omega⟩ = axis b := by
          exact placed_bond_1 rj hrj2 _ _ _ (by dsimp [rj])
        dsimp only [u]; rw [PauliWord.combine, h1, h2]
        exact pauli_combine_ne_I_of_ne (fun h => hbj ((axis_inj_open b j).mp h.symm))
      have hu : u.coeff Q = 0 :=
        hW u ⟨pos, hpL, by omega, hu0⟩ ⟨pos, ⟨pos.val + 2, by omega⟩, hu0, hul, by dsimp; omega⟩
      rw [termResponse]; exact mul_eq_zero_of_right _ hu
  have hsum_fields : (∑ a : Fin 3, ((canonical c d s t g).b a : ℂ) *
      ∑ t : Fin N, termResponse (·.coeff Q) (placed pos w) (placed t (![axis a] : PauliWord 1))) = 0 := by
    apply Finset.sum_eq_zero; intro a _
    rw [Finset.sum_eq_zero (fun t _ => hfields_zero a t), mul_zero]
  rw [hsum_fields, add_zero] at eq
  have hsum_bonds (a b : Fin 3) :
      (∑ t : Fin (N - 1), termResponse (·.coeff Q) (placed pos w)
        (placed ⟨t.val, by omega⟩ (![axis a, axis b] : PauliWord 2))) =
      termResponse (·.coeff Q) (placed pos w) (placed pos (![axis a, axis b] : PauliWord 2)) +
      termResponse (·.coeff Q) (placed pos w)
        (placed ⟨pos.val + 1, by omega⟩ (![axis a, axis b] : PauliWord 2)) := by
    let d1 : Fin (N - 1) := ⟨pos.val, by omega⟩
    let d2 : Fin (N - 1) := ⟨pos.val + 1, by omega⟩
    have hne : d1 ≠ d2 := by intro h; have := congrArg Fin.val h; dsimp [d1, d2] at this; omega
    rw [← Finset.sum_subset (s₁ := {d1, d2}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
    · intro t _ ht
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      exact hbond_other a b t (fun h => ht.1 (Fin.ext h)) (fun h => ht.2 (Fin.ext h))
  simp only [hsum_bonds, hleft_bond, hright_bond, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero] at eq
  simp only [Finset.sum_ite_irrel, ← mul_assoc] at eq
  fin_cases i <;> fin_cases j <;>
    first | (simp [axis]; done) | simpa [canonical, axis, Fin.sum_univ_three] using eq

/-- Direct two-site probe at `placed pos ![x, y]` under `WindowRangeLE Q L R 2`: only the bond
`(pos, pos + 1)` and fields at `pos`, `pos + 1` survive when `x, y ≠ .I`. -/
private lemma open_range2_two_site_probe {N L R : ℕ} (hN : 2 ≤ N)
    (p : Parameters) {Q : Op (Fin 2) (Fin N)} (hc : Commute (hamiltonian .openFree p N) Q)
    (hW : WindowRangeLE Q L R 2)
    (pos : Fin N) (hpL : L ≤ pos.val) (hpR : pos.val + 1 ≤ R) (hpN : pos.val + 2 ≤ N)
    (x y : Pauli) (hx : x ≠ .I) (hy : y ≠ .I) :
    (∑ a : Fin 3, ∑ b : Fin 3, (p.J a b : ℂ) *
      termResponse (·.coeff Q) (placed pos (![x, y] : PauliWord 2))
        (placed pos (![axis a, axis b] : PauliWord 2))) +
    (∑ a : Fin 3, (p.b a : ℂ) *
      (termResponse (·.coeff Q) (placed pos (![x, y] : PauliWord 2)) (placed pos (![axis a] : PauliWord 1)) +
       termResponse (·.coeff Q) (placed pos (![x, y] : PauliWord 2))
         (placed ⟨pos.val + 1, by omega⟩ (![axis a] : PauliWord 1)))) = 0 := by
  have eq := open_comm_coeff hN p hc (placed pos (![x, y] : PauliWord 2))
  have hfield (a : Fin 3) :
      (∑ t : Fin N, termResponse (·.coeff Q) (placed pos (![x, y] : PauliWord 2))
        (placed t (![axis a] : PauliWord 1))) =
      termResponse (·.coeff Q) (placed pos (![x, y] : PauliWord 2)) (placed pos (![axis a] : PauliWord 1)) +
      termResponse (·.coeff Q) (placed pos (![x, y] : PauliWord 2))
        (placed ⟨pos.val + 1, by omega⟩ (![axis a] : PauliWord 1)) := by
    let p1 : Fin N := ⟨pos.val + 1, by omega⟩
    have hne : pos ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp [p1] at this; omega
    rw [← Finset.sum_subset (s₁ := {pos, p1}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
    · intro t _ ht
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      apply termResponse_disjoint_zero
      intro r
      by_cases hr : r = t
      · subst hr
        refine Or.inl ?_
        rw [placed_bond_eq pos hpN, ite_eq_right (fun h => ht.1 (Fin.ext h)), ite_eq_right (fun h => ht.2 (Fin.ext h))]
      · exact Or.inr (by rw [placed_field_eq, ite_eq_right hr])
  have hbond (a b : Fin 3) :
      (∑ t : Fin (N - 1), termResponse (·.coeff Q) (placed pos (![x, y] : PauliWord 2))
        (placed ⟨t.val, by omega⟩ (![axis a, axis b] : PauliWord 2))) =
      termResponse (·.coeff Q) (placed pos (![x, y] : PauliWord 2))
        (placed pos (![axis a, axis b] : PauliWord 2)) := by
    let d0 : Fin (N - 1) := ⟨pos.val, by omega⟩
    rw [Finset.sum_eq_single d0]
    · intro t _ hne
      have htlt : t.val < N - 1 := t.isLt
      let tj : Fin N := ⟨t.val, by omega⟩
      have htj2 : tj.val + 2 ≤ N := by dsimp [tj]; omega
      have htne : t.val ≠ pos.val := fun h => hne (Fin.ext h)
      by_cases hL : t.val + 1 = pos.val
      · let u := (placed pos (![x, y] : PauliWord 2)).combine (placed tj (![axis a, axis b] : PauliWord 2))
        have hu_l : u tj ≠ .I := by
          dsimp only [u]; rw [PauliWord.combine, placed_bond_eq pos hpN, placed_bond_eq tj htj2]
          dsimp [tj]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
          simpa [Pauli.combine] using axis_ne_I_open a
        have hu_r : u ⟨pos.val + 1, by omega⟩ ≠ .I := by
          dsimp only [u]; rw [PauliWord.combine, placed_bond_eq pos hpN, placed_bond_eq tj htj2]
          dsimp [tj]; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
          simpa [Pauli.combine] using hy
        have hu : u.coeff Q = 0 :=
          hW u ⟨⟨pos.val + 1, by omega⟩, by dsimp; omega, hpR, hu_r⟩
            ⟨tj, ⟨pos.val + 1, by omega⟩, hu_l, hu_r, by dsimp [tj]; omega⟩
        rw [termResponse]; exact mul_eq_zero_of_right _ hu
      · by_cases hR : t.val = pos.val + 1
        · let u := (placed pos (![x, y] : PauliWord 2)).combine (placed tj (![axis a, axis b] : PauliWord 2))
          have hu_l : u pos ≠ .I := by
            dsimp only [u]; rw [PauliWord.combine, placed_bond_eq pos hpN, placed_bond_eq tj htj2]
            dsimp [tj]; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
            simpa [Pauli.combine] using hx
          have hu_r : u ⟨t.val + 1, by omega⟩ ≠ .I := by
            dsimp only [u]; rw [PauliWord.combine, placed_bond_eq pos hpN, placed_bond_eq tj htj2]
            dsimp [tj]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
            simpa [Pauli.combine] using axis_ne_I_open b
          have hu : u.coeff Q = 0 :=
            hW u ⟨pos, hpL, by omega, hu_l⟩ ⟨pos, ⟨t.val + 1, by omega⟩, hu_l, hu_r, by dsimp; omega⟩
          rw [termResponse]; exact mul_eq_zero_of_right _ hu
        · apply termResponse_disjoint_zero
          intro r
          by_cases hr : r.val = t.val ∨ r.val = t.val + 1
          · refine Or.inl ?_
            exact placed_bond_out pos hpN _ _ _ (by omega) (by omega)
          · refine Or.inr ?_
            exact placed_bond_out tj htj2 _ _ _ (by dsimp [tj]; omega) (by dsimp [tj]; omega)
    · simp
  simpa only [hbond, hfield] using eq

private lemma termResponse_bond_self {N : ℕ} (c : PauliWord N → ℂ) (pos : Fin N) (hpN : pos.val + 2 ≤ N)
    (x y a b : Pauli) :
    termResponse c (placed pos (![x, y] : PauliWord 2)) (placed pos (![a, b] : PauliWord 2)) =
      (x.phase a * y.phase b - a.phase x * b.phase y) *
        c (placed pos (![x.combine a, y.combine b] : PauliWord 2)) := by
  have hc : (placed pos (![x, y] : PauliWord 2)).combine (placed pos (![a, b] : PauliWord 2)) =
      placed pos (![x.combine a, y.combine b] : PauliWord 2) := by
    funext r
    rw [PauliWord.combine, placed_bond_eq pos hpN, placed_bond_eq pos hpN, placed_bond_eq pos hpN]
    split_ifs <;> rfl
  have hp1 : (placed pos (![x, y] : PauliWord 2)).phase (placed pos (![a, b] : PauliWord 2)) =
      x.phase a * y.phase b := by
    let p1 : Fin N := ⟨pos.val + 1, by omega⟩
    have hne : pos ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp [p1] at this; omega
    rw [PauliWord.phase, ← Finset.prod_subset (s₁ := {pos, p1}) (Finset.subset_univ _)]
    · rw [Finset.prod_pair hne, placed_bond_eq pos hpN, placed_bond_eq pos hpN,
        placed_bond_eq pos hpN, placed_bond_eq pos hpN]
      simp [p1]
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      rw [placed_bond_eq pos hpN, placed_bond_eq pos hpN,
        ite_eq_right (fun h => hr.1 (Fin.ext h)), ite_eq_right (fun h => hr.2 (Fin.ext h))]
      rfl
  have hp2 : (placed pos (![a, b] : PauliWord 2)).phase (placed pos (![x, y] : PauliWord 2)) =
      a.phase x * b.phase y := by
    let p1 : Fin N := ⟨pos.val + 1, by omega⟩
    have hne : pos ≠ p1 := by intro h; have := congrArg Fin.val h; dsimp [p1] at this; omega
    rw [PauliWord.phase, ← Finset.prod_subset (s₁ := {pos, p1}) (Finset.subset_univ _)]
    · rw [Finset.prod_pair hne, placed_bond_eq pos hpN, placed_bond_eq pos hpN,
        placed_bond_eq pos hpN, placed_bond_eq pos hpN]
      simp [p1]
    · intro r _ hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      rw [placed_bond_eq pos hpN, placed_bond_eq pos hpN,
        ite_eq_right (fun h => hr.1 (Fin.ext h)), ite_eq_right (fun h => hr.2 (Fin.ext h))]
      rfl
  rw [termResponse, hp1, hp2, hc]

private lemma termResponse_bond_field0 {N : ℕ} (c : PauliWord N → ℂ) (pos : Fin N) (hpN : pos.val + 2 ≤ N)
    (x y a : Pauli) :
    termResponse c (placed pos (![x, y] : PauliWord 2)) (placed pos (![a] : PauliWord 1)) =
      skew x a * c (placed pos (![x.combine a, y] : PauliWord 2)) := by
  have hc : (placed pos (![x, y] : PauliWord 2)).combine (placed pos (![a] : PauliWord 1)) =
      placed pos (![x.combine a, y] : PauliWord 2) := by
    funext r
    rw [PauliWord.combine, placed_bond_eq pos hpN, placed_bond_eq pos hpN, placed_field_eq]
    by_cases h0 : r = pos
    · subst r; simp
    · have hne : r.val ≠ pos.val := fun h => h0 (Fin.ext h)
      rw [ite_eq_right h0, ite_eq_right hne, ite_eq_right hne, combine_I_r_open]
  have hp1 : (placed pos (![x, y] : PauliWord 2)).phase (placed pos (![a] : PauliWord 1)) = x.phase a := by
    rw [PauliWord.phase, Finset.prod_eq_single pos]
    · rw [placed_bond_0 pos hpN, placed_field_eq, ite_eq_left rfl]
    · intro r _ hne; rw [placed_field_eq, ite_eq_right hne, phase_I_r_open]
    · simp
  have hp2 : (placed pos (![a] : PauliWord 1)).phase (placed pos (![x, y] : PauliWord 2)) = a.phase x := by
    rw [PauliWord.phase, Finset.prod_eq_single pos]
    · rw [placed_bond_0 pos hpN, placed_field_eq, ite_eq_left rfl]
    · intro r _ hne; rw [placed_field_eq, ite_eq_right hne, phase_I_l_open]
    · simp
  rw [termResponse, hp1, hp2, hc, skew]

private lemma termResponse_bond_field1 {N : ℕ} (c : PauliWord N → ℂ) (pos : Fin N) (hpN : pos.val + 2 ≤ N)
    (x y a : Pauli) :
    termResponse c (placed pos (![x, y] : PauliWord 2)) (placed ⟨pos.val + 1, by omega⟩ (![a] : PauliWord 1)) =
      skew y a * c (placed pos (![x, y.combine a] : PauliWord 2)) := by
  let p1 : Fin N := ⟨pos.val + 1, by omega⟩
  have hc : (placed pos (![x, y] : PauliWord 2)).combine (placed p1 (![a] : PauliWord 1)) =
      placed pos (![x, y.combine a] : PauliWord 2) := by
    funext r
    rw [PauliWord.combine, placed_bond_eq pos hpN, placed_bond_eq pos hpN, placed_field_eq]
    by_cases h1 : r = p1
    · subst r
      have hp10 : p1.val ≠ pos.val := by dsimp [p1]; omega
      have hp11 : p1.val = pos.val + 1 := rfl
      rw [ite_eq_right hp10, ite_eq_left hp11, ite_eq_left rfl, ite_eq_right hp10, ite_eq_left hp11]
    · have hne : r.val ≠ pos.val + 1 := fun h => h1 (Fin.ext h)
      rw [ite_eq_right h1, combine_I_r_open]
      by_cases h0 : r.val = pos.val
      · rw [ite_eq_left h0, ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right hne, ite_eq_right hne]
  have hp1 : (placed pos (![x, y] : PauliWord 2)).phase (placed p1 (![a] : PauliWord 1)) = y.phase a := by
    rw [PauliWord.phase, Finset.prod_eq_single p1]
    · rw [placed_bond_1 pos hpN _ _ p1 rfl, placed_field_eq, ite_eq_left rfl]
    · intro r _ hne; rw [placed_field_eq, ite_eq_right hne, phase_I_r_open]
    · simp
  have hp2 : (placed p1 (![a] : PauliWord 1)).phase (placed pos (![x, y] : PauliWord 2)) = a.phase y := by
    rw [PauliWord.phase, Finset.prod_eq_single p1]
    · rw [placed_bond_1 pos hpN _ _ p1 rfl, placed_field_eq, ite_eq_left rfl]
    · intro r _ hne; rw [placed_field_eq, ite_eq_right hne, phase_I_l_open]
    · simp
  rw [termResponse, hp1, hp2, hc, skew]

private lemma coeff_bond_hamiltonian {N : ℕ} (hN : 2 ≤ N) (p : Parameters)
    (pos : Fin N) (hpN : pos.val + 2 ≤ N) (a b : Fin 3) :
    (placed pos (![axis a, axis b] : PauliWord 2)).coeff (hamiltonian .openFree p N) = (p.J a b : ℂ) := by
  unfold hamiltonian Chain.translationSum bondDensity
  simp only [dite_eq_left hN, Op.embed_sum, Op.embed_smul, embed_placed_open, site_placed_open,
    PauliWord.coeff_add, PauliWord.coeff_sum, PauliWord.coeff_smul, PauliWord.coeff_matrix]
  have hfield : (∑ α : Fin 3, (p.b α : ℂ) * ∑ j : Fin N,
      if placed pos (![axis a, axis b] : PauliWord 2) = placed j (![axis α] : PauliWord 1) then (1 : ℂ) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro α _
    rw [Finset.sum_eq_zero, mul_zero]; intro j _
    rw [ite_eq_right]; intro heq
    have h0 := congrFun heq pos
    have h1 := congrFun heq ⟨pos.val + 1, by have := hpN; omega⟩
    rw [placed_bond_eq pos hpN, ite_eq_left rfl, placed_field_eq] at h0
    rw [placed_bond_1 pos hpN _ _ _ rfl, placed_field_eq] at h1
    by_cases hjp : pos = j
    · subst hjp
      rw [ite_eq_right (by intro h; have := congrArg Fin.val h; dsimp at this; omega)] at h1
      exact axis_ne_I_open b h1
    · rw [ite_eq_right hjp] at h0
      exact axis_ne_I_open a h0
  rw [hfield, add_zero]
  rw [Finset.sum_eq_single pos]
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro β _ hne
        rw [ite_eq_right, mul_zero]; intro heq
        have h1 := congrFun heq ⟨pos.val + 1, by have := hpN; omega⟩
        rw [placed_bond_1 pos hpN _ _ _ rfl, placed_bond_1 pos hpN _ _ _ rfl] at h1
        exact hne ((axis_inj_open b β).mp h1).symm
      · simp
    · intro α _ hne
      apply Finset.sum_eq_zero; intro β _
      rw [ite_eq_right, mul_zero]; intro heq
      have h0 := congrFun heq pos
      rw [placed_bond_0 pos hpN, placed_bond_0 pos hpN] at h0
      exact hne ((axis_inj_open a α).mp h0).symm
    · simp
  · intro j hj hne
    have hj2 : j.val + 2 ≤ N := by simpa [Boundary.starts] using hj
    apply Finset.sum_eq_zero; intro α _
    apply Finset.sum_eq_zero; intro β _
    rw [ite_eq_right, mul_zero]; intro heq
    by_cases hlt : pos.val < j.val
    · have h0 := congrFun heq pos
      rw [placed_bond_eq pos hpN, placed_bond_eq j hj2, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)] at h0
      exact axis_ne_I_open a h0
    · have hgt : j.val < pos.val := by
        have : j.val ≠ pos.val := fun h => hne (Fin.ext h); omega
      have h0 := congrFun heq j
      rw [placed_bond_eq pos hpN, placed_bond_eq j hj2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl] at h0
      exact axis_ne_I_open α h0.symm
  · intro hnot; exfalso; exact hnot (by simp [Boundary.starts, hpN])

/-- Subtracting `λ • H_open(N)` eliminates every Pauli word touching the central cut site `M_mid`. -/
private lemma open_middle_cut_zero {N L R : ℕ} (hN : 2 ≤ N) (hLR : L + 8 ≤ R) (hRN : R + 2 < N)
    (c d s t g : ℝ) (hd : d ≠ 0) (hs : s ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hc : Commute (hamiltonian .openFree (canonical c d s t g) N) Q)
    (hW : WindowRangeLE Q L R 2) :
    ∃ lam : ℂ,
      let Q1 := Q - lam • hamiltonian .openFree (canonical c d s t g) N
      let mid : Fin N := ⟨L + 4, by omega⟩
      ∀ w : PauliWord N, w mid ≠ .I → w.coeff Q1 = 0 := by
  have NZ : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have minusI : -Complex.I - Complex.I ≠ 0 := by
    intro z; have e := congrArg Complex.im z; norm_num at e
  have plusI : Complex.I - -Complex.I ≠ 0 := by
    intro z; have e := congrArg Complex.im z; norm_num at e
  have hshape (pos : Fin N) (hpL : L + 1 ≤ pos.val) (hpR : pos.val + 2 ≤ R) :
      Shape c d (fun x z => (placed pos (![x, z] : PauliWord 2)).coeff Q) := by
    let prev : Fin N := ⟨pos.val - 1, by omega⟩
    have back : offset prev 1 = pos :=
      Fin.ext (by simp [prev, Chain.offset, Nat.mod_eq_of_lt (by omega : pos.val - 1 + 1 < N)]; omega)
    have dropLeft (j : Fin 3) (hj : j ≠ 2) (y : Pauli) :
        (d : ℂ) * skew y .Z * (placed pos (![y.combine .Z, axis j] : PauliWord 2)).coeff Q = 0 := by
      simpa [hj, back] using
        open_range2_transfer hN c d s t g hc hW prev (by dsimp [prev]; omega) (by dsimp [prev]; omega)
          (by dsimp [prev]; omega) 0 j y
    have noX (j : Fin 3) (hj : j ≠ 2) : (placed pos (![.X, axis j] : PauliWord 2)).coeff Q = 0 :=
      (mul_eq_zero.mp (dropLeft j hj .Y)).resolve_left (mul_ne_zero NZ plusI)
    have noY (j : Fin 3) (hj : j ≠ 2) : (placed pos (![.Y, axis j] : PauliWord 2)).coeff Q = 0 :=
      (mul_eq_zero.mp (dropLeft j hj .X)).resolve_left (mul_ne_zero NZ minusI)
    have xx := noX 0 (by decide)
    have xy := noX 1 (by decide)
    have yx := noY 0 (by decide)
    have yy := noY 1 (by decide)
    change (placed pos (![.X, .X] : PauliWord 2)).coeff Q = 0 at xx
    change (placed pos (![.X, .Y] : PauliWord 2)).coeff Q = 0 at xy
    change (placed pos (![.Y, .X] : PauliWord 2)).coeff Q = 0 at yx
    change (placed pos (![.Y, .Y] : PauliWord 2)).coeff Q = 0 at yy
    have right (i : Fin 3) (y : Pauli) :=
      open_range2_transfer hN c d s t g hc hW pos (by omega) hpR (by omega) i 2 y
    simp only [↓reduceIte] at right
    have yz : (placed pos (![.Y, .Z] : PauliWord 2)).coeff Q = 0 := by
      have eq := right 1 .Y
      simpa [axis, skew, Pauli.phase, Pauli.combine, yx, hd, minusI] using eq
    have parallel (y : Pauli) :
        (d : ℂ) * skew y .X * ((c : ℂ) * (placed pos (![.X, y.combine .X] : PauliWord 2)).coeff Q -
          (d : ℂ) * (placed pos (![.Z, y.combine .X] : PauliWord 2)).coeff Q) +
        (c : ℂ) * skew y .Z * ((c : ℂ) * (placed pos (![.X, y.combine .Z] : PauliWord 2)).coeff Q -
          (d : ℂ) * (placed pos (![.Z, y.combine .Z] : PauliWord 2)).coeff Q) = 0 := by
      have ex := right 0 y
      have ez := right 2 y
      simp [axis] at ex ez
      linear_combination (c : ℂ) * ex - (d : ℂ) * ez
    have zy : (placed pos (![.Z, .Y] : PauliWord 2)).coeff Q = 0 := by
      have eq := parallel .Z
      simpa [skew, Pauli.phase, Pauli.combine, xy, plusI, hd] using eq
    have zz : (d : ℂ) * (placed pos (![.Z, .Z] : PauliWord 2)).coeff Q =
        (c : ℂ) * ((placed pos (![.X, .Z] : PauliWord 2)).coeff Q +
          (placed pos (![.Z, .X] : PauliWord 2)).coeff Q) := by
      have eq := parallel .Y
      simp only [skew, Pauli.phase, Pauli.combine, sub_neg_eq_add, xx, mul_zero, zero_sub, mul_neg] at eq
      apply mul_left_injective₀ (mul_ne_zero NZ (show (2 : ℂ) * Complex.I ≠ 0 by norm_num))
      linear_combination eq
    exact ⟨xx, xy, yx, yy, yz, zy, zz⟩
  have hZX (pos : Fin N) (hpL : L + 1 ≤ pos.val) (hpR : pos.val + 2 ≤ R) :
      (placed pos (![.Z, .X] : PauliWord 2)).coeff Q = 0 := by
    have sh := hshape pos hpL hpR
    have probe := open_range2_two_site_probe hN (canonical c d s t g) hc hW pos
      (by omega) (by omega) (by omega) .Y .X (by decide) (by decide)
    simp [canonical, axis, Fin.sum_univ_three, termResponse_bond_self _ pos (by omega),
      termResponse_bond_field0 _ pos (by omega), termResponse_bond_field1 _ pos (by omega),
      skew, Pauli.phase, Pauli.combine, sh.xx, sh.xy, sh.yy, sh.yz, sh.zy] at probe
    exact (probe.resolve_left (not_or.mpr ⟨hs, hd⟩)).resolve_left minusI
  have hXZ_step (pos : Fin N) (hpL : L + 1 ≤ pos.val) (hpR : pos.val + 2 ≤ R) :
      (placed (offset pos 1) (![.X, .Z] : PauliWord 2)).coeff Q =
      (placed pos (![.X, .Z] : PauliWord 2)).coeff Q := by
    have sh := hshape pos hpL hpR
    have eq := open_range2_transfer hN c d s t g hc hW pos (by omega) hpR (by omega) 0 2 .Y
    have eq' : (d : ℂ) * (Complex.I + Complex.I) * (placed (offset pos 1) (![.X, .Z] : PauliWord 2)).coeff Q +
        (d : ℂ) * (-Complex.I - Complex.I) * (placed pos (![.X, .Z] : PauliWord 2)).coeff Q = 0 := by
      simpa [axis, skew, Pauli.phase, Pauli.combine, sh.xx] using eq
    have nz : (d : ℂ) * (2 * Complex.I) ≠ 0 := mul_ne_zero NZ (by norm_num)
    apply mul_left_injective₀ nz
    linear_combination eq'
  let p3 : Fin N := ⟨L + 3, by omega⟩
  let p4 : Fin N := ⟨L + 4, by omega⟩
  let lam : ℂ := (placed p3 (![.X, .Z] : PauliWord 2)).coeff Q / (d : ℂ)
  refine ⟨lam, ?_⟩
  let Q1 := Q - lam • hamiltonian .openFree (canonical c d s t g) N
  have hc1 : Commute (hamiltonian .openFree (canonical c d s t g) N) Q1 :=
    hc.sub_right ((Commute.refl _).smul_right lam)
  have hW1 : WindowRangeLE Q1 L R 2 :=
    windowRangeLE_sub hW (windowRangeLE_smul lam
      (windowRangeLE_of_rangeLE (by omega) (hamiltonian_mem_rangeLE .openFree (canonical c d s t g) N) L R))
  have hbond_zero (pos : Fin N) (hpos : pos = p3 ∨ pos = p4) (a b : Pauli) (ha : a ≠ .I) (hb : b ≠ .I) :
      (placed pos (![a, b] : PauliWord 2)).coeff Q1 = 0 := by
    have hpL : L + 1 ≤ pos.val := by rcases hpos with rfl | rfl <;> dsimp [p3, p4] <;> omega
    have hpR : pos.val + 2 ≤ R := by rcases hpos with rfl | rfl <;> dsimp [p3, p4] <;> omega
    have hpN : pos.val + 2 ≤ N := by omega
    have sh := hshape pos hpL hpR
    have hzx := hZX pos hpL hpR
    have hxz_eq : (placed pos (![.X, .Z] : PauliWord 2)).coeff Q = lam * (d : ℂ) := by
      have hlam : lam * (d : ℂ) = (placed p3 (![.X, .Z] : PauliWord 2)).coeff Q := div_mul_cancel₀ _ NZ
      rw [hlam]
      rcases hpos with rfl | rfl
      · rfl
      · have h34 : offset p3 1 = p4 := Fin.ext (by
          simp [p3, p4, Chain.offset, Nat.mod_eq_of_lt (by omega : L + 3 + 1 < N)])
        rw [← h34]
        exact hXZ_step p3 (by dsimp [p3]; omega) (by dsimp [p3]; omega)
    have hzz_eq : (placed pos (![.Z, .Z] : PauliWord 2)).coeff Q = lam * (c : ℂ) := by
      have hzz := sh.zz
      rw [hzx, add_zero, hxz_eq] at hzz
      exact (mul_left_injective₀ NZ) (by linear_combination hzz)
    have hcoef (i j : Fin 3) :
        (placed pos (![axis i, axis j] : PauliWord 2)).coeff Q1 =
        (placed pos (![axis i, axis j] : PauliWord 2)).coeff Q -
          lam * ((canonical c d s t g).J i j : ℂ) := by
      simp only [Q1, PauliWord.coeff_sub, PauliWord.coeff_smul, coeff_bond_hamiltonian hN _ pos hpN]
    cases a <;> cases b
    all_goals try exact (ha rfl).elim
    all_goals try exact (hb rfl).elim
    · simpa [axis, canonical, sh.xx] using hcoef 0 0
    · simpa [axis, canonical, sh.xy] using hcoef 0 1
    · simpa [axis, canonical, hxz_eq] using hcoef 0 2
    · simpa [axis, canonical, sh.yx] using hcoef 1 0
    · simpa [axis, canonical, sh.yy] using hcoef 1 1
    · simpa [axis, canonical, sh.yz] using hcoef 1 2
    · simpa [axis, canonical, hzx] using hcoef 2 0
    · simpa [axis, canonical, sh.zy] using hcoef 2 1
    · simpa [axis, canonical, hzz_eq] using hcoef 2 2
  have h1_eq (pos : Fin N) (hpN : pos.val + 2 ≤ N) (a : Pauli) :
      placed pos (![.I, a] : PauliWord 2) = placed ⟨pos.val + 1, by omega⟩ (![a] : PauliWord 1) := by
    funext r
    rw [placed_bond_eq pos hpN, placed_field_eq]
    by_cases h1 : r = ⟨pos.val + 1, by omega⟩
    · subst h1; dsimp; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right h1]; split_ifs <;> first | rfl | exact (h1 (Fin.ext (by assumption))).elim
  have h0_eq (pos : Fin N) (hpN : pos.val + 2 ≤ N) (a : Pauli) :
      placed pos (![a, .I] : PauliWord 2) = placed pos (![a] : PauliWord 1) := by
    funext r
    rw [placed_bond_eq pos hpN, placed_field_eq]
    by_cases h0 : r = pos
    · subst h0; simp
    · rw [ite_eq_right h0, ite_eq_right (fun h => h0 (Fin.ext h))]; split_ifs <;> rfl
  have hp3N : p3.val + 2 ≤ N := by dsimp [p3]; omega
  have hp4N : p4.val + 2 ≤ N := by dsimp [p4]; omega
  have h3_zero (a b : Pauli) (ha : a ≠ .I) (hb : b ≠ .I) := hbond_zero p3 (Or.inl rfl) a b ha hb
  have h4_zero (a b : Pauli) (ha : a ≠ .I) (hb : b ≠ .I) := hbond_zero p4 (Or.inr rfl) a b ha hb
  have h3_XX := h3_zero .X .X (by decide) (by decide)
  have h3_YY := h3_zero .Y .Y (by decide) (by decide)
  have h3_XY := h3_zero .X .Y (by decide) (by decide)
  have h3_XZ := h3_zero .X .Z (by decide) (by decide)
  have h3_YX := h3_zero .Y .X (by decide) (by decide)
  have h3_ZX := h3_zero .Z .X (by decide) (by decide)
  have h3_ZY := h3_zero .Z .Y (by decide) (by decide)
  have h3_YZ := h3_zero .Y .Z (by decide) (by decide)
  have h4_XX := h4_zero .X .X (by decide) (by decide)
  have h4_XZ := h4_zero .X .Z (by decide) (by decide)
  have h4_YX := h4_zero .Y .X (by decide) (by decide)
  have h4_YY := h4_zero .Y .Y (by decide) (by decide)
  have h4_ZX := h4_zero .Z .X (by decide) (by decide)
  have h4_ZZ := h4_zero .Z .Z (by decide) (by decide)
  have hsite_Y : (placed p4 (![.Y] : PauliWord 1)).coeff Q1 = 0 := by
    have pr := open_range2_two_site_probe hN (canonical c d s t g) hc1 hW1 p3
      (by dsimp [p3]; omega) (by dsimp [p3]; omega) hp3N .X .X (by decide) (by decide)
    have h34 : (⟨p3.val + 1, by dsimp [p3]; omega⟩ : Fin N) = p4 := Fin.ext rfl
    simp only [termResponse_bond_self _ p3 hp3N, termResponse_bond_field0 _ p3 hp3N,
      termResponse_bond_field1 _ p3 hp3N] at pr
    simp [canonical, axis, Fin.sum_univ_three, skew, Pauli.phase, Pauli.combine, h1_eq p3 hp3N, h34,
      h3_YY, h3_XY, h3_XZ, h3_YX, h3_ZX, h3_ZY, h3_YZ] at pr
    exact (pr.resolve_left hd).resolve_left minusI
  have hsite_X : (placed p4 (![.X] : PauliWord 1)).coeff Q1 = 0 := by
    have pr := open_range2_two_site_probe hN (canonical c d s t g) hc1 hW1 p3
      (by dsimp [p3]; omega) (by dsimp [p3]; omega) hp3N .X .Y (by decide) (by decide)
    have h34 : (⟨p3.val + 1, by dsimp [p3]; omega⟩ : Fin N) = p4 := Fin.ext rfl
    simp only [termResponse_bond_self _ p3 hp3N, termResponse_bond_field0 _ p3 hp3N,
      termResponse_bond_field1 _ p3 hp3N] at pr
    simp [canonical, axis, Fin.sum_univ_three, skew, Pauli.phase, Pauli.combine, h1_eq p3 hp3N, h34,
      h3_XX, h3_YY, h3_XZ, h3_YX, h3_ZX, h3_ZY, h3_YZ] at pr
    exact pr.resolve_left hd
  have hsite_Z : (placed p4 (![.Z] : PauliWord 1)).coeff Q1 = 0 := by
    have pr := open_range2_two_site_probe hN (canonical c d s t g) hc1 hW1 p4
      (by dsimp [p4]; omega) (by dsimp [p4]; omega) hp4N .Y .Z (by decide) (by decide)
    simp only [termResponse_bond_self _ p4 hp4N, termResponse_bond_field0 _ p4 hp4N,
      termResponse_bond_field1 _ p4 hp4N] at pr
    simp [canonical, axis, Fin.sum_univ_three, skew, Pauli.phase, Pauli.combine, h0_eq p4 hp4N, hsite_X,
      h4_XX, h4_XZ, h4_YX, h4_YY, h4_ZX, h4_ZZ] at pr
    exact (pr.resolve_left hd).resolve_left minusI
  dsimp only
  intro w hw4
  by_cases hother : ∃ j : Fin N, j ≠ p4 ∧ w j ≠ .I
  · obtain ⟨j, hne, hwj⟩ := hother
    by_cases hsep : j.val + 2 ≤ p4.val ∨ p4.val + 2 ≤ j.val
    · rcases hsep with hlt | hgt
      · exact hW1 w ⟨p4, by dsimp [p4]; omega, by dsimp [p4]; omega, hw4⟩ ⟨j, p4, hwj, hw4, hlt⟩
      · exact hW1 w ⟨p4, by dsimp [p4]; omega, by dsimp [p4]; omega, hw4⟩ ⟨p4, j, hw4, hwj, hgt⟩
    · -- j is adjacent to p4 (either p3 or p4 + 1)
      have hne_val : j.val ≠ p4.val := fun h => hne (Fin.ext h)
      by_cases hj3 : j.val = p3.val
      · by_cases hthird : ∃ r : Fin N, r ≠ p3 ∧ r ≠ p4 ∧ w r ≠ .I
        · obtain ⟨r, hr3, hr4, hwr⟩ := hthird
          by_cases hlt : r.val < p3.val
          · exact hW1 w ⟨p4, by dsimp [p4]; omega, by dsimp [p4]; omega, hw4⟩ ⟨r, p4, hwr, hw4, by dsimp [p3, p4] at *; omega⟩
          · have hgt : p4.val < r.val := by
              have h1 : r.val ≠ p3.val := fun h => hr3 (Fin.ext h)
              have h2 : r.val ≠ p4.val := fun h => hr4 (Fin.ext h)
              dsimp [p3, p4] at *; omega
            exact hW1 w ⟨p4, by dsimp [p4]; omega, by dsimp [p4]; omega, hw4⟩ ⟨j, r, hwj, hwr, by dsimp [p3, p4] at *; omega⟩
        · push Not at hthird
          have hw_eq : w = placed p3 (![w p3, w p4] : PauliWord 2) := by
            funext r
            rw [placed_bond_eq p3 (by dsimp [p3]; omega)]
            by_cases r3 : r.val = p3.val
            · rw [ite_eq_left r3, show r = p3 from Fin.ext r3]
            · by_cases r4 : r.val = p3.val + 1
              · rw [ite_eq_right r3, ite_eq_left r4, show r = p4 from Fin.ext (by dsimp [p3, p4] at *; omega)]
              · rw [ite_eq_right r3, ite_eq_right r4]
                exact hthird r (fun h => r3 (congrArg Fin.val h))
                  (fun h => r4 (by have := congrArg Fin.val h; dsimp [p3, p4] at *; omega))
          rw [hw_eq]
          have hw3 : w p3 ≠ .I := by rwa [show p3 = j from Fin.ext hj3.symm]
          exact hbond_zero p3 (Or.inl rfl) (w p3) (w p4) hw3 hw4
      · have hj5 : j.val = p4.val + 1 := by dsimp [p3, p4] at *; omega
        by_cases hthird : ∃ r : Fin N, r ≠ p4 ∧ r ≠ j ∧ w r ≠ .I
        · obtain ⟨r, hr4, hr5, hwr⟩ := hthird
          by_cases hlt : r.val < p4.val
          · exact hW1 w ⟨p4, by dsimp [p4]; omega, by dsimp [p4]; omega, hw4⟩ ⟨r, j, hwr, hwj, by omega⟩
          · have hgt : j.val < r.val := by
              have h1 : r.val ≠ p4.val := fun h => hr4 (Fin.ext h)
              have h2 : r.val ≠ j.val := fun h => hr5 (Fin.ext h)
              omega
            exact hW1 w ⟨p4, by dsimp [p4]; omega, by dsimp [p4]; omega, hw4⟩ ⟨p4, r, hw4, hwr, by omega⟩
        · push Not at hthird
          have hw_eq : w = placed p4 (![w p4, w j] : PauliWord 2) := by
            funext r
            rw [placed_bond_eq p4 (by dsimp [p4]; omega)]
            by_cases r4 : r.val = p4.val
            · rw [ite_eq_left r4, show r = p4 from Fin.ext r4]
            · by_cases r5 : r.val = p4.val + 1
              · rw [ite_eq_right r4, ite_eq_left r5, show r = j from Fin.ext (by omega)]
              · rw [ite_eq_right r4, ite_eq_right r5]
                exact hthird r (fun h => r4 (congrArg Fin.val h))
                  (fun h => r5 (by have := congrArg Fin.val h; omega))
          rw [hw_eq]
          exact hbond_zero p4 (Or.inr rfl) (w p4) (w j) hw4 hwj
  · have hall : ∀ j : Fin N, j ≠ p4 → w j = .I := fun j hj => by
      by_contra h; exact hother ⟨j, hj, h⟩
    have hw_eq : w = placed p4 (![w p4] : PauliWord 1) := by
      funext r
      rw [placed_field_eq]
      by_cases hr : r = p4
      · subst r; simp
      · rw [ite_eq_right hr]; exact hall r hr
    rw [hw_eq]
    cases ha : w p4
    · exact (hw4 ha).elim
    · exact hsite_X
    · exact hsite_Y
    · exact hsite_Z

/-! ### Section 5: Block-matrix algebra (`slice0`, `sliceLast`) and finite-segment commutant theorem -/

private def slice0 {m : ℕ} (Q : Op (Fin 2) (Fin (m + 1))) (i j : Fin 2) : Op (Fin 2) (Fin m) :=
  fun x y => Q (Fin.cons i x) (Fin.cons j y)

private def kron0 {m : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ) (A : Op (Fin 2) (Fin m)) :
    Op (Fin 2) (Fin (m + 1)) :=
  fun x y => M (x 0) (y 0) * A (Fin.tail x) (Fin.tail y)

private lemma ext_slice0 {m : ℕ} {A B : Op (Fin 2) (Fin (m + 1))}
    (h : ∀ i j, slice0 A i j = slice0 B i j) : A = B := by
  ext x y
  rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y]
  exact congrFun (congrFun (h (x 0) (y 0)) (Fin.tail x)) (Fin.tail y)

private lemma slice0_add {m : ℕ} (A B : Op (Fin 2) (Fin (m + 1))) (i j : Fin 2) :
    slice0 (A + B) i j = slice0 A i j + slice0 B i j := rfl

private lemma slice0_sub {m : ℕ} (A B : Op (Fin 2) (Fin (m + 1))) (i j : Fin 2) :
    slice0 (A - B) i j = slice0 A i j - slice0 B i j := rfl

private lemma slice0_smul {m : ℕ} (c : ℂ) (A : Op (Fin 2) (Fin (m + 1))) (i j : Fin 2) :
    slice0 (c • A) i j = c • slice0 A i j := rfl

private lemma slice0_kron0 {m : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ) (A : Op (Fin 2) (Fin m)) (i j : Fin 2) :
    slice0 (kron0 M A) i j = M i j • A := by
  ext x y; simp [slice0, kron0]

private lemma slice0_mul {m : ℕ} (A B : Op (Fin 2) (Fin (m + 1))) (i j : Fin 2) :
    slice0 (A * B) i j = ∑ k : Fin 2, slice0 A i k * slice0 B k j := by
  ext x y
  simp only [slice0, Matrix.mul_apply, Matrix.sum_apply]
  have heq : (∑ z : Fin (m + 1) → Fin 2, A (Fin.cons i x) z * B z (Fin.cons j y)) =
      ∑ p : Fin 2 × (Fin m → Fin 2), A (Fin.cons i x) (Fin.cons p.1 p.2) * B (Fin.cons p.1 p.2) (Fin.cons j y) := by
    let e : (Fin (m + 1) → Fin 2) ≃ Fin 2 × (Fin m → Fin 2) :=
      { toFun := fun z => (z 0, Fin.tail z)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun z => Fin.cons_self_tail z
        right_inv := fun p => Prod.ext rfl (funext fun _ => rfl) }
    refine Fintype.sum_equiv e _ _ (fun z => ?_)
    have hcons : Fin.cons (z 0) (Fin.tail z) = z := Fin.cons_self_tail z
    change A (Fin.cons i x) z * B z (Fin.cons j y) =
      A (Fin.cons i x) (Fin.cons (z 0) (Fin.tail z)) * B (Fin.cons (z 0) (Fin.tail z)) (Fin.cons j y)
    rw [hcons]
  rw [heq, Fintype.sum_prod_type]

private lemma kron0_mul {m : ℕ} (M N : Matrix (Fin 2) (Fin 2) ℂ) (A B : Op (Fin 2) (Fin m)) :
    kron0 M A * kron0 N B = kron0 (M * N) (A * B) := by
  apply ext_slice0; intro i j
  rw [slice0_mul, slice0_kron0]
  simp only [slice0_kron0, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_apply,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => by rw [mul_comm]

private lemma kron0_one {m : ℕ} : kron0 (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Op (Fin 2) (Fin m)) = 1 := by
  ext x y
  simp only [kron0, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    by_cases h0 : x 0 = y 0
    · have htail : Fin.tail x ≠ Fin.tail y := fun ht => hxy (by
        rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h0, ht])
      simp [h0, htail]
    · simp [h0]

private lemma kron0_add_left {m : ℕ} (M N : Matrix (Fin 2) (Fin 2) ℂ) (A : Op (Fin 2) (Fin m)) :
    kron0 (M + N) A = kron0 M A + kron0 N A := by
  ext x y; simp [kron0, add_mul]

private lemma kron0_add_right {m : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ) (A B : Op (Fin 2) (Fin m)) :
    kron0 M (A + B) = kron0 M A + kron0 M B := by
  ext x y; simp [kron0, mul_add]

private lemma kron0_smul_left {m : ℕ} (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (A : Op (Fin 2) (Fin m)) :
    kron0 (c • M) A = c • kron0 M A := by
  ext x y; simp [kron0, mul_assoc]

private lemma kron0_smul_right {m : ℕ} (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (A : Op (Fin 2) (Fin m)) :
    kron0 M (c • A) = c • kron0 M A := by
  ext x y; simp [kron0]; ring

private lemma kron0_site0 {m : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.site M (0 : Fin (m + 1)) = kron0 M 1 := by
  ext x y
  simp only [Op.site, Op.tensor_apply, kron0, Matrix.one_apply, Fin.prod_univ_succ,
    Function.update_self]
  by_cases ht : Fin.tail x = Fin.tail y
  · rw [ite_eq_left ht, mul_one]
    have hprod : (∏ i : Fin m, (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (0 : Fin (m + 1)) M i.succ)
        (x i.succ) (y i.succ)) = 1 :=
      Finset.prod_eq_one fun i _ => by
        rw [Function.update_of_ne (Fin.succ_ne_zero i)]
        have : x i.succ = y i.succ := congrFun ht i
        rw [this, Matrix.one_apply_eq]
    rw [hprod, mul_one]
  · rw [ite_eq_right ht, mul_zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ht
    have hprod : (∏ j : Fin m, (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (0 : Fin (m + 1)) M j.succ)
        (x j.succ) (y j.succ)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [Function.update_of_ne (Fin.succ_ne_zero i)]
      exact Matrix.one_apply_ne hi
    rw [hprod, mul_zero]

private lemma kron0_embed_succ {m : ℕ} (A : Op (Fin 2) (Fin m)) :
    Op.embed (Fin.succEmb m) A = kron0 1 A := by
  ext x y
  simp only [Op.embed_apply, kron0, Matrix.one_apply, Function.comp_def]
  by_cases h0 : x 0 = y 0
  · have hcond : ∀ i : Fin (m + 1), (∀ a : Fin m, Fin.succEmb m a ≠ i) → x i = y i := by
      intro i hi
      revert hi; refine Fin.cases (fun _ => h0) (fun j hi => (hi j (Fin.ext rfl)).elim) i
    rw [ite_eq_left hcond, ite_eq_left h0, one_mul]; rfl
  · have hcond : ¬ ∀ i : Fin (m + 1), (∀ a : Fin m, Fin.succEmb m a ≠ i) → x i = y i := by
      intro h; exact h0 (h 0 (fun a => Fin.succ_ne_zero a))
    rw [ite_eq_right hcond, ite_eq_right h0, zero_mul]

private lemma scalar_of_comm_X_Z (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : Commute Pauli.X.matrix M) (hZ : Commute Pauli.Z.matrix M) :
    ∃ α : ℂ, M = α • 1 := by
  have eZ01 := congrFun (congrFun hZ.eq 0) 1
  have eZ10 := congrFun (congrFun hZ.eq 1) 0
  have eX01 := congrFun (congrFun hX.eq 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Pauli.matrix, Matrix.of_apply, Matrix.cons_val',
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, zero_mul, neg_mul, mul_one, mul_zero, mul_neg, add_zero, zero_add] at eZ01 eZ10 eX01
  have h01 : M 0 1 = 0 := by
    have : (2 : ℂ) * M 0 1 = 0 := by linear_combination eZ01
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have h10 : M 1 0 = 0 := by
    have : (2 : ℂ) * M 1 0 = 0 := by linear_combination -eZ10
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have h11 : M 1 1 = M 0 0 := eX01
  refine ⟨M 0 0, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h11]

private lemma scalar_of_comm_Z_Y (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hZ : Commute Pauli.Z.matrix M) (hY : Commute Pauli.Y.matrix M) :
    ∃ α : ℂ, M = α • 1 := by
  have hX : Commute Pauli.X.matrix M := by
    have hYZ : Pauli.X.matrix = (-Complex.I) • (Pauli.Y.matrix * Pauli.Z.matrix) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Pauli.matrix]
    rw [hYZ]
    exact (show Commute (Pauli.Y.matrix * Pauli.Z.matrix) M by rw [Commute, SemiconjBy, mul_assoc, hZ.eq, ← mul_assoc, hY.eq, mul_assoc]).smul_left _
  exact scalar_of_comm_X_Z M hX hZ

private lemma comm_kron0_Z_iff {m : ℕ} (Q : Op (Fin 2) (Fin (m + 1))) :
    Commute (kron0 Pauli.Z.matrix (1 : Op (Fin 2) (Fin m))) Q ↔
      slice0 Q 0 1 = 0 ∧ slice0 Q 1 0 = 0 := by
  constructor
  · intro h
    have e01 := congrArg (fun M => slice0 M 0 1) h.eq
    have e10 := congrArg (fun M => slice0 M 1 0) h.eq
    simp only [slice0_mul, Fin.sum_univ_two, slice0_kron0, Pauli.matrix, Matrix.of_apply,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_smul, zero_smul, neg_smul, one_mul, mul_one,
      zero_mul, mul_zero, neg_mul, mul_neg, add_zero, zero_add] at e01 e10
    constructor
    · ext x y
      have := congrFun (congrFun e01 x) y
      simp only [Matrix.neg_apply] at this
      have : (2 : ℂ) * slice0 Q 0 1 x y = 0 := by linear_combination this
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    · ext x y
      have := congrFun (congrFun e10 x) y
      simp only [Matrix.neg_apply] at this
      have : (2 : ℂ) * slice0 Q 1 0 x y = 0 := by linear_combination -this
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  · rintro ⟨h01, h10⟩
    apply ext_slice0; intro i j
    simp only [slice0_mul, Fin.sum_univ_two, slice0_kron0, Pauli.matrix, Matrix.of_apply,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    fin_cases i <;> fin_cases j <;> simp [h01, h10]

private lemma eq_kron0_one_of_comm_X_Z {m : ℕ} (Q : Op (Fin 2) (Fin (m + 1)))
    (hX : Commute (kron0 Pauli.X.matrix (1 : Op (Fin 2) (Fin m))) Q)
    (hZ : Commute (kron0 Pauli.Z.matrix (1 : Op (Fin 2) (Fin m))) Q) :
    Q = kron0 1 (slice0 Q 0 0) := by
  obtain ⟨h01, h10⟩ := (comm_kron0_Z_iff Q).mp hZ
  have e01 := congrArg (fun M => slice0 M 0 1) hX.eq
  simp only [slice0_mul, Fin.sum_univ_two, slice0_kron0, Pauli.matrix, Matrix.of_apply,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_smul, zero_smul, one_mul, mul_one,
    zero_mul, mul_zero, add_zero, zero_add] at e01
  apply ext_slice0; intro i j
  rw [slice0_kron0]
  fin_cases i <;> fin_cases j <;> simp [h01, h10, e01]

private lemma comm_kron0_one_iff {m : ℕ} (A : Op (Fin 2) (Fin m)) (Q : Op (Fin 2) (Fin (m + 1))) :
    Commute (kron0 1 A) Q ↔ ∀ i j, Commute A (slice0 Q i j) := by
  constructor
  · intro h i j
    have e := congrArg (fun M => slice0 M i j) h.eq
    simp only [slice0_mul, Fin.sum_univ_two, slice0_kron0, Matrix.one_apply] at e
    fin_cases i <;> fin_cases j <;> simpa [Commute, SemiconjBy] using e
  · intro h
    apply ext_slice0; intro i j
    simp only [slice0_mul, Fin.sum_univ_two, slice0_kron0, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simpa using (h _ _).eq

private lemma kron0_eq_of_slices_scalar {m : ℕ} (Q : Op (Fin 2) (Fin (m + 1)))
    (h : ∀ i j, ∃ α : ℂ, slice0 Q i j = α • (1 : Op (Fin 2) (Fin m))) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ, Q = kron0 M 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := fun i j => (h i j).choose
  refine ⟨M, ext_slice0 fun i j => ?_⟩
  rw [slice0_kron0]
  exact (h i j).choose_spec

/-- Canonical open-chain Hamiltonian recursive decomposition at site 0. -/
private noncomputable def LMat (c d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (d : ℂ) • Pauli.X.matrix + (c : ℂ) • Pauli.Z.matrix

private noncomputable def LpMat (c d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (d : ℂ) • Pauli.Z.matrix - (c : ℂ) • Pauli.X.matrix

private lemma LMat_sq {c d : ℝ} (unit : c ^ 2 + d ^ 2 = 1) : LMat c d * LMat c d = 1 := by
  have hu : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by exact_mod_cast unit
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [LMat, Pauli.matrix, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ite_true, ite_false];
     first | ring1 | linear_combination hu)

private lemma LpMat_sq {c d : ℝ} (unit : c ^ 2 + d ^ 2 = 1) : LpMat c d * LpMat c d = 1 := by
  have hu : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by exact_mod_cast unit
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [LpMat, Pauli.matrix, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ite_true, ite_false];
     first | ring1 | linear_combination hu)

private lemma LMat_LpMat_anti {c d : ℝ} : LMat c d * LpMat c d + LpMat c d * LMat c d = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [LMat, LpMat, Pauli.matrix]

private lemma LMat_Y_anti {c d : ℝ} : LMat c d * Pauli.Y.matrix + Pauli.Y.matrix * LMat c d = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [LMat, Pauli.matrix]; ring1)

private lemma LpMat_Y_anti {c d : ℝ} : LpMat c d * Pauli.Y.matrix + Pauli.Y.matrix * LpMat c d = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [LpMat, Pauli.matrix]; ring1)

private lemma Z_eq_LMat_LpMat {c d : ℝ} (unit : c ^ 2 + d ^ 2 = 1) :
    Pauli.Z.matrix = (c : ℂ) • LMat c d + (d : ℂ) • LpMat c d := by
  have hu : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by exact_mod_cast unit
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [LMat, LpMat, Pauli.matrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Fin.zero_eta, Fin.mk_one];
     first | ring1 | linear_combination -hu | linear_combination hu)

private lemma scalar_of_comm_L_Lp {c d : ℝ} (unit : c ^ 2 + d ^ 2 = 1)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (hL : Commute (LMat c d) M) (hLp : Commute (LpMat c d) M) :
    ∃ α : ℂ, M = α • 1 := by
  have hZ : Commute Pauli.Z.matrix M := by
    rw [Z_eq_LMat_LpMat unit]
    exact (hL.smul_left _).add_left (hLp.smul_left _)
  have hX : Commute Pauli.X.matrix M := by
    have hXe : Pauli.X.matrix = (d : ℂ) • LMat c d - (c : ℂ) • LpMat c d := by
      have hu : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by exact_mod_cast unit
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [LMat, LpMat, Pauli.matrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Fin.zero_eta, Fin.mk_one];
         first | ring1 | linear_combination -hu)
    rw [hXe]
    exact (hL.smul_left _).sub_left (hLp.smul_left _)
  exact scalar_of_comm_X_Z M hX hZ

private lemma hamiltonian_open_one (c d s t g : ℝ) :
    hamiltonian .openFree (canonical c d s t g) 1 =
      Op.site (((s * d : ℝ) : ℂ) • Pauli.X.matrix + ((-g : ℝ) : ℂ) • Pauli.Y.matrix +
        ((s * c + t : ℝ) : ℂ) • Pauli.Z.matrix) (0 : Fin 1) := by
  have h1 : ¬ (2 ≤ (1 : ℕ)) := by decide
  unfold hamiltonian
  rw [dite_eq_right h1, zero_add]
  simp only [canonical, axis, Fin.sum_univ_three, Fin.sum_univ_one, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ext x y
  simp [Op.site, Op.tensor_apply]

private lemma hamiltonian_open_succ {m : ℕ} (hm : 1 ≤ m) (c d s t g : ℝ) :
    hamiltonian .openFree (canonical c d s t g) (m + 1) =
      kron0 1 (hamiltonian .openFree (canonical c d s t g) m) +
      kron0 (LMat c d) (Op.site Pauli.Z.matrix ⟨0, hm⟩) +
      kron0 (((s * d : ℝ) : ℂ) • Pauli.X.matrix + ((-g : ℝ) : ℂ) • Pauli.Y.matrix +
        ((s * c + t : ℝ) : ℂ) • Pauli.Z.matrix) 1 := by
  have hm2 : 2 ≤ m + 1 := by omega
  have hbond_embed (j : Fin m) :
      Op.embed (Chain.shift j.castSucc hm2) (bondDensity (canonical c d s t g)) =
      if hj : j.val = 0 then kron0 (LMat c d) (Op.site Pauli.Z.matrix ⟨0, hm⟩)
      else kron0 1 (Op.embed (Chain.shift ⟨j.val - 1, by omega⟩ (show 2 ≤ m by omega))
        (bondDensity (canonical c d s t g))) := by
    by_cases hj : j.val = 0
    · rw [dite_eq_left hj]
      have hj0 : j = ⟨0, hm⟩ := Fin.ext hj
      subst hj0
      have hbd : bondDensity (canonical c d s t g) =
          (d : ℂ) • PauliWord.matrix (![Pauli.X, Pauli.Z] : PauliWord 2) +
          (c : ℂ) • PauliWord.matrix (![Pauli.Z, Pauli.Z] : PauliWord 2) := by
        simp [bondDensity, canonical, axis, Fin.sum_univ_three, PauliWord.matrix]
      have hcast0 : (⟨0, hm⟩ : Fin m).castSucc = (0 : Fin (m + 1)) := Fin.ext rfl
      rw [hcast0, hbd, Op.embed_add, Op.embed_smul, Op.embed_smul]
      rw [embed_placed_open, embed_placed_open, LMat, kron0_add_left, kron0_smul_left, kron0_smul_left]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have h0m : (⟨0, hm⟩ : Fin (m' + 1)) = 0 := rfl
      rw [h0m]
      have hI : Pauli.I.matrix = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [Pauli.matrix]
      have hterm (p : Pauli) :
          (placed (0 : Fin (m' + 1 + 1)) (![p, Pauli.Z] : PauliWord 2)).matrix =
          kron0 p.matrix (Op.site Pauli.Z.matrix (0 : Fin (m' + 1))) := by
        ext x y
        simp only [PauliWord.matrix, PauliString.toOp, Op.tensor_apply, kron0, Op.site]
        rw [Fin.prod_univ_succ, placed_bond_0 (0 : Fin (m' + 1 + 1)) hm2]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hi : i = 0
        · subst hi
          rw [Function.update_self,
            placed_bond_1 (0 : Fin (m' + 1 + 1)) hm2 p Pauli.Z (0 : Fin (m' + 1)).succ rfl]
          rfl
        · rw [Function.update_of_ne hi,
            placed_bond_out (0 : Fin (m' + 1 + 1)) hm2 p Pauli.Z i.succ
              (by simp) (by intro h; apply hi; ext; simp at h; omega), hI]
          rfl
      rw [hterm .X, hterm .Z]
    · rw [dite_eq_right hj]
      have h2m : 2 ≤ m := by have := j.isLt; omega
      rw [← kron0_embed_succ, Op.embed_embed]
      congr 1
      apply Function.Embedding.ext; intro a
      ext
      have ha := a.isLt; have hjlt := j.isLt
      simp only [Chain.shift, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
        Fin.val_castSucc, Fin.val_succ, Chain.offset, Fin.succEmb,
        Nat.mod_eq_of_lt (by omega : j.val + a.val < m + 1),
        Nat.mod_eq_of_lt (by omega : j.val - 1 + a.val < m)]
      omega
  have hsite_succ (a : Pauli) (j : Fin m) :
      Op.site a.matrix j.succ = kron0 1 (Op.site a.matrix j) := by
    rw [← kron0_embed_succ]
    ext x y
    simp only [Op.site, Op.embed_apply, Op.tensor_apply, Function.comp_def, Fin.prod_univ_succ,
      Function.update_of_ne (Fin.succ_ne_zero j).symm]
    by_cases h0 : x 0 = y 0
    · have hcond : ∀ i : Fin (m + 1), (∀ b : Fin m, Fin.succEmb m b ≠ i) → x i = y i :=
        fun i => Fin.cases (fun _ => h0) (fun b hi => (hi b (Fin.ext rfl)).elim) i
      rw [ite_eq_left hcond, h0, Matrix.one_apply_eq, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [Function.update_of_ne hij, Function.update_of_ne (show i.succ ≠ j.succ from fun h => hij (Fin.succ_injective _ h))]
    · have hcond : ¬ ∀ i : Fin (m + 1), (∀ b : Fin m, Fin.succEmb m b ≠ i) → x i = y i :=
        fun h => h0 (h 0 fun b => Fin.succ_ne_zero b)
      rw [ite_eq_right hcond, Matrix.one_apply_ne h0, zero_mul]
  -- Assemble the full Hamiltonian sum
  unfold hamiltonian
  rw [dite_eq_left hm2]
  have hbonds : Chain.translationSum .openFree hm2 (bondDensity (canonical c d s t g)) =
      kron0 (LMat c d) (Op.site Pauli.Z.matrix ⟨0, hm⟩) +
      (if h : 2 ≤ m then kron0 1 (Chain.translationSum .openFree h (bondDensity (canonical c d s t g))) else 0) := by
    unfold Chain.translationSum
    have hbij : (∑ j ∈ Boundary.openFree.starts (m + 1) 2,
        Op.embed (Chain.shift j hm2) (bondDensity (canonical c d s t g))) =
        ∑ j : Fin m, Op.embed (Chain.shift j.castSucc hm2) (bondDensity (canonical c d s t g)) := by
      refine Finset.sum_bij (fun j hj => (⟨j.val, by simp [Boundary.starts] at hj; omega⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨j.castSucc, by simp [Boundary.starts], Fin.ext rfl⟩)
        (fun j _ => rfl)
    rw [hbij]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Fin.sum_univ_succ]
    have h0 := hbond_embed (0 : Fin (m' + 1))
    simp only [Fin.val_zero] at h0
    rw [h0]
    congr 1
    by_cases hm' : m' = 0
    · subst hm'; simp
    · have h2m : 2 ≤ m' + 1 := by omega
      rw [dite_eq_left h2m]
      have hbij2 : (∑ j ∈ Boundary.openFree.starts (m' + 1) 2,
          Op.embed (Chain.shift j h2m) (bondDensity (canonical c d s t g))) =
          ∑ j : Fin m', Op.embed (Chain.shift j.castSucc h2m) (bondDensity (canonical c d s t g)) := by
        refine Finset.sum_bij (fun j hj => (⟨j.val, by simp [Boundary.starts] at hj; omega⟩ : Fin m'))
          (fun _ _ => Finset.mem_univ _)
          (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨j.castSucc, by simp [Boundary.starts], Fin.ext rfl⟩)
          (fun j _ => rfl)
      rw [hbij2]
      have hsum_k : kron0 1 (∑ j : Fin m', Op.embed (Chain.shift j.castSucc h2m) (bondDensity (canonical c d s t g))) =
          ∑ j : Fin m', kron0 1 (Op.embed (Chain.shift j.castSucc h2m) (bondDensity (canonical c d s t g))) := by
        rw [← kron0_embed_succ, Op.embed_sum]; simp [kron0_embed_succ]
      rw [hsum_k]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := hbond_embed j.succ
      simp only [Fin.val_succ, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel] at hj
      exact hj
  have hfields : (∑ α : Fin 3, ((canonical c d s t g).b α : ℂ) • ∑ j : Fin (m + 1), Op.site (axis α).matrix j) =
      kron0 (((s * d : ℝ) : ℂ) • Pauli.X.matrix + ((-g : ℝ) : ℂ) • Pauli.Y.matrix +
        ((s * c + t : ℝ) : ℂ) • Pauli.Z.matrix) 1 +
      kron0 1 (∑ α : Fin 3, ((canonical c d s t g).b α : ℂ) • ∑ j : Fin m, Op.site (axis α).matrix j) := by
    have hsplit (α : Fin 3) :
        (∑ j : Fin (m + 1), Op.site (axis α).matrix j) =
        kron0 (axis α).matrix 1 + kron0 1 (∑ j : Fin m, Op.site (axis α).matrix j) := by
      rw [Fin.sum_univ_succ, kron0_site0]
      congr 1
      rw [← kron0_embed_succ, Op.embed_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [kron0_embed_succ, hsite_succ]
    simp only [hsplit, smul_add, Finset.sum_add_distrib]
    congr 1
    · simp only [← kron0_smul_left]
      ext x y; simp [canonical, axis, Fin.sum_univ_three, kron0, Complex.real_smul]; ring
    · simp only [← kron0_embed_succ, ← Op.embed_smul, ← Op.embed_sum]
  rw [hbonds, hfields]
  split_ifs with h2m
  · rw [kron0_add_right]; abel
  · simp ; abel

/-- **Case 1 (`s ≠ 0`)** of the finite-segment commutant theorem:
`[H_open(m, c, d, s, t, g), P] = 0 ∧ [Z_0, P] = 0 ⇒ P ∈ span{1}`. -/
private lemma commutant_Z0_scalar_of_s_ne_zero {m : ℕ} (hm : 1 ≤ m)
    (c d s t g : ℝ) (hd : d ≠ 0) (hs : s ≠ 0)
    (P : Op (Fin 2) (Fin m))
    (hH : Commute (hamiltonian .openFree (canonical c d s t g) m) P)
    (hZ : Commute (Op.site Pauli.Z.matrix ⟨0, hm⟩) P) :
    ∃ α : ℂ, P = α • 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      -- Base m = 1
      rw [hamiltonian_open_one] at hH
      have hP1 : P = Op.site (fun i j => P (fun _ => i) (fun _ => j)) (0 : Fin 1) := by
        ext x y; simp only [Op.site, Op.tensor_apply, Fin.prod_univ_one]
        congr 1 <;> (funext k; fin_cases k; rfl)
      let M : Matrix (Fin 2) (Fin 2) ℂ := fun i j => P (fun _ => i) (fun _ => j)
      have hZM : Commute Pauli.Z.matrix M := by
        ext i j
        have e := congrFun (congrFun hZ.eq (fun _ => i)) (fun _ => j)
        simp only [Matrix.mul_apply, Op.site, Op.tensor_apply] at e ⊢
        have hsum (f : (Fin 1 → Fin 2) → ℂ) : (∑ z : Fin 1 → Fin 2, f z) = ∑ k : Fin 2, f (fun _ => k) :=
          Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ (fun z => by
            congr 1; funext a; fin_cases a; rfl)
        rw [hsum, hsum] at e
        simpa [Fin.prod_univ_one] using e
      have hHM : Commute (((s * d : ℝ) : ℂ) • Pauli.X.matrix + ((-g : ℝ) : ℂ) • Pauli.Y.matrix +
          ((s * c + t : ℝ) : ℂ) • Pauli.Z.matrix) M := by
        ext i j
        have e := congrFun (congrFun hH.eq (fun _ => i)) (fun _ => j)
        simp only [Matrix.mul_apply, Op.site, Op.tensor_apply, Fin.prod_univ_one, Function.update_self] at e ⊢
        have hsum (f : (Fin 1 → Fin 2) → ℂ) : (∑ z : Fin 1 → Fin 2, f z) = ∑ k : Fin 2, f (fun _ => k) :=
          Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ (fun z => by
            congr 1; funext a; fin_cases a; rfl)
        rw [hsum, hsum] at e
        simpa [Fin.prod_univ_one] using e
      have hodd : Commute (((s * d : ℝ) : ℂ) • Pauli.X.matrix + ((-g : ℝ) : ℂ) • Pauli.Y.matrix) M := by
        have := hHM.sub_left (hZM.smul_left ((s * c + t : ℝ) : ℂ))
        simpa [add_sub_cancel_right] using this
      -- Since [Z, M] = 0, M is diagonal; (0,1) entry of [s d X - g Y, M] = 0 gives (s d + i g)(M 1 1 - M 0 0) = 0
      have eZ01 := congrFun (congrFun hZM.eq 0) 1
      have eZ10 := congrFun (congrFun hZM.eq 1) 0
      have eO01 := congrFun (congrFun hodd.eq 0) 1
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Pauli.matrix, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Matrix.cons_val_one] at eZ01 eZ10 eO01
      have h01 : M 0 1 = 0 := by
        have : (2 : ℂ) * M 0 1 = 0 := by linear_combination eZ01
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have h10 : M 1 0 = 0 := by
        have : (2 : ℂ) * M 1 0 = 0 := by linear_combination -eZ10
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have hne : ((s * d : ℝ) : ℂ) + (g : ℂ) * Complex.I ≠ 0 := by
        intro hz
        have hre := congrArg Complex.re hz
        simp at hre
        exact hre.elim hs hd
      have h11 : M 1 1 = M 0 0 := by
        have hdiff : (((s * d : ℝ) : ℂ) + (g : ℂ) * Complex.I) * (M 1 1 - M 0 0) = 0 := by
          simp [h01] at eO01; push_cast; linear_combination eO01
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)
      refine ⟨M 0 0, ?_⟩
      ext x y
      have hx : x = fun _ => x 0 := funext fun a => by fin_cases a; rfl
      have hy : y = fun _ => y 0 := funext fun a => by fin_cases a; rfl
      rw [hx, hy]
      rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0
      · simp [hx0, hy0, M]
      · simp only [hx0, hy0, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rw [ite_eq_right (fun h => zero_ne_one (congrFun h 0)), mul_zero]; exact h01
      · simp only [hx0, hy0, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rw [ite_eq_right (fun h => one_ne_zero (congrFun h 0)), mul_zero]; exact h10
      · simp only [hx0, hy0, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; exact h11
    | succ m' =>
      -- Step m + 1 = m' + 2 ≥ 2
      let n := m' + 1
      have hn : 1 ≤ n := Nat.succ_pos m'
      let Hfull := hamiltonian .openFree (canonical c d s t g) (n + 1)
      let Z0 : Op (Fin 2) (Fin (n + 1)) := kron0 Pauli.Z.matrix 1
      have hZ0 : Commute Z0 P := by dsimp only [Z0]; rw [← kron0_site0]; exact hZ
      have hZ0_sq : Z0 * Z0 = 1 := by
        rw [kron0_mul, show Pauli.Z.matrix * Pauli.Z.matrix = 1 by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two],
          mul_one, kron0_one]
      let Hodd : Op (Fin 2) (Fin (n + 1)) :=
        ((1 / 2 : ℂ)) • (Hfull - Z0 * Hfull * Z0)
      have hHodd_comm : Commute Hodd P := by
        have hconj : Commute (Z0 * Hfull * Z0) P := commute_mul_l (commute_mul_l hZ0 hH) hZ0
        exact (hH.sub_left hconj).smul_left _
      let Z1 : Op (Fin 2) (Fin n) := Op.site Pauli.Z.matrix ⟨0, hn⟩
      have hZ1_sq : Z1 * Z1 = 1 := by
        dsimp only [Z1]; change Op.site Pauli.Z.matrix (0 : Fin (m' + 1)) * Op.site Pauli.Z.matrix (0 : Fin (m' + 1)) = 1
        rw [kron0_site0 (m := m'), kron0_mul, show Pauli.Z.matrix * Pauli.Z.matrix = 1 by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two],
          mul_one, kron0_one]
      have hHodd_eq : Hodd =
          kron0 Pauli.X.matrix ((d : ℂ) • (Z1 + (s : ℂ) • 1)) +
          kron0 Pauli.Y.matrix (((-g : ℝ) : ℂ) • 1) := by
        have hde := hamiltonian_open_succ hn c d s t g
        have hZ_X : Pauli.Z.matrix * Pauli.X.matrix * Pauli.Z.matrix = -Pauli.X.matrix := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two]
        have hZ_Y : Pauli.Z.matrix * Pauli.Y.matrix * Pauli.Z.matrix = -Pauli.Y.matrix := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two]
        have hZ_Z : Pauli.Z.matrix * Pauli.Z.matrix * Pauli.Z.matrix = Pauli.Z.matrix := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two]
        have hZ_1 : Pauli.Z.matrix * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Pauli.Z.matrix = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two]
        have hconj_k (M : Matrix (Fin 2) (Fin 2) ℂ) (A : Op (Fin 2) (Fin n)) :
            Z0 * kron0 M A * Z0 = kron0 (Pauli.Z.matrix * M * Pauli.Z.matrix) A := by
          simp only [Z0, kron0_mul, one_mul, mul_one]
        dsimp only [Hodd, Hfull]
        rw [hde, mul_add, mul_add, add_mul, add_mul, hconj_k, hconj_k, hconj_k, hZ_1]
        simp only [LMat, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hZ_X, hZ_Y, hZ_Z,
          kron0_add_left, kron0_smul_left, kron0_add_right, kron0_smul_right, smul_neg,
          Complex.ofReal_mul, Complex.ofReal_neg, Z1]
        ext x y
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
          kron0, smul_eq_mul]
        ring
      -- Hodd^2 = (d^2 (s^2 + 1) + g^2) * 1 + (2 s d^2) * kron0 1 Z1
      have hHodd_sq : Hodd * Hodd =
          (((d ^ 2 * (s ^ 2 + 1) + g ^ 2 : ℝ) : ℂ)) • (1 : Op (Fin 2) (Fin (n + 1))) +
          ((2 * s * d ^ 2 : ℝ) : ℂ) • kron0 1 Z1 := by
        rw [hHodd_eq]
        have hXX : Pauli.X.matrix * Pauli.X.matrix = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two]
        have hYY : Pauli.Y.matrix * Pauli.Y.matrix = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two]
        have hXY : Pauli.X.matrix * Pauli.Y.matrix + Pauli.Y.matrix * Pauli.X.matrix = 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Pauli.matrix]
        rw [add_mul, mul_add, mul_add, kron0_mul, kron0_mul, kron0_mul, kron0_mul, hXX, hYY]
        have hcross : kron0 (Pauli.X.matrix * Pauli.Y.matrix)
            (((d : ℂ) • (Z1 + (s : ℂ) • 1)) * (((-g : ℝ) : ℂ) • 1)) +
            kron0 (Pauli.Y.matrix * Pauli.X.matrix)
            ((((-g : ℝ) : ℂ) • 1) * ((d : ℂ) • (Z1 + (s : ℂ) • 1))) = 0 := by
          have hm1 : (((d : ℂ) • (Z1 + (s : ℂ) • 1)) * (((-g : ℝ) : ℂ) • 1)) =
              (((-g : ℝ) : ℂ) • 1) * ((d : ℂ) • (Z1 + (s : ℂ) • 1)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, smul_comm]
          rw [hm1, ← kron0_add_left, hXY]
          ext x y; simp [kron0]
        have hsq1 : ((d : ℂ) • (Z1 + (s : ℂ) • 1)) * ((d : ℂ) • (Z1 + (s : ℂ) • 1)) =
            ((d ^ 2 * (s ^ 2 + 1) : ℝ) : ℂ) • 1 + ((2 * s * d ^ 2 : ℝ) : ℂ) • Z1 := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one, hZ1_sq, smul_smul]
          ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
        have hsq2 : (((-g : ℝ) : ℂ) • (1 : Op (Fin 2) (Fin n))) * (((-g : ℝ) : ℂ) • 1) =
            ((g ^ 2 : ℝ) : ℂ) • 1 := by
          simp only [Matrix.mul_smul, mul_one, smul_smul]
          congr 1; push_cast; ring
        calc _ = kron0 1 (((d : ℂ) • (Z1 + (s : ℂ) • 1)) * ((d : ℂ) • (Z1 + (s : ℂ) • 1))) +
              kron0 1 ((((-g : ℝ) : ℂ) • 1) * (((-g : ℝ) : ℂ) • 1)) +
              (kron0 (Pauli.X.matrix * Pauli.Y.matrix) (((d : ℂ) • (Z1 + (s : ℂ) • 1)) * (((-g : ℝ) : ℂ) • 1)) +
               kron0 (Pauli.Y.matrix * Pauli.X.matrix) ((((-g : ℝ) : ℂ) • 1) * ((d : ℂ) • (Z1 + (s : ℂ) • 1)))) := by abel
          _ = kron0 1 (((d ^ 2 * (s ^ 2 + 1) : ℝ) : ℂ) • 1 + ((2 * s * d ^ 2 : ℝ) : ℂ) • Z1) +
              kron0 1 (((g ^ 2 : ℝ) : ℂ) • 1) + 0 := by rw [hsq1, hsq2, hcross]
          _ = _ := by
            rw [add_zero, kron0_add_right, kron0_smul_right, kron0_smul_right, kron0_smul_right, kron0_one]
            ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      have hZ1_comm : Commute (kron0 1 Z1) P := by
        have hsq_comm : Commute (Hodd * Hodd) P := commute_mul_l hHodd_comm hHodd_comm
        rw [hHodd_sq] at hsq_comm
        have hsub := hsq_comm.sub_left ((Commute.one_left P).smul_left (((d ^ 2 * (s ^ 2 + 1) + g ^ 2 : ℝ) : ℂ)))
        rw [add_sub_cancel_left] at hsub
        have hnz : ((2 * s * d ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hs) (pow_ne_zero 2 hd))
        have := hsub.smul_left ((2 * s * d ^ 2 : ℝ) : ℂ)⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at this
      -- Now Heven = Hfull - Hodd = kron0 1 H_sub + (c) * kron0 Z Z1 + (s*c + t) * Z0 commutes with P!
      have hHsub_comm : Commute (kron0 1 (hamiltonian .openFree (canonical c d s t g) n)) P := by
        have heven : Hfull - Hodd =
            kron0 1 (hamiltonian .openFree (canonical c d s t g) n) +
            (c : ℂ) • (Z0 * kron0 1 Z1) + ((s * c + t : ℝ) : ℂ) • Z0 := by
          dsimp [Hfull]
          rw [hamiltonian_open_succ hn c d s t g, hHodd_eq]
          simp only [LMat, Z0, Z1, kron0_mul, mul_one, one_mul, kron0_add_left, kron0_add_right,
            kron0_smul_left, kron0_smul_right]
          ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, kron0, smul_eq_mul, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]; ring
        have hsub : Commute (Hfull - Hodd) P := hH.sub_left hHodd_comm
        rw [heven] at hsub
        have h1 := hsub.sub_left (hZ0.smul_left ((s * c + t : ℝ) : ℂ))
        rw [add_sub_cancel_right] at h1
        have hZ01 : Commute (Z0 * kron0 1 Z1) P := commute_mul_l hZ0 hZ1_comm
        have h2 := h1.sub_left (hZ01.smul_left (c : ℂ))
        rwa [add_sub_cancel_right] at h2
      -- Apply IH to slices of P!
      obtain ⟨h01, h10⟩ := (comm_kron0_Z_iff P).mp hZ0
      have hZ1_slices := (comm_kron0_one_iff Z1 P).mp hZ1_comm
      have hH_slices := (comm_kron0_one_iff _ P).mp hHsub_comm
      obtain ⟨α0, hα0⟩ := ih hn (slice0 P 0 0) (hH_slices 0 0) (hZ1_slices 0 0)
      obtain ⟨α1, hα1⟩ := ih hn (slice0 P 1 1) (hH_slices 1 1) (hZ1_slices 1 1)
      have hP_form : P = kron0 (Matrix.diagonal ![α0, α1]) 1 := by
        apply ext_slice0; intro i j
        rw [slice0_kron0]
        fin_cases i <;> fin_cases j <;> simp [h01, h10, hα0, hα1]
      -- Plug into [Hodd, P] = 0 at slice (0, 1) to force α0 = α1!
      have e01 := congrArg (fun M => slice0 M 0 1) hHodd_comm.eq
      rw [hP_form, hHodd_eq] at e01
      simp only [add_mul, mul_add, kron0_mul, mul_one, one_mul, slice0_add, slice0_kron0,
        Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, zero_ne_one, mul_zero, one_mul, mul_one,
        add_zero, zero_add] at e01
      -- Evaluate at x = y = (fun _ => 0) (where Z1 x x = 1) and x = y = (fun _ => 1) (where Z1 x x = -1)
      have hval (b : Fin 2) :
          (α1 - α0) * ((d : ℂ) * (if b = 0 then (1 : ℂ) else -1) + ((s * d : ℝ) : ℂ) + (g : ℂ) * Complex.I) = 0 := by
        have ev := congrFun (congrFun e01 (fun _ => b)) (fun _ => b)
        have hZ1_val : Z1 (fun _ => b) (fun _ => b) = if b = 0 then 1 else -1 := by
          simp only [Z1, Op.site, Op.tensor_apply]
          rw [Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
          · rw [Function.update_self]; rcases fin2_cases b with rfl | rfl <;> simp [Pauli.matrix]
          · intro j _ hj; rw [Function.update_of_ne hj, Matrix.one_apply_eq]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, hZ1_val,
          Complex.ofReal_neg] at ev
        push_cast; linear_combination ev
      have hsum := congrArg₂ (· + ·) (hval 0) (hval 1)
      simp only [↓reduceIte, one_ne_zero, add_zero] at hsum
      have hfactor : (α1 - α0) * (2 * (((s * d : ℝ) : ℂ) + (g : ℂ) * Complex.I)) = 0 := by
        linear_combination hsum
      have hnz : 2 * (((s * d : ℝ) : ℂ) + (g : ℂ) * Complex.I) ≠ 0 := by
        intro hz
        have hre := congrArg Complex.re hz
        simp at hre
        exact hre.elim hs hd
      have hαeq : α1 = α0 := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hnz)
      refine ⟨α0, ?_⟩
      rw [hP_form, hαeq]
      have hd_eq : Matrix.diagonal ![α0, α0] = α0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hd_eq, kron0_smul_left, kron0_one]

/-- Helper diagonal 2-site unitary conjugation for **Case 2 (`s = 0, t ≠ 0, g ≠ 0`)**. -/
private noncomputable def phaseEp (d g : ℝ) : ℂ :=
  ((d : ℂ) + (g : ℂ) * Complex.I) / ((Real.sqrt (d ^ 2 + g ^ 2) : ℝ) : ℂ)

private lemma phaseEp_mul_conj {d g : ℝ} (hd : d ≠ 0) :
    phaseEp d g * starRingEnd ℂ (phaseEp d g) = 1 := by
  have hpos : 0 < d ^ 2 + g ^ 2 := by positivity
  have hr : Real.sqrt (d ^ 2 + g ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hrC : ((Real.sqrt (d ^ 2 + g ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hsq : ((Real.sqrt (d ^ 2 + g ^ 2) : ℝ) : ℂ) * ((Real.sqrt (d ^ 2 + g ^ 2) : ℝ) : ℂ) =
      ((d ^ 2 + g ^ 2 : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt hpos.le
  unfold phaseEp
  simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [div_mul_div_comm, hsq]
  have hnum : ((d : ℂ) + (g : ℂ) * Complex.I) * ((d : ℂ) + (g : ℂ) * -Complex.I) = ((d ^ 2 + g ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination -((g : ℂ) ^ 2) * Complex.I_sq
  rw [hnum, div_self (Complex.ofReal_ne_zero.mpr hpos.ne')]

private lemma phaseEp_sq_mul_conj {d g : ℝ} (hd : d ≠ 0) :
    phaseEp d g * phaseEp d g * starRingEnd ℂ (phaseEp d g * phaseEp d g) = 1 := by
  rw [map_mul]
  calc phaseEp d g * phaseEp d g * (starRingEnd ℂ (phaseEp d g) * starRingEnd ℂ (phaseEp d g))
      = (phaseEp d g * starRingEnd ℂ (phaseEp d g)) * (phaseEp d g * starRingEnd ℂ (phaseEp d g)) := by ring
    _ = 1 * 1 := by rw [phaseEp_mul_conj hd]
    _ = 1 := one_mul 1

private lemma phaseEp_sq_eq {d g : ℝ} (hd : d ≠ 0) :
    phaseEp d g * phaseEp d g = (((d ^ 2 - g ^ 2 : ℝ) : ℂ) + ((2 * d * g : ℝ) : ℂ) * Complex.I) /
      ((d ^ 2 + g ^ 2 : ℝ) : ℂ) := by
  have hpos : 0 < d ^ 2 + g ^ 2 := by positivity
  have hsq : ((Real.sqrt (d ^ 2 + g ^ 2) : ℝ) : ℂ) * ((Real.sqrt (d ^ 2 + g ^ 2) : ℝ) : ℂ) =
      ((d ^ 2 + g ^ 2 : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt hpos.le
  unfold phaseEp
  rw [div_mul_div_comm, hsq]
  congr 1; push_cast; linear_combination ((g : ℂ) ^ 2) * Complex.I_sq

/-- Site-0 diagonal reflection `W_0 = diag(e^{2 i φ}, -1)` acting on site 0 of `m` sites. -/
private noncomputable def W0Op {m : ℕ} (hm : 1 ≤ m) (d g : ℝ) : Op (Fin 2) (Fin m) :=
  Matrix.diagonal fun x => if x ⟨0, hm⟩ = 0 then phaseEp d g * phaseEp d g else -1

private noncomputable def W0InvOp {m : ℕ} (hm : 1 ≤ m) (d g : ℝ) : Op (Fin 2) (Fin m) :=
  Matrix.diagonal fun x => if x ⟨0, hm⟩ = 0 then starRingEnd ℂ (phaseEp d g * phaseEp d g) else -1

private noncomputable def D_op {m : ℕ} (hm : 1 ≤ m) (c d t g : ℝ) : Op (Fin 2) (Fin m) :=
  let H := hamiltonian .openFree (canonical c d 0 t g) m
  (c : ℂ) • Op.site Pauli.Z.matrix ⟨0, hm⟩ + ((1 / 2 : ℂ)) • (H - W0Op hm d g * H * W0InvOp hm d g)

private noncomputable def S_op {m : ℕ} (hm : 1 ≤ m) (c d t g : ℝ) : Op (Fin 2) (Fin m) :=
  let H := hamiltonian .openFree (canonical c d 0 t g) m
  ((1 / 2 : ℂ)) • (H + W0Op hm d g * H * W0InvOp hm d g)

/-- Two-site diagonal unitary `V(e^{2 i φ}) = diag(1, 1, e^{2 i φ}, -1)` on sites `(0, 1)`. -/
private noncomputable def V2Op {m : ℕ} (hm : 2 ≤ m) (d g : ℝ) : Op (Fin 2) (Fin m) :=
  Matrix.diagonal fun x =>
    if x ⟨0, by omega⟩ = 0 then 1
    else if x ⟨1, hm⟩ = 0 then phaseEp d g * phaseEp d g else -1

private noncomputable def V2InvOp {m : ℕ} (hm : 2 ≤ m) (d g : ℝ) : Op (Fin 2) (Fin m) :=
  Matrix.diagonal fun x =>
    if x ⟨0, by omega⟩ = 0 then 1
    else if x ⟨1, hm⟩ = 0 then starRingEnd ℂ (phaseEp d g * phaseEp d g) else -1

private lemma V2_mul_inv {m : ℕ} (hm : 2 ≤ m) {d g : ℝ} (hd : d ≠ 0) :
    V2Op hm d g * V2InvOp hm d g = 1 := by
  have he : phaseEp d g * (phaseEp d g * (starRingEnd ℂ (phaseEp d g) * starRingEnd ℂ (phaseEp d g))) = 1 := by
    have := phaseEp_sq_mul_conj (g := g) hd
    rw [map_mul] at this; linear_combination this
  rw [V2Op, V2InvOp, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1; funext x
  split_ifs <;> simp [he, mul_assoc]

private lemma V2_inv_mul {m : ℕ} (hm : 2 ≤ m) {d g : ℝ} (hd : d ≠ 0) :
    V2InvOp hm d g * V2Op hm d g = 1 :=
  mul_eq_one_comm.mp (V2_mul_inv hm hd)

private lemma ep_algebra_identities {d g : ℝ} (hd : d ≠ 0) :
    let ep2 := phaseEp d g * phaseEp d g
    let cep2 := starRingEnd ℂ ep2
    (1 / 2 : ℂ) * ((d : ℂ) + (g : ℂ) * Complex.I) * (1 + ep2) = (d : ℂ) * ep2 ∧
    (1 / 2 : ℂ) * (-(d : ℂ) + (g : ℂ) * Complex.I) * (1 + ep2) = -(d : ℂ) ∧
    (1 / 2 : ℂ) * ((d : ℂ) + (g : ℂ) * Complex.I) * (1 - ep2) = -(g : ℂ) * Complex.I * ep2 ∧
    (1 / 2 : ℂ) * (-(d : ℂ) + (g : ℂ) * Complex.I) * (1 - ep2) = (g : ℂ) * Complex.I ∧
    (1 / 2 : ℂ) * ((d : ℂ) - (g : ℂ) * Complex.I) * (1 + cep2) = (d : ℂ) * cep2 ∧
    (1 / 2 : ℂ) * (-(d : ℂ) - (g : ℂ) * Complex.I) * (1 + cep2) = -(d : ℂ) ∧
    (1 / 2 : ℂ) * ((d : ℂ) - (g : ℂ) * Complex.I) * (1 - cep2) = (g : ℂ) * Complex.I * cep2 ∧
    (1 / 2 : ℂ) * (-(d : ℂ) - (g : ℂ) * Complex.I) * (1 - cep2) = -(g : ℂ) * Complex.I := by
  have hpos : 0 < d ^ 2 + g ^ 2 := by positivity
  have hposC : ((d ^ 2 + g ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hep2 : phaseEp d g * phaseEp d g =
      (((d ^ 2 - g ^ 2 : ℝ) : ℂ) + ((2 * d * g : ℝ) : ℂ) * Complex.I) / ((d ^ 2 + g ^ 2 : ℝ) : ℂ) :=
    phaseEp_sq_eq hd
  have hcep2 : starRingEnd ℂ (phaseEp d g * phaseEp d g) =
      (((d ^ 2 - g ^ 2 : ℝ) : ℂ) - ((2 * d * g : ℝ) : ℂ) * Complex.I) / ((d ^ 2 + g ^ 2 : ℝ) : ℂ) := by
    rw [hep2, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  dsimp only
  rw [hcep2, hep2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · field_simp [hposC]; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma W0_conj_kron0 {n : ℕ} (d g : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) (A : Op (Fin 2) (Fin n)) :
    W0Op (Nat.succ_pos n) d g * kron0 M A * W0InvOp (Nat.succ_pos n) d g =
      kron0 (Matrix.diagonal ![phaseEp d g * phaseEp d g, -1] * M *
        Matrix.diagonal ![starRingEnd ℂ (phaseEp d g * phaseEp d g), -1]) A := by
  ext x y
  simp only [W0Op, W0InvOp, Matrix.diagonal_mul, Matrix.mul_diagonal, kron0]
  rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;> simp [hx0, hy0] <;> ring

private lemma site_Z_apply {m : ℕ} (i : Fin m) (x y : Fin m → Fin 2) :
    Op.site Pauli.Z.matrix i x y = if x = y then (if x i = 0 then (1 : ℂ) else -1) else 0 := by
  simp only [Op.site, Op.tensor_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, Finset.prod_eq_single i]
    · simp only [Function.update_self]; rcases fin2_cases (x i) with hxi | hxi <;> simp [hxi, Pauli.matrix]
    · intro j _ hne; rw [Function.update_of_ne hne, Matrix.one_apply_eq]
    · simp
  · rw [ite_eq_right hxy]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxy
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    by_cases hji : j = i
    · subst hji; rw [Function.update_self]
      rcases fin2_cases (x j) with hx | hx <;> rcases fin2_cases (y j) with hy | hy <;> simp_all [Pauli.matrix]
    · rw [Function.update_of_ne hji, Matrix.one_apply_ne hj]

private lemma trace_site_Z {m : ℕ} (i : Fin m) : (Op.site Pauli.Z.matrix i).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, site_Z_apply]
  let flipI : (Fin m → Fin 2) ≃ (Fin m → Fin 2) :=
    { toFun := fun x => Function.update x i (if x i = 0 then 1 else 0)
      invFun := fun x => Function.update x i (if x i = 0 then 1 else 0)
      left_inv := fun x => by
        funext j; by_cases hij : j = i
        · subst hij; simp only [Function.update_self]; rcases fin2_cases (x j) with hxj | hxj <;> simp [hxj]
        · simp [Function.update_of_ne hij]
      right_inv := fun x => by
        funext j; by_cases hij : j = i
        · subst hij; simp only [Function.update_self]; rcases fin2_cases (x j) with hxj | hxj <;> simp [hxj]
        · simp [Function.update_of_ne hij] }
  have hneg : (∑ x : Fin m → Fin 2, if x i = 0 then (1 : ℂ) else -1) =
      -(∑ x : Fin m → Fin 2, if x i = 0 then (1 : ℂ) else -1) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv flipI _ _ (fun x => ?_)
    dsimp [flipI]; simp only [Function.update_self]
    rcases fin2_cases (x i) with hxi | hxi <;> simp [hxi]
  have : (2 : ℂ) * (∑ x : Fin m → Fin 2, if x i = 0 then (1 : ℂ) else -1) = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp this).resolve_left (by norm_num)

private lemma V2_conj_D_S {n : ℕ} (hn : 1 ≤ n) {c d t g : ℝ} (hd : d ≠ 0) :
    V2Op (show 2 ≤ n + 1 by omega) d g * D_op (Nat.succ_pos n) c d t g * V2InvOp (show 2 ≤ n + 1 by omega) d g =
      kron0 (LMat c d) 1 ∧
    V2Op (show 2 ≤ n + 1 by omega) d g * S_op (Nat.succ_pos n) c d t g * V2InvOp (show 2 ≤ n + 1 by omega) d g =
      kron0 1 (S_op hn c d t g) + kron0 Pauli.Z.matrix ((t : ℂ) • 1 + D_op hn c d t g) +
      kron0 ((g : ℂ) • Pauli.Y.matrix) 1 := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ep_algebra_identities (d := d) (g := g) hd
  have hmc := phaseEp_sq_mul_conj (g := g) hd
  have hcm : starRingEnd ℂ (phaseEp d g * phaseEp d g) * (phaseEp d g * phaseEp d g) = 1 := by
    rw [mul_comm]; exact hmc
  have hep_ne : phaseEp d g ≠ 0 := left_ne_zero_of_mul_eq_one (phaseEp_mul_conj hd)
  have hcep_eq : starRingEnd ℂ (phaseEp d g) = (phaseEp d g)⁻¹ :=
    eq_inv_of_mul_eq_one_right (phaseEp_mul_conj hd)
  have hsite0_eq : ∀ z : Fin (n + 1) → Fin 2, z ⟨0, Nat.succ_pos n⟩ = z 0 := fun _ => rfl
  have hsite0_2 : ∀ z : Fin (n + 1) → Fin 2, z ⟨0, by omega⟩ = z 0 := fun _ => rfl
  have hsite1_eq : ∀ x : Fin (n + 1) → Fin 2, Fin.tail x ⟨0, hn⟩ = x ⟨1, by omega⟩ := fun _ => rfl
  constructor
  · ext x y
    simp only [D_op, V2Op, V2InvOp, W0Op, W0InvOp, hamiltonian_open_succ hn c d 0 t g,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      kron0, LMat, site_Z_apply, smul_eq_mul, Matrix.one_apply, Complex.ofReal_zero, zero_mul, zero_add,
      Complex.ofReal_neg, hsite0_eq, hsite1_eq]
    by_cases htail : Fin.tail x = Fin.tail y
    · have h1y : y ⟨1, by omega⟩ = x ⟨1, by omega⟩ := by
        have := congrFun htail ⟨0, hn⟩; exact this.symm
      have hxy_iff : x = y ↔ x 0 = y 0 :=
        ⟨fun h => congrFun h 0, fun h => by rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h, htail]⟩
      rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;> rcases fin2_cases (x ⟨1, by omega⟩) with hx1 | hx1
      all_goals
        simp only [htail, h1y, hx0, hy0, hx1, hxy_iff, Pauli.matrix, Matrix.of_apply, Matrix.cons_val',
          Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          ite_true, ite_eq_right zero_ne_one, ite_eq_right one_ne_zero,
          zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_self, neg_mul, mul_neg, neg_neg]
      all_goals
        first
        | ((try simp only [map_mul, hcep_eq]); field_simp [hep_ne]; ring1)
        | (linear_combination -(c : ℂ) * hmc)
        | (linear_combination (starRingEnd ℂ (phaseEp d g * phaseEp d g)) * h1 + (d : ℂ) * hmc)
        | (linear_combination -h2)
        | (linear_combination h2)
        | (linear_combination (phaseEp d g * phaseEp d g) * h5 + (d : ℂ) * hmc)
        | (linear_combination -h6)
    · have hne : x ≠ y := fun h => htail (congrArg Fin.tail h)
      rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;> rcases fin2_cases (x ⟨1, by omega⟩) with hx1 | hx1 <;>
        rcases fin2_cases (y ⟨1, by omega⟩) with hy1 | hy1
      all_goals
        simp only [htail, hne, hx0, hy0, hx1, hy1, Pauli.matrix, Matrix.of_apply, Matrix.cons_val',
          Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          ite_true, ite_false, ite_eq_right zero_ne_one, ite_eq_right one_ne_zero,
          zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_self, neg_mul, mul_neg, neg_neg, neg_zero]
      all_goals (simp only [map_mul, hcep_eq]; field_simp [hep_ne]; ring1)
  · ext x y
    simp only [S_op, D_op, V2Op, V2InvOp, W0Op, W0InvOp, hamiltonian_open_succ hn c d 0 t g,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      kron0, LMat, site_Z_apply, smul_eq_mul, Matrix.one_apply, Complex.ofReal_zero, zero_mul, zero_add,
      Complex.ofReal_neg, hsite0_eq, hsite1_eq]
    by_cases htail : Fin.tail x = Fin.tail y
    · have h1y : y ⟨1, by omega⟩ = x ⟨1, by omega⟩ := by
        have := congrFun htail ⟨0, hn⟩; exact this.symm
      rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;> rcases fin2_cases (x ⟨1, by omega⟩) with hx1 | hx1
      all_goals
        simp only [htail, h1y, hx0, hy0, hx1, Pauli.matrix, Matrix.of_apply, Matrix.cons_val',
          Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          ite_true, ite_eq_right zero_ne_one, ite_eq_right one_ne_zero,
          zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_self, neg_mul, mul_neg, neg_neg]
      all_goals
        first
        | ((try simp only [map_mul, hcep_eq]); field_simp [hep_ne]; ring1)
        | (linear_combination starRingEnd ℂ (phaseEp d g * phaseEp d g) * h3 + ((g : ℂ) * Complex.I) * hmc)
        | (linear_combination starRingEnd ℂ (phaseEp d g * phaseEp d g) * h3 - ((g : ℂ) * Complex.I) * hmc)
        | (linear_combination -h4)
        | (linear_combination h4)
        | (linear_combination (phaseEp d g * phaseEp d g) * h7 + ((g : ℂ) * Complex.I) * hmc)
        | (linear_combination (phaseEp d g * phaseEp d g) * h7 - ((g : ℂ) * Complex.I) * hmc)
        | (linear_combination -h8)
    · rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;> rcases fin2_cases (x ⟨1, by omega⟩) with hx1 | hx1 <;>
        rcases fin2_cases (y ⟨1, by omega⟩) with hy1 | hy1
      all_goals
        simp only [htail, hx0, hy0, hx1, hy1, Pauli.matrix, Matrix.of_apply, Matrix.cons_val',
          Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          ite_true, ite_false, ite_eq_right zero_ne_one, ite_eq_right one_ne_zero,
          zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_self, neg_mul, mul_neg, neg_neg, neg_zero]
      all_goals ((try simp only [map_mul, hcep_eq]); field_simp [hep_ne])
      all_goals ring1

private lemma D_op_sq {m : ℕ} (hm : 1 ≤ m) {c d t g : ℝ} (unit : c ^ 2 + d ^ 2 = 1) (hd : d ≠ 0) :
    ∃ ρ : ℂ, D_op hm c d t g * D_op hm c d t g = ρ • 1 := by
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      -- Base m = 1: D_1 is traceless 2x2 so D_1^2 is scalar!
      have hpos : 0 < d ^ 2 + g ^ 2 := by positivity
      have hposC : ((d ^ 2 + g ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have hmc := phaseEp_sq_mul_conj (g := g) hd
      refine ⟨(c : ℂ) ^ 2 + ((1 / 2 : ℂ) * (g : ℂ) * Complex.I * (1 + phaseEp d g * phaseEp d g)) *
        (-(1 / 2 : ℂ) * (g : ℂ) * Complex.I * (1 + starRingEnd ℂ (phaseEp d g * phaseEp d g))), ?_⟩
      ext x y
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hsum (f : (Fin 1 → Fin 2) → ℂ) : (∑ z : Fin 1 → Fin 2, f z) = ∑ k : Fin 2, f (fun _ => k) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ (fun z => by
          congr 1; funext a; fin_cases a; rfl)
      rw [hsum, Fin.sum_univ_two]
      have hx : x = fun _ => x 0 := funext fun a => by fin_cases a; rfl
      have hy : y = fun _ => y 0 := funext fun a => by fin_cases a; rfl
      rw [hx, hy]
      have hH1 : hamiltonian .openFree (canonical c d 0 t g) 1 =
          Op.site (((-g : ℝ) : ℂ) • Pauli.Y.matrix + (t : ℂ) • Pauli.Z.matrix) (0 : Fin 1) := by
        rw [hamiltonian_open_one]; simp
      have hep_ne : phaseEp d g ≠ 0 := left_ne_zero_of_mul_eq_one (phaseEp_mul_conj hd)
      have hcep_eq : starRingEnd ℂ (phaseEp d g) = (phaseEp d g)⁻¹ :=
        eq_inv_of_mul_eq_one_right (phaseEp_mul_conj hd)
      have hD_ent (i j : Fin 2) : D_op hm c d t g (fun _ => i) (fun _ => j) =
          if i = 0 then (if j = 0 then (c : ℂ) else (1 / 2 : ℂ) * ((g : ℂ) * Complex.I) * (1 + phaseEp d g * phaseEp d g))
          else (if j = 0 then -((1 / 2 : ℂ) * ((g : ℂ) * Complex.I) * (1 + starRingEnd ℂ (phaseEp d g * phaseEp d g))) else -(c : ℂ)) := by
        change D_op (le_refl 1) c d t g (fun _ => i) (fun _ => j) = _
        simp only [D_op, hH1, W0Op, W0InvOp, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.mul_diagonal, Matrix.diagonal_mul, Op.site, Op.tensor_apply, Fin.prod_univ_one,
          show (⟨0, le_refl 1⟩ : Fin 1) = 0 from rfl, Function.update_self, smul_eq_mul]
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          (simp only [Pauli.matrix, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg, map_mul, hcep_eq, ite_true, ite_false, one_ne_zero]; field_simp [hep_ne]; ring1)
      simp only [hD_ent]
      rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;>
        (simp [hx0, hy0,
          ite_eq_right (fun h : (fun _ : Fin 1 => (0 : Fin 2)) = (fun _ => 1) => zero_ne_one (congrFun h 0)),
          ite_eq_right (fun h : (fun _ : Fin 1 => (1 : Fin 2)) = (fun _ => 0) => one_ne_zero (congrFun h 0))];
         ring1)
    | succ m' =>
      let n := m' + 1
      have hn : 1 ≤ n := Nat.succ_pos m'
      have h2 : 2 ≤ n + 1 := by omega
      have hV := (V2_conj_D_S hn (c := c) (t := t) (g := g) hd).1
      have hVV := V2_mul_inv h2 (g := g) hd
      have hViV := V2_inv_mul h2 (g := g) hd
      have hD_eq : D_op (Nat.succ_pos n) c d t g = V2InvOp h2 d g * kron0 (LMat c d) 1 * V2Op h2 d g := by
        calc D_op (Nat.succ_pos n) c d t g =
              (V2InvOp h2 d g * V2Op h2 d g) * D_op (Nat.succ_pos n) c d t g * (V2InvOp h2 d g * V2Op h2 d g) := by
              rw [hViV, one_mul, mul_one]
          _ = V2InvOp h2 d g * (V2Op h2 d g * D_op (Nat.succ_pos n) c d t g * V2InvOp h2 d g) * V2Op h2 d g := by
              simp only [mul_assoc]
          _ = _ := by rw [hV]
      refine ⟨1, ?_⟩
      rw [one_smul, hD_eq]
      calc (V2InvOp h2 d g * kron0 (LMat c d) 1 * V2Op h2 d g) *
            (V2InvOp h2 d g * kron0 (LMat c d) 1 * V2Op h2 d g)
          = V2InvOp h2 d g * kron0 (LMat c d) 1 * (V2Op h2 d g * V2InvOp h2 d g) *
            kron0 (LMat c d) 1 * V2Op h2 d g := by simp only [mul_assoc]
        _ = V2InvOp h2 d g * (kron0 (LMat c d) 1 * kron0 (LMat c d) 1) * V2Op h2 d g := by
            rw [hVV, mul_one]; simp only [mul_assoc]
        _ = V2InvOp h2 d g * 1 * V2Op h2 d g := by rw [kron0_mul, LMat_sq unit, mul_one, kron0_one]
        _ = 1 := by rw [mul_one, hViV]


private lemma scalar_of_comm_L_and_lin {c d t g : ℝ} (unit : c ^ 2 + d ^ 2 = 1)
    (hd : d ≠ 0) (ht : t ≠ 0) (M0 : Matrix (Fin 2) (Fin 2) ℂ)
    (hM0_L : Commute (LMat c d) M0)
    (hlin : ((d * t : ℝ) : ℂ) • (LpMat c d * M0 - M0 * LpMat c d) +
      (g : ℂ) • (Pauli.Y.matrix * M0 - M0 * Pauli.Y.matrix) = 0) :
    ∃ α : ℂ, M0 = α • 1 := by
  have hu : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by exact_mod_cast unit
  have e00 := congrFun (congrFun hM0_L.eq 0) 0
  have e01 := congrFun (congrFun hM0_L.eq 0) 1
  simp only [LMat, Pauli.matrix, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at e00 e01
  have h10_eq : M0 1 0 = M0 0 1 := by
    have : (d : ℂ) * (M0 1 0 - M0 0 1) = 0 := by linear_combination e00
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (Complex.ofReal_ne_zero.mpr hd))
  have hdiff : (d : ℂ) * (M0 0 0 - M0 1 1) = 2 * (c : ℂ) * M0 0 1 := by linear_combination -e01
  let α : ℂ := ((1 / 2 : ℂ)) * (M0 0 0 + M0 1 1)
  let β : ℂ := ((1 / 2 : ℂ)) * ((c : ℂ) * (M0 0 0 - M0 1 1) + 2 * (d : ℂ) * M0 0 1)
  have hdecomp : M0 = α • 1 + β • LMat c d := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [α, β, LMat, Pauli.matrix, h10_eq]
    · linear_combination (1 / 2 : ℂ) * (M0 0 0 - M0 1 1) * (-hu) + (1 / 2 : ℂ) * (d : ℂ) * hdiff
    · linear_combination M0 0 1 * (-hu) - (1 / 2 : ℂ) * (c : ℂ) * hdiff
    · linear_combination M0 0 1 * (-hu) - (1 / 2 : ℂ) * (c : ℂ) * hdiff
    · linear_combination (1 / 2 : ℂ) * (M0 1 1 - M0 0 0) * (-hu) - (1 / 2 : ℂ) * (d : ℂ) * hdiff
  rw [hdecomp] at hlin
  have hcomm_LpL : LpMat c d * LMat c d - LMat c d * LpMat c d = (2 * Complex.I) • Pauli.Y.matrix := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [LMat, LpMat, Pauli.matrix, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one];
       first | ring1 | linear_combination 2 * hu + 2 * Complex.I_sq | linear_combination -2 * hu - 2 * Complex.I_sq)
  have hcomm_YL : Pauli.Y.matrix * LMat c d - LMat c d * Pauli.Y.matrix = (-2 * Complex.I) • LpMat c d := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [LMat, LpMat, Pauli.matrix, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        Fin.zero_eta, Fin.mk_one]; ring1)
  have hsimp : β • ((((d * t : ℝ) : ℂ) * (2 * Complex.I)) • Pauli.Y.matrix +
      ((g : ℂ) * (-2 * Complex.I)) • LpMat c d) = 0 := by
    calc _ = ((d * t : ℝ) : ℂ) • (LpMat c d * (α • 1 + β • LMat c d) - (α • 1 + β • LMat c d) * LpMat c d) +
          (g : ℂ) • (Pauli.Y.matrix * (α • 1 + β • LMat c d) - (α • 1 + β • LMat c d) * Pauli.Y.matrix) := by
          simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
            add_sub_add_comm, sub_self, zero_add, ← smul_sub, hcomm_LpL, hcomm_YL, smul_add, smul_smul]
          congr 1 <;> congr 1 <;> ring
      _ = 0 := hlin
  have htrY := congrArg (fun X => (Pauli.Y.matrix * X).trace) hsimp
  have htr_Y2 : (Pauli.Y.matrix * Pauli.Y.matrix).trace = 2 := by
    simp [Pauli.matrix, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have htr_YLp : (Pauli.Y.matrix * LpMat c d).trace = 0 := by
    simp [LpMat, Pauli.matrix, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_zero, htr_Y2, htr_YLp, smul_eq_mul, mul_zero, add_zero] at htrY
  have hnz : ((d * t : ℝ) : ℂ) * (2 * Complex.I) * 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hd ht)) (by norm_num)) (by norm_num)
  have hβ : β = 0 := (mul_eq_zero.mp (by linear_combination htrY)).resolve_right hnz
  exact ⟨α, by rw [hdecomp, hβ, zero_smul, add_zero]⟩

/-- Helper for `commutant_DS_scalar`: `(D_op, S_op)` has only scalar commutants for `m ≥ 1`. -/
private lemma commutant_DS_scalar {m : ℕ} (hm : 1 ≤ m) {c d t g : ℝ}
    (unit : c ^ 2 + d ^ 2 = 1) (hd : d ≠ 0) (ht : t ≠ 0) (hg : g ≠ 0)
    (Q : Op (Fin 2) (Fin m))
    (hD : Commute (D_op hm c d t g) Q) (hS : Commute (S_op hm c d t g) Q) :
    ∃ α : ℂ, Q = α • 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      -- Base m = 1: D_1 and S_1 have nonzero commutator, forcing Q = α • 1
      have hpos : 0 < d ^ 2 + g ^ 2 := by positivity
      have hposC : ((d ^ 2 + g ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have hep2 := phaseEp_sq_eq (d := d) (g := g) hd
      have hcep2 : starRingEnd ℂ (phaseEp d g * phaseEp d g) =
          (((d ^ 2 - g ^ 2 : ℝ) : ℂ) - ((2 * d * g : ℝ) : ℂ) * Complex.I) / ((d ^ 2 + g ^ 2 : ℝ) : ℂ) := by
        rw [hep2, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
          Complex.conj_I]; ring
      have hmc := phaseEp_sq_mul_conj (g := g) hd
      let M : Matrix (Fin 2) (Fin 2) ℂ := fun i j => Q (fun _ => i) (fun _ => j)
      have hsum (f : (Fin 1 → Fin 2) → ℂ) : (∑ z : Fin 1 → Fin 2, f z) = ∑ k : Fin 2, f (fun _ => k) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ (fun z => by
          congr 1; funext a; fin_cases a; rfl)
      have hH1 : hamiltonian .openFree (canonical c d 0 t g) 1 =
          Op.site (((-g : ℝ) : ℂ) • Pauli.Y.matrix + (t : ℂ) • Pauli.Z.matrix) (0 : Fin 1) := by
        rw [hamiltonian_open_one]; simp
      have hD_ent (i j : Fin 2) : D_op (le_refl 1) c d t g (fun _ => i) (fun _ => j) =
          if i = 0 then (if j = 0 then (c : ℂ) else (1 / 2 : ℂ) * ((g : ℂ) * Complex.I) * (1 + phaseEp d g * phaseEp d g))
          else (if j = 0 then -((1 / 2 : ℂ) * ((g : ℂ) * Complex.I) * (1 + starRingEnd ℂ (phaseEp d g * phaseEp d g))) else -(c : ℂ)) := by
        simp only [D_op, hH1, W0Op, W0InvOp, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.mul_diagonal, Matrix.diagonal_mul, Op.site, Op.tensor_apply, Fin.prod_univ_one,
          show (⟨0, le_refl 1⟩ : Fin 1) = 0 from rfl, Function.update_self, smul_eq_mul]
        have hep_ne : phaseEp d g ≠ 0 := left_ne_zero_of_mul_eq_one (phaseEp_mul_conj hd)
        have hcep_eq : starRingEnd ℂ (phaseEp d g) = (phaseEp d g)⁻¹ :=
          eq_inv_of_mul_eq_one_right (phaseEp_mul_conj hd)
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          (simp only [Pauli.matrix, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg, map_mul, hcep_eq, ite_true, ite_false, one_ne_zero]; field_simp [hep_ne]; ring1)
      have hS_ent (i j : Fin 2) : S_op (le_refl 1) c d t g (fun _ => i) (fun _ => j) =
          if i = 0 then (if j = 0 then (t : ℂ) else (1 / 2 : ℂ) * ((g : ℂ) * Complex.I) * (1 - phaseEp d g * phaseEp d g))
          else (if j = 0 then -((1 / 2 : ℂ) * ((g : ℂ) * Complex.I) * (1 - starRingEnd ℂ (phaseEp d g * phaseEp d g))) else -(t : ℂ)) := by
        have hep_ne : phaseEp d g ≠ 0 := left_ne_zero_of_mul_eq_one (phaseEp_mul_conj hd)
        have hcep_eq : starRingEnd ℂ (phaseEp d g) = (phaseEp d g)⁻¹ :=
          eq_inv_of_mul_eq_one_right (phaseEp_mul_conj hd)
        simp only [S_op, hH1, W0Op, W0InvOp, Matrix.add_apply, Matrix.smul_apply,
          Matrix.mul_diagonal, Matrix.diagonal_mul, Op.site, Op.tensor_apply, Fin.prod_univ_one,
          Function.update_self, smul_eq_mul]
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          (simp only [Pauli.matrix, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg, map_mul, hcep_eq, ite_true, ite_false, one_ne_zero]; field_simp [hep_ne]; ring1)
      have eD00 := congrFun (congrFun hD.eq (fun _ => 0)) (fun _ => 0)
      have eS00 := congrFun (congrFun hS.eq (fun _ => 0)) (fun _ => 0)
      have eS01 := congrFun (congrFun hS.eq (fun _ => 0)) (fun _ => 1)
      simp only [Matrix.mul_apply, hsum, Fin.sum_univ_two, hD_ent, hS_ent, ite_true, ite_false,
        one_ne_zero] at eD00 eS00 eS01
      let a1 := (1 / 2 : ℂ) * ((g : ℂ) * Complex.I) * (1 + phaseEp d g * phaseEp d g)
      let b1 := -((1 / 2 : ℂ) * ((g : ℂ) * Complex.I) * (1 + starRingEnd ℂ (phaseEp d g * phaseEp d g)))
      let a2 := (1 / 2 : ℂ) * ((g : ℂ) * Complex.I) * (1 - phaseEp d g * phaseEp d g)
      let b2 := -((1 / 2 : ℂ) * ((g : ℂ) * Complex.I) * (1 - starRingEnd ℂ (phaseEp d g * phaseEp d g)))
      have h1 : a1 * M 1 0 - b1 * M 0 1 = 0 := by dsimp [a1, b1, M]; linear_combination eD00
      have h2 : a2 * M 1 0 - b2 * M 0 1 = 0 := by dsimp [a2, b2, M]; linear_combination eS00
      have hdet : a1 * b2 - a2 * b1 = ((2 * d * g ^ 3 : ℝ) : ℂ) * Complex.I / ((d ^ 2 + g ^ 2 : ℝ) : ℂ) := by
        dsimp [a1, b1, a2, b2]; rw [hcep2, hep2]
        field_simp [hposC]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      have hdet_ne : a1 * b2 - a2 * b1 ≠ 0 := by
        rw [hdet]
        refine div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) Complex.I_ne_zero) hposC
        exact mul_ne_zero (mul_ne_zero two_ne_zero hd) (pow_ne_zero 3 hg)
      have hM10 : M 1 0 = 0 := by
        have : (a1 * b2 - a2 * b1) * M 1 0 = 0 := by linear_combination b2 * h1 - b1 * h2
        exact (mul_eq_zero.mp this).resolve_left hdet_ne
      have hM01 : M 0 1 = 0 := by
        have : (a1 * b2 - a2 * b1) * M 0 1 = 0 := by linear_combination a2 * h1 - a1 * h2
        exact (mul_eq_zero.mp this).resolve_left hdet_ne
      have ha2_eq : a2 = (((d * g ^ 2 : ℝ) : ℂ) + ((g ^ 3 : ℝ) : ℂ) * Complex.I) / ((d ^ 2 + g ^ 2 : ℝ) : ℂ) := by
        dsimp [a2]; rw [hep2]; field_simp [hposC]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      have ha2_ne : a2 ≠ 0 := by
        rw [ha2_eq]
        refine div_ne_zero ?_ hposC
        intro hz
        have hre := congrArg Complex.re hz
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, Complex.zero_re] at hre
        exact mul_ne_zero hd (pow_ne_zero 2 hg) (by linarith)
      have hM11 : M 1 1 = M 0 0 := by
        have : a2 * (M 1 1 - M 0 0) = 0 := by
          dsimp [a2, M] at *; rw [hM01] at eS01; linear_combination eS01
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha2_ne)
      refine ⟨M 0 0, ?_⟩
      ext x y
      have hx : x = fun _ => x 0 := funext fun a => by fin_cases a; rfl
      have hy : y = fun _ => y 0 := funext fun a => by fin_cases a; rfl
      rw [hx, hy]
      rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;>
        simp [hx0, hy0, M, Matrix.one_apply, hM01, hM10, hM11,
          ite_eq_right (fun h : (fun _ : Fin 1 => (0 : Fin 2)) = (fun _ => 1) => zero_ne_one (congrFun h 0)),
          ite_eq_right (fun h : (fun _ : Fin 1 => (1 : Fin 2)) = (fun _ => 0) => one_ne_zero (congrFun h 0))]
    | succ m' =>
      let n := m' + 1
      have hn : 1 ≤ n := Nat.succ_pos m'
      have h2 : 2 ≤ n + 1 := by omega
      let V := V2Op h2 d g
      let Vi := V2InvOp h2 d g
      have hVV : V * Vi = 1 := V2_mul_inv h2 hd
      have hViV : Vi * V = 1 := V2_inv_mul h2 hd
      let Qt := V * Q * Vi
      have ⟨hVD, hVS⟩ := V2_conj_D_S hn (c := c) (t := t) (g := g) hd
      have hL0 : Commute (kron0 (LMat c d) (1 : Op (Fin 2) (Fin n))) Qt := by
        rw [← hVD]; exact commute_conj_unitary hViV hD
      have hM : Commute (kron0 1 (S_op hn c d t g) + kron0 Pauli.Z.matrix ((t : ℂ) • 1 + D_op hn c d t g) +
          kron0 ((g : ℂ) • Pauli.Y.matrix) 1) Qt := by
        rw [← hVS]; exact commute_conj_unitary hViV hS
      let L0 : Op (Fin 2) (Fin (n + 1)) := kron0 (LMat c d) 1
      let M := kron0 1 (S_op hn c d t g) + kron0 Pauli.Z.matrix ((t : ℂ) • 1 + D_op hn c d t g) +
        kron0 ((g : ℂ) • Pauli.Y.matrix) 1
      let W : Op (Fin 2) (Fin (n + 1)) := ((1 / 2 : ℂ)) • (M - L0 * M * L0)
      have hW_comm : Commute W Qt := (hM.sub_left (commute_mul_l (commute_mul_l hL0 hM) hL0)).smul_left _
      have hW_eq : W = kron0 (LpMat c d) ((d : ℂ) • ((t : ℂ) • 1 + D_op hn c d t g)) +
          kron0 Pauli.Y.matrix ((g : ℂ) • 1) := by
        have hLL : LMat c d * LMat c d = 1 := LMat_sq unit
        have hLLp : LMat c d * LpMat c d * LMat c d = -LpMat c d := by
          have ha := LMat_LpMat_anti (c := c) (d := d)
          calc LMat c d * LpMat c d * LMat c d = -(LpMat c d * LMat c d) * LMat c d := by
                rw [eq_neg_of_add_eq_zero_left ha]
            _ = -LpMat c d * (LMat c d * LMat c d) := by rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.neg_mul]
            _ = -LpMat c d := by rw [hLL, mul_one]
        have hLY : LMat c d * Pauli.Y.matrix * LMat c d = -Pauli.Y.matrix := by
          have ha := LMat_Y_anti (c := c) (d := d)
          calc LMat c d * Pauli.Y.matrix * LMat c d = -(Pauli.Y.matrix * LMat c d) * LMat c d := by
                rw [eq_neg_of_add_eq_zero_left ha]
            _ = -Pauli.Y.matrix * (LMat c d * LMat c d) := by rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.neg_mul]
            _ = -Pauli.Y.matrix := by rw [hLL, mul_one]
        have hL1 : LMat c d * (1 : Matrix (Fin 2) (Fin 2) ℂ) * LMat c d = 1 := by rw [mul_one, hLL]
        have hLZ : LMat c d * Pauli.Z.matrix * LMat c d = (c : ℂ) • LMat c d - (d : ℂ) • LpMat c d := by
          rw [Z_eq_LMat_LpMat unit, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, hLL, one_mul, hLLp, smul_neg, sub_eq_add_neg]
        have hconj_k (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Op (Fin 2) (Fin n)) :
            L0 * kron0 A B * L0 = kron0 (LMat c d * A * LMat c d) B := by
          simp only [L0, kron0_mul, mul_one, one_mul]
        dsimp [W, M]
        rw [mul_add, mul_add, add_mul, add_mul, hconj_k, hconj_k, hconj_k, hL1, hLZ,
          Matrix.mul_smul, Matrix.smul_mul, hLY]
        conv_lhs =>
          rw [Z_eq_LMat_LpMat unit]
        simp only [kron0_add_left, kron0_smul_left, smul_neg, sub_eq_add_neg]
        ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
          kron0, smul_eq_mul, Complex.real_smul]; ring
      -- W^2 isolates kron0 1 (D_op hn)!
      obtain ⟨ρ, hDsq⟩ := D_op_sq hn unit hd
      have hW_sq : W * W =
          (((d : ℂ) ^ 2 * ((t : ℂ) ^ 2 + ρ) + (g : ℂ) ^ 2)) • (1 : Op (Fin 2) (Fin (n + 1))) +
          ((2 * t * d ^ 2 : ℝ) : ℂ) • kron0 1 (D_op hn c d t g) := by
        rw [hW_eq]
        have hLp2 := LpMat_sq unit
        have hY2 : Pauli.Y.matrix * Pauli.Y.matrix = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two]
        have hLpY := LpMat_Y_anti (c := c) (d := d)
        rw [add_mul, mul_add, mul_add, kron0_mul, kron0_mul, kron0_mul, kron0_mul, hLp2, hY2]
        have hcross : kron0 (LpMat c d * Pauli.Y.matrix)
            (((d : ℂ) • ((t : ℂ) • 1 + D_op hn c d t g)) * ((g : ℂ) • 1)) +
            kron0 (Pauli.Y.matrix * LpMat c d)
            (((g : ℂ) • 1) * ((d : ℂ) • ((t : ℂ) • 1 + D_op hn c d t g))) = 0 := by
          have hm1 : (((d : ℂ) • ((t : ℂ) • 1 + D_op hn c d t g)) * ((g : ℂ) • 1)) =
              ((g : ℂ) • 1) * ((d : ℂ) • ((t : ℂ) • 1 + D_op hn c d t g)) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul, smul_comm]
          rw [hm1, ← kron0_add_left, hLpY]
          ext x y; simp [kron0]
        have hsq1 : ((d : ℂ) • ((t : ℂ) • 1 + D_op hn c d t g)) * ((d : ℂ) • ((t : ℂ) • 1 + D_op hn c d t g)) =
            ((d : ℂ) ^ 2 * ((t : ℂ) ^ 2 + ρ)) • 1 + ((2 * t * d ^ 2 : ℝ) : ℂ) • D_op hn c d t g := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, one_mul, one_mul, mul_one, hDsq, smul_smul]
          ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
        have hsq2 : ((g : ℂ) • (1 : Op (Fin 2) (Fin n))) * ((g : ℂ) • 1) = ((g : ℂ) ^ 2) • 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, pow_two]
        calc _ = kron0 1 (((d : ℂ) • ((t : ℂ) • 1 + D_op hn c d t g)) * ((d : ℂ) • ((t : ℂ) • 1 + D_op hn c d t g))) +
              kron0 1 (((g : ℂ) • 1) * ((g : ℂ) • 1)) +
              (kron0 (LpMat c d * Pauli.Y.matrix) (((d : ℂ) • ((t : ℂ) • 1 + D_op hn c d t g)) * ((g : ℂ) • 1)) +
               kron0 (Pauli.Y.matrix * LpMat c d) (((g : ℂ) • 1) * ((d : ℂ) • ((t : ℂ) • 1 + D_op hn c d t g)))) := by abel
          _ = _ := by
            rw [hsq1, hsq2, hcross, add_zero, kron0_add_right, kron0_smul_right, kron0_smul_right,
              kron0_smul_right, kron0_one]
            ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hD_sub : Commute (kron0 1 (D_op hn c d t g)) Qt := by
        have hsqc : Commute (W * W) Qt := commute_mul_l hW_comm hW_comm
        rw [hW_sq] at hsqc
        have hsub := hsqc.sub_left ((Commute.one_left Qt).smul_left ((d : ℂ) ^ 2 * ((t : ℂ) ^ 2 + ρ) + (g : ℂ) ^ 2))
        rw [add_sub_cancel_left] at hsub
        have hnz : ((2 * t * d ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero ht) (pow_ne_zero 2 hd))
        have := hsub.smul_left ((2 * t * d ^ 2 : ℝ) : ℂ)⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at this
      have hS_sub : Commute (kron0 1 (S_op hn c d t g)) Qt := by
        have hMeq : M - W - (c : ℂ) • (L0 * ((t : ℂ) • 1 + kron0 1 (D_op hn c d t g))) =
            kron0 1 (S_op hn c d t g) := by
          dsimp only [M, L0]
          rw [hW_eq, Z_eq_LMat_LpMat unit]
          rw [mul_add, Matrix.mul_smul, kron0_mul, mul_one, mul_one, one_mul]
          ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, kron0, smul_eq_mul]; ring
        rw [← hMeq]
        have h1 := hM.sub_left hW_comm
        have h2a : Commute ((t : ℂ) • (1 : Op (Fin 2) (Fin (n + 1))) + kron0 1 (D_op hn c d t g)) Qt :=
          ((Commute.one_left Qt).smul_left _).add_left hD_sub
        have h2 : Commute ((c : ℂ) • (L0 * ((t : ℂ) • 1 + kron0 1 (D_op hn c d t g)))) Qt :=
          (commute_mul_l hL0 h2a).smul_left _
        exact h1.sub_left h2
      have hDs := (comm_kron0_one_iff _ Qt).mp hD_sub
      have hSs := (comm_kron0_one_iff _ Qt).mp hS_sub
      have hs_scalar : ∀ i j, ∃ α : ℂ, slice0 Qt i j = α • (1 : Op (Fin 2) (Fin n)) :=
        fun i j => ih hn (slice0 Qt i j) (hDs i j) (hSs i j)
      obtain ⟨M0, hQt_eq⟩ := kron0_eq_of_slices_scalar Qt hs_scalar
      -- [L0, kron0 M0 1] = 0 and [W, kron0 M0 1] = 0 force M0 = α • 1!
      have hM0_L : Commute (LMat c d) M0 := by
        ext i j
        have e := congrFun (congrFun (congrArg (fun X => slice0 X i j) (by simpa [hQt_eq] using hL0.eq)) (fun _ => 0)) (fun _ => 0)
        simpa [L0, kron0_mul, slice0_kron0] using e
      have hW_M0 : Commute W (kron0 M0 1) := by rwa [← hQt_eq]
      -- Trace of D_op hn is 0, so trace of (t*1 + D_op hn) is t * 2^n ≠ 0!
      have hW_expand :
          kron0 (LpMat c d * M0 - M0 * LpMat c d) ((d : ℂ) • ((t : ℂ) • 1 + D_op hn c d t g)) +
          kron0 (Pauli.Y.matrix * M0 - M0 * Pauli.Y.matrix) ((g : ℂ) • 1) = 0 := by
        have hsub : W * kron0 M0 1 - kron0 M0 1 * W = 0 := sub_eq_zero.mpr hW_M0.eq
        rw [hW_eq, add_mul, mul_add, kron0_mul, kron0_mul, kron0_mul, kron0_mul, mul_one, one_mul,
          mul_one, one_mul] at hsub
        calc _ = kron0 (LpMat c d * M0) ((d : ℂ) • ((t : ℂ) • 1 + D_op hn c d t g)) -
              kron0 (M0 * LpMat c d) ((d : ℂ) • ((t : ℂ) • 1 + D_op hn c d t g)) +
              (kron0 (Pauli.Y.matrix * M0) ((g : ℂ) • 1) - kron0 (M0 * Pauli.Y.matrix) ((g : ℂ) • 1)) := by
              ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, kron0]; ring
          _ = _ := by
              ext x y
              have e := congrFun (congrFun hsub x) y
              simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at e ⊢
              linear_combination e
      -- Take trace over Fin n -> Fin 2 (using tr(D_op hn) = 0) to get d*t*[Lp, M0] + g*[Y, M0] = 0!
      have htr_D : (D_op hn c d t g).trace = 0 := by
        simp only [D_op, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub]
        have htr_conj : (W0Op hn d g * hamiltonian .openFree (canonical c d 0 t g) n * W0InvOp hn d g).trace =
            (hamiltonian .openFree (canonical c d 0 t g) n).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
          have hinv : W0InvOp hn d g * W0Op hn d g = 1 := by
            have he : starRingEnd ℂ (phaseEp d g) * (starRingEnd ℂ (phaseEp d g) * (phaseEp d g * phaseEp d g)) = 1 := by
              have := phaseEp_sq_mul_conj (g := g) hd
              rw [map_mul] at this; linear_combination this
            rw [W0InvOp, W0Op, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
            congr 1; funext x; split_ifs <;> simp [he, mul_assoc]
          rw [← Matrix.mul_assoc, hinv, one_mul]
        have htr_Z : (Op.site Pauli.Z.matrix (⟨0, hn⟩ : Fin n)).trace = 0 := trace_site_Z (⟨0, hn⟩ : Fin n)
        rw [htr_conj, sub_self, smul_zero, add_zero, htr_Z, smul_zero]
      have hlin_comm : ((d * t : ℝ) : ℂ) • (LpMat c d * M0 - M0 * LpMat c d) +
          (g : ℂ) • (Pauli.Y.matrix * M0 - M0 * Pauli.Y.matrix) = 0 := by
        ext i j
        have htr := congrArg Matrix.trace (congrArg (fun X => slice0 X i j) hW_expand)
        have hsz : slice0 (0 : Op (Fin 2) (Fin (n + 1))) i j = 0 := rfl
        simp only [slice0_add, slice0_kron0, hsz, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_zero,
          Matrix.trace_one, smul_eq_mul, htr_D, add_zero] at htr
        have hcard : (Fintype.card (Fin n → Fin 2) : ℂ) ≠ 0 := by simp
        apply mul_left_injective₀ hcard
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
        push_cast; linear_combination htr
      have hM0_scalar : ∃ α : ℂ, M0 = α • 1 := scalar_of_comm_L_and_lin unit hd ht M0 hM0_L hlin_comm
      obtain ⟨α, hα⟩ := hM0_scalar
      refine ⟨α, ?_⟩
      have hQt_α : Qt = α • 1 := by rw [hQt_eq, hα, kron0_smul_left, kron0_one]
      calc Q = Vi * Qt * V := by simp only [Qt, ← mul_assoc, hViV, one_mul]; rw [mul_assoc, hViV, mul_one]
        _ = Vi * (α • 1) * V := by rw [hQt_α]
        _ = α • 1 := by rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, hViV]

/-- **Case 2 (`s = 0, t ≠ 0, g ≠ 0`)** of the finite-segment commutant theorem:
`[H_open(m, c, d, 0, t, g), P] = 0 ∧ [Z_0, P] = 0 ⇒ P ∈ span{1}`. -/
private lemma commutant_Z0_scalar_of_g_ne_zero {m : ℕ} (hm : 1 ≤ m)
    {c d t g : ℝ} (unit : c ^ 2 + d ^ 2 = 1) (hd : d ≠ 0) (ht : t ≠ 0) (hg : g ≠ 0)
    (P : Op (Fin 2) (Fin m))
    (hH : Commute (hamiltonian .openFree (canonical c d 0 t g) m) P)
    (hZ : Commute (Op.site Pauli.Z.matrix ⟨0, hm⟩) P) :
    ∃ α : ℂ, P = α • 1 := by
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      -- Base m = 1: H_1 = -g Y_0 + t Z_0, [Z_0, P] = 0 ⇒ [Y_0, P] = 0 ⇒ P = α • 1
      rw [hamiltonian_open_one] at hH
      let M : Matrix (Fin 2) (Fin 2) ℂ := fun i j => P (fun _ => i) (fun _ => j)
      have hsum (f : (Fin 1 → Fin 2) → ℂ) : (∑ z : Fin 1 → Fin 2, f z) = ∑ k : Fin 2, f (fun _ => k) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ (fun z => by
          congr 1; funext a; fin_cases a; rfl)
      have hZM : Commute Pauli.Z.matrix M := by
        ext i j
        have e := congrFun (congrFun hZ.eq (fun _ => i)) (fun _ => j)
        simp only [Matrix.mul_apply, hsum, Op.site, Op.tensor_apply] at e ⊢
        simpa [Fin.prod_univ_one] using e
      have hHM : Commute (((-g : ℝ) : ℂ) • Pauli.Y.matrix + (t : ℂ) • Pauli.Z.matrix) M := by
        ext i j
        have e := congrFun (congrFun hH.eq (fun _ => i)) (fun _ => j)
        simp only [Matrix.mul_apply, hsum, Op.site, Op.tensor_apply, Complex.ofReal_zero, zero_mul,
          zero_add, zero_smul] at e ⊢
        simpa [Fin.prod_univ_one] using e
      have hYM : Commute Pauli.Y.matrix M := by
        have h1 := hHM.sub_left (hZM.smul_left (t : ℂ))
        rw [add_sub_cancel_right] at h1
        have hnz : ((-g : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hg)
        have := h1.smul_left ((-g : ℝ) : ℂ)⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at this
      obtain ⟨α, hα⟩ := scalar_of_comm_Z_Y M hZM hYM
      refine ⟨α, ?_⟩
      ext x y
      have hx : x = fun _ => x 0 := funext fun a => by fin_cases a; rfl
      have hy : y = fun _ => y 0 := funext fun a => by fin_cases a; rfl
      rw [hx, hy]
      have := congrFun (congrFun hα (x 0)) (y 0)
      have hxy := congrFun (congrFun hα (x 0)) (y 0)
      rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0
      · simpa [M, hx0, hy0] using hxy
      · simp only [hx0, hy0, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rw [ite_eq_right (fun h => zero_ne_one (congrFun h 0)), mul_zero]
        simpa [M, hx0, hy0] using hxy
      · simp only [hx0, hy0, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rw [ite_eq_right (fun h => one_ne_zero (congrFun h 0)), mul_zero]
        simpa [M, hx0, hy0] using hxy
      · simpa [M, hx0, hy0] using hxy
    | succ m' =>
      let n := m' + 1
      have hn : 1 ≤ n := Nat.succ_pos m'
      have h2 : 2 ≤ n + 1 := by omega
      -- U_{01} = diag(1, 1, ep, -conj(ep))
      let ep := phaseEp d g
      let cep := starRingEnd ℂ ep
      have hmc : ep * cep = 1 := phaseEp_mul_conj hd
      have hcm : cep * ep = 1 := by rw [mul_comm]; exact hmc
      let U : Op (Fin 2) (Fin (n + 1)) := Matrix.diagonal fun x =>
        if x 0 = 0 then 1 else if x ⟨1, h2⟩ = 0 then ep else -cep
      let Ui : Op (Fin 2) (Fin (n + 1)) := Matrix.diagonal fun x =>
        if x 0 = 0 then 1 else if x ⟨1, h2⟩ = 0 then cep else -ep
      have hUU : U * Ui = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; funext x; split_ifs <;> simp [hmc, hcm]
      have hUiU : Ui * U = 1 := mul_eq_one_comm.mp hUU
      let Z0 : Op (Fin 2) (Fin (n + 1)) := kron0 Pauli.Z.matrix 1
      have hZ0 : Commute Z0 P := by dsimp only [Z0]; rw [← kron0_site0]; exact hZ
      let Hfull := hamiltonian .openFree (canonical c d 0 t g) (n + 1)
      let Hodd : Op (Fin 2) (Fin (n + 1)) := ((1 / 2 : ℂ)) • (Hfull - Z0 * Hfull * Z0)
      let Heven : Op (Fin 2) (Fin (n + 1)) := ((1 / 2 : ℂ)) • (Hfull + Z0 * Hfull * Z0) - (t : ℂ) • Z0
      have hZ0H : Commute (Z0 * Hfull * Z0) P := commute_mul_l (commute_mul_l hZ0 hH) hZ0
      have hHodd_c : Commute Hodd P := (hH.sub_left hZ0H).smul_left _
      have hHeven_c : Commute Heven P :=
        ((hH.add_left hZ0H).smul_left _).sub_left (hZ0.smul_left _)
      let Pt := U * P * Ui
      have hPt_Z0 : Commute Z0 Pt := by
        have hUZ : U * Z0 * Ui = Z0 := by
          ext x y; simp only [U, Ui, Z0, Matrix.diagonal_mul, Matrix.mul_diagonal, kron0]
          by_cases hxy : x = y
          · subst hxy; simp only [Matrix.one_apply_eq, mul_one]
            split_ifs
            all_goals
              first | ring1 | linear_combination Pauli.Z.matrix (x 0) (x 0) * hmc
          · by_cases h0 : x 0 = y 0
            · have htail : Fin.tail x ≠ Fin.tail y := fun ht => hxy (by
                rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h0, ht])
              simp [htail]
            · rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0
              · exact absurd (hx0.trans hy0.symm) h0
              · simp [hx0, hy0, Pauli.matrix]
              · simp [hx0, hy0, Pauli.matrix]
              · exact absurd (hx0.trans hy0.symm) h0
        rw [← hUZ]; exact commute_conj_unitary hUiU hZ0
      let r : ℝ := Real.sqrt (d ^ 2 + g ^ 2)
      have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hUHodd : U * Hodd * Ui = (r : ℂ) • kron0 Pauli.X.matrix 1 := by
        have hposC : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        have hsq : ((r : ℝ) : ℂ) * ((r : ℝ) : ℂ) = ((d ^ 2 + g ^ 2 : ℝ) : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ d ^ 2 + g ^ 2)
        have hdg1 : ((d : ℂ) + (g : ℂ) * Complex.I) * cep = (r : ℂ) := by
          dsimp [cep, ep, phaseEp]
          simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
          change ((d : ℂ) + (g : ℂ) * Complex.I) * (((d : ℂ) + (g : ℂ) * -Complex.I) / (r : ℂ)) = (r : ℂ)
          rw [mul_div_assoc', div_eq_iff hposC, hsq]; push_cast; ring_nf; rw [Complex.I_sq]; ring
        have hdg2 : (-(d : ℂ) + (g : ℂ) * Complex.I) * (-ep) = (r : ℂ) := by
          dsimp [ep, phaseEp]
          change (-(d : ℂ) + (g : ℂ) * Complex.I) * -(((d : ℂ) + (g : ℂ) * Complex.I) / (r : ℂ)) = (r : ℂ)
          rw [mul_neg, mul_div_assoc', ← neg_div, div_eq_iff hposC, hsq]; push_cast; ring_nf; rw [Complex.I_sq]; ring
        have hdg3 : ep * ((d : ℂ) - (g : ℂ) * Complex.I) = (r : ℂ) := by
          dsimp [ep, phaseEp]
          change (((d : ℂ) + (g : ℂ) * Complex.I) / (r : ℂ)) * ((d : ℂ) - (g : ℂ) * Complex.I) = (r : ℂ)
          rw [div_mul_eq_mul_div, div_eq_iff hposC, hsq]; push_cast; ring_nf; rw [Complex.I_sq]; ring
        have hdg4 : (-cep) * (-(d : ℂ) - (g : ℂ) * Complex.I) = (r : ℂ) := by
          dsimp [cep, ep, phaseEp]
          simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
          change -(((d : ℂ) + (g : ℂ) * -Complex.I) / (r : ℂ)) * (-(d : ℂ) - (g : ℂ) * Complex.I) = (r : ℂ)
          rw [neg_mul, div_mul_eq_mul_div, ← neg_div, div_eq_iff hposC, hsq]; push_cast; ring_nf; rw [Complex.I_sq]; ring
        have hsite1_eq : ∀ x : Fin (n + 1) → Fin 2, Fin.tail x ⟨0, hn⟩ = x ⟨1, h2⟩ := fun _ => rfl
        have hZ0_diag (M : Op (Fin 2) (Fin (n + 1))) (a b : Fin (n + 1) → Fin 2) :
            (kron0 Pauli.Z.matrix (1 : Op (Fin 2) (Fin n)) * M *
              kron0 Pauli.Z.matrix (1 : Op (Fin 2) (Fin n))) a b =
            (if a 0 = b 0 then (1 : ℂ) else -1) * M a b := by
          have hz_eq : kron0 Pauli.Z.matrix (1 : Op (Fin 2) (Fin n)) =
              Matrix.diagonal (fun z => if z 0 = 0 then (1 : ℂ) else -1) := by
            ext p q; rw [← kron0_site0, site_Z_apply, Matrix.diagonal_apply]
          rw [hz_eq, Matrix.mul_diagonal, Matrix.diagonal_mul]
          rcases fin2_cases (a 0) with ha0 | ha0 <;> rcases fin2_cases (b 0) with hb0 | hb0 <;> simp [ha0, hb0]
        ext x y
        simp only [Hodd, Hfull, U, Ui, Z0, Matrix.diagonal_mul, Matrix.mul_diagonal,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hZ0_diag]
        simp only [hamiltonian_open_succ hn c d 0 t g, Matrix.add_apply, Matrix.smul_apply,
          kron0, LMat, site_Z_apply, smul_eq_mul, Matrix.one_apply, Complex.ofReal_zero, zero_mul, zero_add,
          Complex.ofReal_neg, hsite1_eq]
        by_cases htail : Fin.tail x = Fin.tail y
        · have h1y : y ⟨1, h2⟩ = x ⟨1, h2⟩ := by have := congrFun htail ⟨0, hn⟩; exact this.symm
          rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;> rcases fin2_cases (x ⟨1, h2⟩) with hx1 | hx1 <;>
            simp only [htail, h1y, hx0, hy0, hx1, Pauli.matrix, Matrix.of_apply, Matrix.cons_val',
              Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
              ite_true, ite_eq_right zero_ne_one, ite_eq_right one_ne_zero,
              zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_self, neg_mul, mul_neg, neg_neg]
          all_goals first | ring1 | linear_combination hdg1 | linear_combination -hdg1 | linear_combination hdg2
        · rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;>
            (simp only [htail, hx0, hy0, Pauli.matrix, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
              Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
              ite_true, ite_false, ite_eq_right zero_ne_one, ite_eq_right one_ne_zero,
              zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_self, neg_mul, mul_neg, neg_neg])
      have hPt_X0 : Commute (kron0 Pauli.X.matrix (1 : Op (Fin 2) (Fin n))) Pt := by
        have h1 : Commute ((r : ℂ) • kron0 Pauli.X.matrix (1 : Op (Fin 2) (Fin n))) Pt := by
          rw [← hUHodd]; exact commute_conj_unitary hUiU hHodd_c
        have hnz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        have := h1.smul_left (r : ℂ)⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at this
      have hPt_eq : Pt = kron0 1 (slice0 Pt 0 0) := eq_kron0_one_of_comm_X_Z Pt hPt_X0 hPt_Z0
      have hUHeven : U * Heven * Ui = kron0 1 (S_op hn c d t g) + kron0 Pauli.Z.matrix (D_op hn c d t g) := by
        have hZ0_diag (M : Op (Fin 2) (Fin (n + 1))) (a b : Fin (n + 1) → Fin 2) :
            (kron0 Pauli.Z.matrix (1 : Op (Fin 2) (Fin n)) * M *
              kron0 Pauli.Z.matrix (1 : Op (Fin 2) (Fin n))) a b =
            (if a 0 = b 0 then (1 : ℂ) else -1) * M a b := by
          have hz_eq : kron0 Pauli.Z.matrix (1 : Op (Fin 2) (Fin n)) =
              Matrix.diagonal (fun z => if z 0 = 0 then (1 : ℂ) else -1) := by
            ext p q; rw [← kron0_site0, site_Z_apply, Matrix.diagonal_apply]
          rw [hz_eq, Matrix.mul_diagonal, Matrix.diagonal_mul]
          rcases fin2_cases (a 0) with ha0 | ha0 <;> rcases fin2_cases (b 0) with hb0 | hb0 <;> simp [ha0, hb0]
        have hsite1_eq : ∀ x : Fin (n + 1) → Fin 2, Fin.tail x ⟨0, hn⟩ = x ⟨1, h2⟩ := fun _ => rfl
        have hep_ne : ep ≠ 0 := left_ne_zero_of_mul_eq_one hmc
        have hcep_eq : cep = ep⁻¹ := eq_inv_of_mul_eq_one_right hmc
        ext x y
        simp only [Heven, Hfull, S_op, D_op, U, Ui, W0Op, W0InvOp, Z0,
          Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul, hZ0_diag]
        simp only [hamiltonian_open_succ hn c d 0 t g, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          kron0, LMat, site_Z_apply, smul_eq_mul, Matrix.one_apply, Complex.ofReal_zero, zero_mul,
          zero_add, Complex.ofReal_neg, Matrix.mul_diagonal, Matrix.diagonal_mul, hsite1_eq]
        by_cases htail : Fin.tail x = Fin.tail y
        · have h1y : y ⟨1, h2⟩ = x ⟨1, h2⟩ := by have := congrFun htail ⟨0, hn⟩; exact this.symm
          rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;>
            rcases fin2_cases (x ⟨1, h2⟩) with hx1 | hx1
          all_goals
            simp only [htail, h1y, hx0, hy0, hx1, Pauli.matrix, Matrix.of_apply, Matrix.cons_val',
              Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
              ite_true, ite_eq_right zero_ne_one, ite_eq_right one_ne_zero,
              zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_self, neg_mul, mul_neg, neg_neg,
              map_mul, show phaseEp d g = ep from rfl, show starRingEnd ℂ ep = cep from rfl, hcep_eq]
          all_goals field_simp [hep_ne]
          all_goals ring1
        · rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;>
            rcases fin2_cases (x ⟨1, h2⟩) with hx1 | hx1 <;> rcases fin2_cases (y ⟨1, h2⟩) with hy1 | hy1
          all_goals
            simp only [htail, hx0, hy0, hx1, hy1, Pauli.matrix, Matrix.of_apply, Matrix.cons_val',
              Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
              ite_true, ite_false, ite_eq_right zero_ne_one, ite_eq_right one_ne_zero,
              zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add, sub_self, neg_mul, mul_neg, neg_neg,
              map_mul, show phaseEp d g = ep from rfl, show starRingEnd ℂ ep = cep from rfl, hcep_eq]
          all_goals field_simp [hep_ne]
          all_goals ring1
      have hPt_Heven : Commute (kron0 1 (S_op hn c d t g) + kron0 Pauli.Z.matrix (D_op hn c d t g)) Pt := by
        rw [← hUHeven]; exact commute_conj_unitary hUiU hHeven_c
      let Q0 := slice0 Pt 0 0
      have hPt_Heven' : Commute (kron0 1 (S_op hn c d t g) + kron0 Pauli.Z.matrix (D_op hn c d t g)) (kron0 1 Q0) := by
        rwa [hPt_eq] at hPt_Heven
      have h00 := congrArg (fun M => slice0 M 0 0) hPt_Heven'.eq
      have h11 := congrArg (fun M => slice0 M 1 1) hPt_Heven'.eq
      simp only [add_mul, mul_add, kron0_mul, mul_one, one_mul, slice0_add, slice0_kron0,
        Matrix.one_apply_eq, Pauli.matrix, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_smul, neg_smul] at h00 h11
      have hS0 : Commute (S_op hn c d t g) Q0 := by
        rw [Commute, SemiconjBy]
        have hadd := congrArg₂ (· + ·) h00 h11
        ext x y; have e := congrFun (congrFun hadd x) y
        simp only [Matrix.add_apply, Matrix.neg_apply] at e
        linear_combination (1 / 2 : ℂ) * e
      have hD0 : Commute (D_op hn c d t g) Q0 := by
        rw [Commute, SemiconjBy]
        have hsub := congrArg₂ (· - ·) h00 h11
        ext x y; have e := congrFun (congrFun hsub x) y
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply] at e
        linear_combination (1 / 2 : ℂ) * e
      obtain ⟨α, hα⟩ := commutant_DS_scalar hn unit hd ht hg Q0 hD0 hS0
      refine ⟨α, ?_⟩
      have hPt_α : Pt = α • 1 := by
        rw [hPt_eq]; change kron0 1 Q0 = α • 1; rw [hα, kron0_smul_right, kron0_one]
      calc P = Ui * Pt * U := by simp only [Pt, ← mul_assoc, hUiU, one_mul]; rw [mul_assoc, hUiU, mul_one]
        _ = Ui * (α • 1) * U := by rw [hPt_α]
        _ = α • 1 := by rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, hUiU]

/-! ### Section 6: Controlled-Z induction for **Case 3 (`s = 0, t ≠ 0, g = 0`)** -/

private lemma kron0_trace {m : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Op (Fin 2) (Fin m)) :
    (kron0 A B).trace = A.trace * B.trace := by
  let e : (Fin (m + 1) → Fin 2) ≃ Fin 2 × (Fin m → Fin 2) :=
    { toFun := fun x => (x 0, Fin.tail x)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun x => Fin.cons_self_tail x
      right_inv := fun p => Prod.ext rfl (by simp) }
  change ∑ x : Fin (m + 1) → Fin 2, A (x 0) (x 0) * B (Fin.tail x) (Fin.tail x) =
    (∑ i : Fin 2, A i i) * (∑ y : Fin m → Fin 2, B y y)
  rw [Fintype.sum_equiv e (fun x => A (x 0) (x 0) * B (Fin.tail x) (Fin.tail x))
    (fun p => A p.1 p.1 * B p.2 p.2) (fun _ => rfl), Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]

private lemma trace_hamiltonian_open_zero {m : ℕ} (hm : 1 ≤ m) (c d s t g : ℝ) :
    (hamiltonian .openFree (canonical c d s t g) m).trace = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [hamiltonian_open_one]
      have hsum (f : (Fin 1 → Fin 2) → ℂ) : (∑ z : Fin 1 → Fin 2, f z) = ∑ k : Fin 2, f (fun _ => k) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ (fun z => by
          congr 1; funext a; fin_cases a; rfl)
      simp only [Matrix.trace, Matrix.diag, hsum, Fin.sum_univ_two, Op.site, Op.tensor_apply,
        Fin.prod_univ_one, Function.update_self, Matrix.add_apply, Matrix.smul_apply, Pauli.matrix,
        Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      ring
    | succ m' =>
      let n := m' + 1
      have hn : 1 ≤ n := Nat.succ_pos m'
      rw [hamiltonian_open_succ hn c d s t g, Matrix.trace_add, Matrix.trace_add,
        kron0_trace, kron0_trace, kron0_trace, ih hn, mul_zero, zero_add]
      have htrL : (LMat c d).trace = 0 := by
        simp [LMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Pauli.matrix]
      have htrF : (((s * d : ℝ) : ℂ) • Pauli.X.matrix + ((-g : ℝ) : ℂ) • Pauli.Y.matrix +
          ((s * c + t : ℝ) : ℂ) • Pauli.Z.matrix).trace = 0 := by
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Pauli.matrix]
      rw [htrL, zero_mul, zero_add, htrF, zero_mul]

private lemma trace_site_zero {m : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.trace = 0) (i : Fin m) :
    (Op.site A i).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at hA
  let e : (Fin m → Fin 2) ≃ Fin 2 × ({j : Fin m // j ≠ i} → Fin 2) :=
    { toFun := fun x => (x i, fun j => x j.val)
      invFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
      left_inv := fun x => funext fun j => by by_cases h : j = i <;> simp [h]
      right_inv := fun p => Prod.ext (by simp) (funext fun j => by simp [j.2]) }
  simp only [Matrix.trace, Matrix.diag]
  rw [Fintype.sum_equiv e _ (fun p => A p.1 p.1) (fun x => by
    simp only [Op.site, Op.tensor_apply, e, Equiv.coe_fn_mk]
    rw [Finset.prod_eq_single i]
    · rw [Function.update_self]
    · intro j _ hj; rw [Function.update_of_ne hj, Matrix.one_apply_eq]
    · intro h; exact absurd (Finset.mem_univ i) h)]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Finset.sum_const, nsmul_eq_mul, ← mul_add, hA, mul_zero]

private lemma LMat_isHermitian (c d : ℝ) : (LMat c d).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j; fin_cases i <;> fin_cases j <;> simp [LMat, Pauli.matrix, Matrix.conjTranspose_apply]

private lemma site_isHermitian {m : ℕ} {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) (i : Fin m) :
    (Op.site A i).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext x y
  simp only [Matrix.conjTranspose_apply, Op.site, Op.tensor_apply, Complex.star_def, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    have e := congrFun (congrFun hA (x j)) (y j)
    simpa [Matrix.conjTranspose_apply] using e
  · simp only [Function.update_of_ne hj]
    by_cases hxy : x j = y j
    · rw [hxy, Matrix.one_apply_eq, map_one]
    · rw [Matrix.one_apply_ne (Ne.symm hxy), Matrix.one_apply_ne hxy, map_zero]

/-- Controlled-Z unitary on sites `(0, 1)`: `CZ01 = diag(1, 1, 1, -1)`. -/
private noncomputable def CZ01 {m : ℕ} (hm : 2 ≤ m) : Op (Fin 2) (Fin m) :=
  Matrix.diagonal fun x => if x ⟨0, by omega⟩ = 1 ∧ x ⟨1, hm⟩ = 1 then (-1 : ℂ) else 1

private lemma CZ01_sq {m : ℕ} (hm : 2 ≤ m) : CZ01 hm * CZ01 hm = 1 := by
  rw [CZ01, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext x; split_ifs <;> norm_num

/-- Boundary-perturbed open Hamiltonian `H'_δ(m) = H_open(m, c, d, 0, t, 0) + δ • L_{m-1}`
arising from the `Z_{m-1} = δ` eigenblocks of `H_open(m + 1, c, d, 0, t, 0)`. -/
private noncomputable def H'_delta {m : ℕ} (hm : 1 ≤ m) (c d t δ : ℝ) : Op (Fin 2) (Fin m) :=
  hamiltonian .openFree (canonical c d 0 t 0) m + (δ : ℂ) • Op.site (LMat c d) ⟨m - 1, by omega⟩

private lemma H'_delta_isHermitian {m : ℕ} (hm : 1 ≤ m) (c d t δ : ℝ) :
    (H'_delta hm c d t δ).IsHermitian := by
  unfold H'_delta
  refine Matrix.IsHermitian.add (hamiltonian_isHermitian .openFree (canonical c d 0 t 0) m) ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (site_isHermitian (LMat_isHermitian c d) _).eq]

private lemma H'_delta_trace {m : ℕ} (hm : 1 ≤ m) (c d t δ : ℝ) :
    (H'_delta hm c d t δ).trace = 0 := by
  unfold H'_delta
  rw [Matrix.trace_add, Matrix.trace_smul, trace_hamiltonian_open_zero hm c d 0 t 0,
    trace_site_zero (LMat c d) (by simp [LMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Pauli.matrix]),
    smul_zero, add_zero]

private lemma H'_delta_one (c d t δ : ℝ) :
    H'_delta (le_refl 1) c d t δ =
      Op.site (((t + δ * c : ℝ) : ℂ) • Pauli.Z.matrix + ((δ * d : ℝ) : ℂ) • Pauli.X.matrix) (0 : Fin 1) := by
  unfold H'_delta
  rw [hamiltonian_open_one, show (⟨1 - 1, by omega⟩ : Fin 1) = 0 from rfl]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Op.site, Op.tensor_apply, Fin.prod_univ_one,
    Function.update_self, LMat, smul_eq_mul, Complex.ofReal_zero, zero_mul, zero_add, neg_zero,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring

private lemma kron0_site_succ {m : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin m) :
    Op.site A j.succ = kron0 1 (Op.site A j) := by
  ext x y
  simp only [Op.site, Op.tensor_apply, kron0, Fin.prod_univ_succ,
    Function.update_of_ne (Fin.succ_ne_zero j).symm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij; simp [Fin.tail]
  · simp [Fin.tail, Function.update_of_ne hij,
      Function.update_of_ne (show i.succ ≠ j.succ from fun h => hij (Fin.succ_injective _ h))]

private lemma H'_delta_succ {n : ℕ} (hn : 1 ≤ n) (c d t δ : ℝ) :
    H'_delta (Nat.succ_pos n) c d t δ =
      kron0 1 (H'_delta hn c d t δ) +
      kron0 (LMat c d) (Op.site Pauli.Z.matrix ⟨0, hn⟩) +
      kron0 ((t : ℂ) • Pauli.Z.matrix) 1 := by
  unfold H'_delta
  rw [hamiltonian_open_succ hn c d 0 t 0]
  have hsite : Op.site (LMat c d) (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) =
      kron0 1 (Op.site (LMat c d) (⟨n - 1, by omega⟩ : Fin n)) := by
    have hidx : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = (⟨n - 1, by omega⟩ : Fin n).succ :=
      Fin.ext (by simp; omega)
    rw [hidx, kron0_site_succ]
  have hidx0 : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp)
  rw [hidx0, hsite, kron0_add_right, kron0_smul_right]
  simp only [Complex.ofReal_zero, zero_mul, zero_smul, neg_zero, zero_add]
  abel

private noncomputable def A_op {m : ℕ} (hm : 1 ≤ m) (c d t δ : ℝ) : Op (Fin 2) (Fin m) :=
  let Z0 := Op.site Pauli.Z.matrix (⟨0, hm⟩ : Fin m)
  let H := H'_delta hm c d t δ
  ((1 / 2 : ℂ)) • (H - Z0 * H * Z0) + (c : ℂ) • Z0

private noncomputable def B_op {m : ℕ} (hm : 1 ≤ m) (c d t δ : ℝ) : Op (Fin 2) (Fin m) :=
  let Z0 := Op.site Pauli.Z.matrix (⟨0, hm⟩ : Fin m)
  let H := H'_delta hm c d t δ
  ((1 / 2 : ℂ)) • (H + Z0 * H * Z0)

private lemma Z0_conj_apply {m : ℕ} (hm : 1 ≤ m) (M : Op (Fin 2) (Fin m)) (x y : Fin m → Fin 2) :
    (Op.site Pauli.Z.matrix (⟨0, hm⟩ : Fin m) * M * Op.site Pauli.Z.matrix (⟨0, hm⟩ : Fin m)) x y =
      (if x ⟨0, hm⟩ = y ⟨0, hm⟩ then (1 : ℂ) else -1) * M x y := by
  have hz : Op.site Pauli.Z.matrix (⟨0, hm⟩ : Fin m) =
      Matrix.diagonal (fun z : Fin m → Fin 2 => if z ⟨0, hm⟩ = 0 then (1 : ℂ) else -1) := by
    ext p q; rw [site_Z_apply, Matrix.diagonal_apply]
  rw [hz, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases fin2_cases (x ⟨0, hm⟩) with hx | hx <;> rcases fin2_cases (y ⟨0, hm⟩) with hy | hy <;>
    simp [hx, hy]

private lemma A_op_one (c d t δ : ℝ) :
    A_op (le_refl 1) c d t δ =
      Op.site ((c : ℂ) • Pauli.Z.matrix + ((δ * d : ℝ) : ℂ) • Pauli.X.matrix) (0 : Fin 1) := by
  ext x y
  dsimp only [A_op]
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, Z0_conj_apply,
    H'_delta_one, show (⟨0, le_refl 1⟩ : Fin 1) = 0 from rfl]
  simp only [Op.site, Op.tensor_apply, Fin.prod_univ_one, Function.update_self, smul_eq_mul]
  rcases fin2_cases (x 0) with hx | hx <;> rcases fin2_cases (y 0) with hy | hy
  all_goals simp [hx, hy, Pauli.matrix]
  all_goals ring

private lemma B_op_one (c d t δ : ℝ) :
    B_op (le_refl 1) c d t δ =
      Op.site (((t + δ * c : ℝ) : ℂ) • Pauli.Z.matrix) (0 : Fin 1) := by
  ext x y
  dsimp only [B_op]
  rw [Matrix.smul_apply, Matrix.add_apply, Z0_conj_apply, H'_delta_one,
    show (⟨0, le_refl 1⟩ : Fin 1) = 0 from rfl]
  simp only [Op.site, Op.tensor_apply, Fin.prod_univ_one, Function.update_self, smul_eq_mul]
  rcases fin2_cases (x 0) with hx | hx <;> rcases fin2_cases (y 0) with hy | hy
  all_goals simp [hx, hy, Pauli.matrix]
  all_goals ring

private lemma A_op_succ {n : ℕ} (hn : 1 ≤ n) (c d t δ : ℝ) :
    A_op (Nat.succ_pos n) c d t δ =
      kron0 ((d : ℂ) • Pauli.X.matrix) (Op.site Pauli.Z.matrix ⟨0, hn⟩) +
      kron0 ((c : ℂ) • Pauli.Z.matrix) 1 := by
  ext x y
  simp only [A_op, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Z0_conj_apply, H'_delta_succ hn, kron0, LMat, site_Z_apply]
  have hx0 : x ⟨0, Nat.succ_pos n⟩ = x 0 := rfl
  have hy0 : y ⟨0, Nat.succ_pos n⟩ = y 0 := rfl
  rw [hx0, hy0]
  by_cases htail : Fin.tail x = Fin.tail y
  · have hxy : x = y ↔ x 0 = y 0 :=
      ⟨fun h => congrFun h 0, fun h => by rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h, htail]⟩
    rcases fin2_cases (x 0) with hx | hx <;> rcases fin2_cases (y 0) with hy | hy
    · simp [htail, hxy, hx, hy, Pauli.matrix, Matrix.one_apply]
    · rcases fin2_cases (Fin.tail y ⟨0, hn⟩) with ht0 | ht0 <;>
        (simp [htail, hxy, hx, hy, ht0, Pauli.matrix]; ring)
    · rcases fin2_cases (Fin.tail y ⟨0, hn⟩) with ht0 | ht0 <;>
        (simp [htail, hxy, hx, hy, ht0, Pauli.matrix]; ring)
    · simp [htail, hxy, hx, hy, Pauli.matrix, Matrix.one_apply]
  · have hxy : x ≠ y := fun h => htail (congrArg Fin.tail h)
    rcases fin2_cases (x 0) with hx | hx <;> rcases fin2_cases (y 0) with hy | hy <;>
      simp [htail, hxy, hx, hy, Pauli.matrix, Matrix.one_apply]

private lemma B_op_succ {n : ℕ} (hn : 1 ≤ n) (c d t δ : ℝ) :
    B_op (Nat.succ_pos n) c d t δ =
      kron0 1 (H'_delta hn c d t δ) +
      kron0 ((c : ℂ) • Pauli.Z.matrix) (Op.site Pauli.Z.matrix ⟨0, hn⟩) +
      kron0 ((t : ℂ) • Pauli.Z.matrix) 1 := by
  ext x y
  simp only [B_op, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Z0_conj_apply, H'_delta_succ hn, kron0, LMat]
  have hx0 : x ⟨0, Nat.succ_pos n⟩ = x 0 := rfl
  have hy0 : y ⟨0, Nat.succ_pos n⟩ = y 0 := rfl
  rw [hx0, hy0]
  rcases fin2_cases (x 0) with hx | hx <;> rcases fin2_cases (y 0) with hy | hy <;>
    simp [hx, hy, Pauli.matrix] <;> ring

private lemma A_op_sq {m : ℕ} (hm : 1 ≤ m) {c d t δ : ℝ} (unit : c ^ 2 + d ^ 2 = 1) (hδ : δ ^ 2 = 1) :
    A_op hm c d t δ * A_op hm c d t δ = 1 := by
  have hu : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by exact_mod_cast unit
  have hδC : (δ : ℂ) ^ 2 = 1 := by exact_mod_cast hδ
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [A_op_one]
      have hsum (f : (Fin 1 → Fin 2) → ℂ) : (∑ z : Fin 1 → Fin 2, f z) = ∑ k : Fin 2, f (fun _ => k) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ (fun z => by
          congr 1; funext a; fin_cases a; rfl)
      ext x y
      have hx : x = fun _ => x 0 := funext fun a => by fin_cases a; rfl
      have hy : y = fun _ => y 0 := funext fun a => by fin_cases a; rfl
      rw [hx, hy, Matrix.mul_apply, hsum, Fin.sum_univ_two]
      rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;>
        simp [hx0, hy0, Op.site, Op.tensor_apply, Pauli.matrix, Matrix.one_apply,
          ite_eq_right (fun h : (fun _ : Fin 1 => (0 : Fin 2)) = (fun _ => 1) => zero_ne_one (congrFun h 0)),
          ite_eq_right (fun h : (fun _ : Fin 1 => (1 : Fin 2)) = (fun _ => 0) => one_ne_zero (congrFun h 0))]
      · linear_combination hu + (d : ℂ) ^ 2 * hδC
      · ring
      · ring
      · linear_combination hu + (d : ℂ) ^ 2 * hδC
    | succ m' =>
      let n := m' + 1
      have hn : 1 ≤ n := Nat.succ_pos m'
      rw [A_op_succ hn]
      have hX2 : Pauli.X.matrix * Pauli.X.matrix = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two]
      have hZ2 : Pauli.Z.matrix * Pauli.Z.matrix = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two]
      have hXZ : Pauli.X.matrix * Pauli.Z.matrix + Pauli.Z.matrix * Pauli.X.matrix = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Pauli.matrix]
      have hZ1sq : Op.site Pauli.Z.matrix (⟨0, hn⟩ : Fin n) * Op.site Pauli.Z.matrix (⟨0, hn⟩ : Fin n) = 1 := by
        ext a b
        have hz : Op.site Pauli.Z.matrix (⟨0, hn⟩ : Fin n) =
            Matrix.diagonal (fun z : Fin n → Fin 2 => if z ⟨0, hn⟩ = 0 then (1 : ℂ) else -1) := by
          ext p q; rw [site_Z_apply, Matrix.diagonal_apply]
        rw [hz, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; funext z; split_ifs <;> norm_num
      rw [add_mul, mul_add, mul_add, kron0_mul, kron0_mul, kron0_mul, kron0_mul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, hX2, hZ2, hZ1sq, mul_one, one_mul, smul_smul,
        kron0_smul_left]
      have hcross : ((c : ℂ) * (d : ℂ)) • kron0 (Pauli.X.matrix * Pauli.Z.matrix) (Op.site Pauli.Z.matrix ⟨0, hn⟩) +
          ((d : ℂ) * (c : ℂ)) • kron0 (Pauli.Z.matrix * Pauli.X.matrix) (Op.site Pauli.Z.matrix ⟨0, hn⟩) = 0 := by
        rw [mul_comm (d : ℂ) (c : ℂ), ← smul_add, ← kron0_add_left, hXZ]
        ext a b; simp [kron0]
      have hsum_eq :
          ((d : ℂ) * (d : ℂ)) • kron0 (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Op (Fin 2) (Fin n)) +
          ((c : ℂ) * (d : ℂ)) • kron0 (Pauli.X.matrix * Pauli.Z.matrix) (Op.site Pauli.Z.matrix ⟨0, hn⟩) +
          (((d : ℂ) * (c : ℂ)) • kron0 (Pauli.Z.matrix * Pauli.X.matrix) (Op.site Pauli.Z.matrix ⟨0, hn⟩) +
           ((c : ℂ) * (c : ℂ)) • kron0 (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Op (Fin 2) (Fin n))) =
          ((d : ℂ) ^ 2 + (c : ℂ) ^ 2) • (1 : Op (Fin 2) (Fin (n + 1))) := by
        calc _ = ((d : ℂ) * (d : ℂ) + (c : ℂ) * (c : ℂ)) • kron0 (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Op (Fin 2) (Fin n)) +
              (((c : ℂ) * (d : ℂ)) • kron0 (Pauli.X.matrix * Pauli.Z.matrix) (Op.site Pauli.Z.matrix ⟨0, hn⟩) +
               ((d : ℂ) * (c : ℂ)) • kron0 (Pauli.Z.matrix * Pauli.X.matrix) (Op.site Pauli.Z.matrix ⟨0, hn⟩)) := by
              ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, kron0, smul_eq_mul]; ring
          _ = ((d : ℂ) ^ 2 + (c : ℂ) ^ 2) • (1 : Op (Fin 2) (Fin (n + 1))) := by
              rw [hcross, add_zero, kron0_one, pow_two, pow_two]
      rw [hsum_eq, add_comm ((d : ℂ) ^ 2), hu, one_smul]

private lemma A_op_trace {m : ℕ} (hm : 1 ≤ m) (c d t δ : ℝ) :
    (A_op hm c d t δ).trace = 0 := by
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [A_op_one]
      exact trace_site_zero _ (by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Pauli.matrix]) 0
    | succ m' =>
      let n := m' + 1
      have hn : 1 ≤ n := Nat.succ_pos m'
      rw [A_op_succ hn, Matrix.trace_add, kron0_trace, kron0_trace]
      have hX : ((d : ℂ) • Pauli.X.matrix).trace = 0 := by
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Pauli.matrix]
      have hZ : ((c : ℂ) • Pauli.Z.matrix).trace = 0 := by
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Pauli.matrix]
      rw [hX, hZ, zero_mul, zero_mul, add_zero]

private lemma CZ01_conj_AB {n : ℕ} (hn : 1 ≤ n) (c d t δ : ℝ) :
    CZ01 (show 2 ≤ n + 1 by omega) * A_op (Nat.succ_pos n) c d t δ * CZ01 (show 2 ≤ n + 1 by omega) =
      kron0 (LMat c d) 1 ∧
    CZ01 (show 2 ≤ n + 1 by omega) * B_op (Nat.succ_pos n) c d t δ * CZ01 (show 2 ≤ n + 1 by omega) =
      kron0 1 (B_op hn c d t δ) + kron0 Pauli.Z.matrix ((t : ℂ) • 1 + A_op hn c d t δ) := by
  have h2 : 2 ≤ n + 1 := by omega
  have hsite0 : ∀ z : Fin (n + 1) → Fin 2, z ⟨0, by omega⟩ = z 0 := fun _ => rfl
  have hsite1 : ∀ z : Fin (n + 1) → Fin 2, Fin.tail z ⟨0, hn⟩ = z ⟨1, h2⟩ := fun _ => rfl
  constructor
  · ext x y
    simp only [CZ01, A_op_succ hn, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply,
      Matrix.smul_apply, kron0, LMat, site_Z_apply, smul_eq_mul, hsite0, hsite1]
    by_cases htail : Fin.tail x = Fin.tail y
    · have h1y : y ⟨1, h2⟩ = x ⟨1, h2⟩ := by have := congrFun htail ⟨0, hn⟩; exact this.symm
      rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;>
        rcases fin2_cases (x ⟨1, h2⟩) with hx1 | hx1 <;>
        simp [htail, h1y, hx0, hy0, hx1, Pauli.matrix, Matrix.one_apply]
    · rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;>
        simp [htail, hx0, hy0, Pauli.matrix]
  · rw [B_op_succ hn]
    ext x y
    simp only [CZ01, A_op, B_op, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, kron0, site_Z_apply, Z0_conj_apply,
      smul_eq_mul, hsite0, hsite1]
    by_cases htail : Fin.tail x = Fin.tail y
    · have h1y : y ⟨1, h2⟩ = x ⟨1, h2⟩ := by have := congrFun htail ⟨0, hn⟩; exact this.symm
      rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;>
        rcases fin2_cases (x ⟨1, h2⟩) with hx1 | hx1
      all_goals simp [htail, h1y, hx0, hy0, hx1, Pauli.matrix, Matrix.one_apply]
      all_goals ring
    · rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;>
        rcases fin2_cases (x ⟨1, h2⟩) with hx1 | hx1 <;> rcases fin2_cases (y ⟨1, h2⟩) with hy1 | hy1
      all_goals simp [htail, hx0, hy0, hx1, hy1, Pauli.matrix, Matrix.one_apply]
      all_goals ring

/-- Tail-supported conserved involution `W2_tail` for the critical boundary sector `t + δ c = 0`:
supported strictly on the last 2 sites `{m - 2, m - 1}`. -/
private noncomputable def W2_tail : {m : ℕ} → (1 ≤ m) → ℝ → ℝ → ℝ → Op (Fin 2) (Fin m)
  | 0, hm, _, _, _ => absurd hm (by decide)
  | 1, _, c, d, δ =>
      Op.site ((c : ℂ) • Pauli.Z.matrix + ((δ * d : ℝ) : ℂ) • Pauli.X.matrix) (0 : Fin 1)
  | k + 2, _, c, d, δ =>
      (c : ℂ) • Op.site Pauli.Z.matrix ⟨k + 1, by omega⟩ +
      ((δ * d : ℝ) : ℂ) • (Op.site Pauli.Z.matrix ⟨k, by omega⟩ * Op.site Pauli.X.matrix ⟨k + 1, by omega⟩)

private lemma site_X_apply {m : ℕ} (i : Fin m) (x y : Fin m → Fin 2) :
    Op.site Pauli.X.matrix i x y =
      if (∀ j, j ≠ i → x j = y j) ∧ x i ≠ y i then 1 else 0 := by
  simp only [Op.site, Op.tensor_apply]
  by_cases hoff : ∀ j, j ≠ i → x j = y j
  · rw [Finset.prod_eq_single i]
    · rw [Function.update_self]
      rcases fin2_cases (x i) with hx | hx <;> rcases fin2_cases (y i) with hy | hy
      · simp [hx, hy, Pauli.matrix]
      · rw [ite_eq_left ⟨hoff, by rw [hx, hy]; decide⟩]; simp [hx, hy, Pauli.matrix]
      · rw [ite_eq_left ⟨hoff, by rw [hx, hy]; decide⟩]; simp [hx, hy, Pauli.matrix]
      · simp [hx, hy, Pauli.matrix]
    · intro j _ hj; rw [Function.update_of_ne hj, hoff j hj, Matrix.one_apply_eq]
    · intro h; exact absurd (Finset.mem_univ i) h
  · push Not at hoff
    obtain ⟨j, hji, hne⟩ := hoff
    have hfalse : ¬ ((∀ k, k ≠ i → x k = y k) ∧ x i ≠ y i) := fun h => hne (h.1 j hji)
    rw [ite_eq_right hfalse]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [Function.update_of_ne hji, Matrix.one_apply_ne hne]

private lemma CZ01_conj_W2_tail {n : ℕ} (hn : 1 ≤ n) (c d δ : ℝ) :
    CZ01 (show 2 ≤ n + 1 by omega) * kron0 1 (W2_tail hn c d δ) * CZ01 (show 2 ≤ n + 1 by omega) =
      W2_tail (Nat.succ_pos n) c d δ := by
  have h2 : 2 ≤ n + 1 := by omega
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      -- n = 1, n + 1 = 2
      ext x y
      simp only [CZ01, W2_tail, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply,
        Matrix.smul_apply, kron0, smul_eq_mul]
      have hz_mul (a b : Fin 2 → Fin 2) :
          (Op.site Pauli.Z.matrix (0 : Fin 2) * Op.site Pauli.X.matrix (1 : Fin 2)) a b =
            (if a 0 = 0 then (1 : ℂ) else -1) * Op.site Pauli.X.matrix (1 : Fin 2) a b := by
        have hz : Op.site Pauli.Z.matrix (0 : Fin 2) =
            Matrix.diagonal (fun z : Fin 2 → Fin 2 => if z 0 = 0 then (1 : ℂ) else -1) := by
          ext p q; rw [site_Z_apply, Matrix.diagonal_apply]
        rw [hz, Matrix.diagonal_mul]
      have h0f : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
      have h1f : (⟨0 + 1, by omega⟩ : Fin 2) = 1 := rfl
      rw [h0f, h1f, hz_mul, site_Z_apply, site_X_apply]
      have htail : ∀ z : Fin 2 → Fin 2, Fin.tail z 0 = z 1 := fun _ => rfl
      have hsite0 : ∀ z : Fin 2 → Fin 2, z ⟨0, by omega⟩ = z 0 := fun _ => rfl
      have hsite1 : ∀ z : Fin 2 → Fin 2, z ⟨1, h2⟩ = z 1 := fun _ => rfl
      rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;>
        rcases fin2_cases (x 1) with hx1 | hx1 <;> rcases fin2_cases (y 1) with hy1 | hy1
      all_goals
        have hxy : (x = y) ↔ (x 0 = y 0 ∧ x 1 = y 1) :=
          ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ => funext fun i => by fin_cases i <;> assumption⟩
        have hall : (∀ j : Fin 2, j ≠ 1 → x j = y j) ↔ x 0 = y 0 :=
          ⟨fun h => h 0 (by decide), fun h j hj => by fin_cases j; exact h; exact (hj rfl).elim⟩
        simp [Op.site, Op.tensor_apply, Function.update_self, htail,
          hxy, hall, hx0, hy0, hx1, hy1, Pauli.matrix, Matrix.one_apply]
    | succ k' =>
      -- n = k' + 2 ≥ 2, n + 1 = k' + 3 ≥ 3: CZ01 commutes with kron0 1 (W2_tail (k'+2))!
      have hcomm_cz : CZ01 h2 * kron0 1 (W2_tail hn c d δ) * CZ01 h2 = kron0 1 (W2_tail hn c d δ) := by
        have hsite0 : ∀ z : Fin (k' + 2 + 1) → Fin 2, z ⟨0, by omega⟩ = z 0 := fun _ => rfl
        ext x y
        simp only [CZ01, Matrix.mul_diagonal, Matrix.diagonal_mul, kron0, W2_tail,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hsite0]
        have hz_mul (a b : Fin (k' + 2) → Fin 2) :
            (Op.site Pauli.Z.matrix (⟨k', by omega⟩ : Fin (k' + 2)) *
              Op.site Pauli.X.matrix (⟨k' + 1, by omega⟩ : Fin (k' + 2))) a b =
              (if a ⟨k', by omega⟩ = 0 then (1 : ℂ) else -1) *
              Op.site Pauli.X.matrix (⟨k' + 1, by omega⟩ : Fin (k' + 2)) a b := by
          have hz : Op.site Pauli.Z.matrix (⟨k', by omega⟩ : Fin (k' + 2)) =
              Matrix.diagonal (fun z : Fin (k' + 2) → Fin 2 => if z ⟨k', by omega⟩ = 0 then (1 : ℂ) else -1) := by
            ext p q; rw [site_Z_apply, Matrix.diagonal_apply]
          rw [hz, Matrix.diagonal_mul]
        rw [hz_mul, site_Z_apply, site_X_apply]
        by_cases h01 : x 0 = y 0 ∧ x ⟨1, h2⟩ = y ⟨1, h2⟩
        · rw [h01.1, h01.2]; split_ifs <;> ring
        · have hzero : (1 : Matrix (Fin 2) (Fin 2) ℂ) (x 0) (y 0) *
              ((c : ℂ) * (if Fin.tail x = Fin.tail y then if Fin.tail x ⟨k' + 1, by omega⟩ = 0 then 1 else -1 else 0) +
               ((δ * d : ℝ) : ℂ) * ((if Fin.tail x ⟨k', by omega⟩ = 0 then 1 else -1) *
                 (if (∀ j : Fin (k' + 2), j ≠ ⟨k' + 1, by omega⟩ → Fin.tail x j = Fin.tail y j) ∧
                     Fin.tail x ⟨k' + 1, by omega⟩ ≠ Fin.tail y ⟨k' + 1, by omega⟩ then 1 else 0))) = 0 := by
            by_cases h0 : x 0 = y 0
            · have h1 : x ⟨1, h2⟩ ≠ y ⟨1, h2⟩ := fun h => h01 ⟨h0, h⟩
              have ht1 : Fin.tail x 0 ≠ Fin.tail y 0 := h1
              have hne_tail : Fin.tail x ≠ Fin.tail y := fun h => ht1 (congrFun h 0)
              have hnot_all : ¬ ((∀ j : Fin (k' + 2), j ≠ ⟨k' + 1, by omega⟩ → Fin.tail x j = Fin.tail y j) ∧
                  Fin.tail x ⟨k' + 1, by omega⟩ ≠ Fin.tail y ⟨k' + 1, by omega⟩) :=
                fun h => ht1 (h.1 0 (by intro he; have := congrArg Fin.val he; simp at this))
              rw [ite_eq_right hne_tail, ite_eq_right hnot_all]; ring
            · rw [Matrix.one_apply_ne h0, zero_mul]
          rw [hzero]; ring
      rw [hcomm_cz]
      simp only [W2_tail, kron0_add_right, kron0_smul_right]
      have hidx1 : (⟨k' + 1 + 1, by omega⟩ : Fin (k' + 2 + 1)) = (⟨k' + 1, by omega⟩ : Fin (k' + 2)).succ := Fin.ext rfl
      have hidx0 : (⟨k' + 1, by omega⟩ : Fin (k' + 2 + 1)) = (⟨k', by omega⟩ : Fin (k' + 2)).succ := Fin.ext rfl
      rw [hidx1, hidx0, kron0_site_succ, kron0_site_succ, kron0_site_succ, kron0_mul, one_mul]

private lemma commute_A_op_W2_tail {m : ℕ} (hm : 1 ≤ m) (c d t δ : ℝ) :
    Commute (A_op hm c d t δ) (W2_tail hm c d δ) := by
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [A_op_one]; rfl
    | succ m' =>
      let n := m' + 1
      have hn : 1 ≤ n := Nat.succ_pos m'
      have h2 : 2 ≤ n + 1 := by omega
      have hcz := CZ01_sq h2
      have hA := (CZ01_conj_AB hn c d t δ).1
      have hW := CZ01_conj_W2_tail hn c d δ
      have hc0 : Commute (kron0 (LMat c d) (1 : Op (Fin 2) (Fin n))) (kron0 1 (W2_tail hn c d δ)) := by
        rw [Commute, SemiconjBy, kron0_mul, kron0_mul, mul_one, one_mul, mul_one, one_mul]
      have hconj := commute_conj_unitary hcz hc0
      have hA' : CZ01 h2 * kron0 (LMat c d) 1 * CZ01 h2 = A_op (Nat.succ_pos n) c d t δ := by
        rw [← hA]; simp only [← Matrix.mul_assoc, hcz, one_mul]; rw [Matrix.mul_assoc, hcz, mul_one]
      rwa [hA', hW] at hconj

private lemma W2_tail_trace {m : ℕ} (hm : 1 ≤ m) (c d δ : ℝ) :
    (W2_tail hm c d δ).trace = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      exact trace_site_zero _ (by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Pauli.matrix]) 0
    | succ m' =>
      let n := m' + 1
      have hn : 1 ≤ n := Nat.succ_pos m'
      have h2 : 2 ≤ n + 1 := by omega
      rw [← CZ01_conj_W2_tail hn c d δ, Matrix.trace_mul_cycle, Matrix.mul_assoc,
        ← Matrix.mul_assoc (CZ01 h2), CZ01_sq h2, one_mul, kron0_trace, ih hn, mul_zero]

private lemma W2_tail_sq {m : ℕ} (hm : 1 ≤ m) {c d δ : ℝ} (unit : c ^ 2 + d ^ 2 = 1) (hδ : δ ^ 2 = 1) :
    W2_tail hm c d δ * W2_tail hm c d δ = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have := A_op_sq (le_refl 1) (t := 0) unit hδ
      rwa [A_op_one] at this
    | succ m' =>
      let n := m' + 1
      have hn : 1 ≤ n := Nat.succ_pos m'
      have h2 : 2 ≤ n + 1 := by omega
      rw [← CZ01_conj_W2_tail hn c d δ]
      calc CZ01 h2 * kron0 1 (W2_tail hn c d δ) * CZ01 h2 * (CZ01 h2 * kron0 1 (W2_tail hn c d δ) * CZ01 h2)
          = CZ01 h2 * kron0 1 (W2_tail hn c d δ) * (CZ01 h2 * CZ01 h2) * kron0 1 (W2_tail hn c d δ) * CZ01 h2 := by
            simp only [Matrix.mul_assoc]
        _ = CZ01 h2 * (kron0 1 (W2_tail hn c d δ) * kron0 1 (W2_tail hn c d δ)) * CZ01 h2 := by
            rw [CZ01_sq h2, mul_one]; simp only [Matrix.mul_assoc]
        _ = CZ01 h2 * 1 * CZ01 h2 := by rw [kron0_mul, one_mul, ih hn, kron0_one]
        _ = 1 := by rw [mul_one, CZ01_sq h2]

private lemma eq_zero_of_kron0_one_W2 {n : ℕ} (hn : 1 ≤ n) {c d δ : ℝ}
    (unit : c ^ 2 + d ^ 2 = 1) (hδ : δ ^ 2 = 1)
    (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (h : kron0 A (1 : Op (Fin 2) (Fin n)) + kron0 B (W2_tail hn c d δ) = 0) :
    A = 0 ∧ B = 0 := by
  have hA : A = 0 := by
    ext i j
    have htr := congrArg Matrix.trace (congrArg (fun X => slice0 X i j) h)
    have hsz : slice0 (0 : Op (Fin 2) (Fin (n + 1))) i j = 0 := rfl
    simp only [slice0_add, slice0_kron0, hsz, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_one, Matrix.trace_zero, W2_tail_trace hn, smul_eq_mul, mul_zero, add_zero] at htr
    have hcard : (Fintype.card (Fin n → Fin 2) : ℂ) ≠ 0 := by simp
    exact (mul_eq_zero.mp htr).resolve_right hcard
  have hB : B = 0 := by
    rw [hA] at h
    have h0 : kron0 (0 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Op (Fin 2) (Fin n)) = 0 := by
      ext x y; simp [kron0]
    rw [h0, zero_add] at h
    have hmul := congrArg (fun X => X * kron0 1 (W2_tail hn c d δ)) h
    rw [kron0_mul, mul_one, W2_tail_sq hn unit hδ, zero_mul] at hmul
    ext i j
    have e := congrFun (congrFun (congrArg (fun X => slice0 X i j) hmul) (fun _ => 0)) (fun _ => 0)
    have hsz : slice0 (0 : Op (Fin 2) (Fin (n + 1))) i j = 0 := rfl
    simpa [slice0_kron0, hsz, Matrix.one_apply_eq] using e
  exact ⟨hA, hB⟩

/-- Core `CZ`-induction classifying the joint commutant of `(A_op m, B_op m)` in **Case 3**:
- When `t + δ c ≠ 0`, only scalars commute with both (`Q = α • 1`).
- When `t + δ c = 0`, the commutant is `span{1, W2_tail m}` (`Q = α • 1 + β • W2_tail m`). -/
private lemma commutant_AB_case3_ne {m : ℕ} (hm : 1 ≤ m) {c d t δ : ℝ}
    (unit : c ^ 2 + d ^ 2 = 1) (hd : d ≠ 0) (ht : t ≠ 0) (hδ : δ ^ 2 = 1) (hnt : t + δ * c ≠ 0)
    (Q : Op (Fin 2) (Fin m))
    (hA : Commute (A_op hm c d t δ) Q) (hB : Commute (B_op hm c d t δ) Q) :
    ∃ α : ℂ, Q = α • 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [A_op_one] at hA; rw [B_op_one] at hB
      let M : Matrix (Fin 2) (Fin 2) ℂ := fun i j => Q (fun _ => i) (fun _ => j)
      have hsum (f : (Fin 1 → Fin 2) → ℂ) : (∑ z : Fin 1 → Fin 2, f z) = ∑ k : Fin 2, f (fun _ => k) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ (fun z => by
          congr 1; funext a; fin_cases a; rfl)
      have hZM : Commute Pauli.Z.matrix M := by
        have h1 : Commute (((t + δ * c : ℝ) : ℂ) • Pauli.Z.matrix) M := by
          ext i j
          have e := congrFun (congrFun hB.eq (fun _ => i)) (fun _ => j)
          simp only [Matrix.mul_apply, hsum, Op.site, Op.tensor_apply, Fin.prod_univ_one,
            Function.update_self] at e ⊢
          exact e
        have hnz : ((t + δ * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnt
        have := h1.smul_left ((t + δ * c : ℝ) : ℂ)⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at this
      have hXM : Commute Pauli.X.matrix M := by
        have h1 : Commute ((c : ℂ) • Pauli.Z.matrix + ((δ * d : ℝ) : ℂ) • Pauli.X.matrix) M := by
          ext i j
          have e := congrFun (congrFun hA.eq (fun _ => i)) (fun _ => j)
          simp only [Matrix.mul_apply, hsum, Op.site, Op.tensor_apply, Fin.prod_univ_one,
            Function.update_self] at e ⊢
          exact e
        have h2 := h1.sub_left (hZM.smul_left (c : ℂ))
        rw [add_sub_cancel_left] at h2
        have hδ0 : δ ≠ 0 := fun h => by rw [h] at hδ; norm_num at hδ
        have hnz : ((δ * d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hδ0 hd)
        have := h2.smul_left ((δ * d : ℝ) : ℂ)⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at this
      obtain ⟨α, hα⟩ := scalar_of_comm_X_Z M hXM hZM
      refine ⟨α, ?_⟩
      ext x y
      have hx : x = fun _ => x 0 := funext fun a => by fin_cases a; rfl
      have hy : y = fun _ => y 0 := funext fun a => by fin_cases a; rfl
      rw [hx, hy]
      have hxy := congrFun (congrFun hα (x 0)) (y 0)
      rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0
      · simpa [M, hx0, hy0] using hxy
      · simp only [hx0, hy0, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rw [ite_eq_right (fun h => zero_ne_one (congrFun h 0)), mul_zero]
        simpa [M, hx0, hy0] using hxy
      · simp only [hx0, hy0, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        rw [ite_eq_right (fun h => one_ne_zero (congrFun h 0)), mul_zero]
        simpa [M, hx0, hy0] using hxy
      · simpa [M, hx0, hy0] using hxy
    | succ m' =>
      let n := m' + 1
      have hn : 1 ≤ n := Nat.succ_pos m'
      have h2 : 2 ≤ n + 1 := by omega
      have hcz := CZ01_sq h2
      let Qt := CZ01 h2 * Q * CZ01 h2
      have ⟨hCA, hCB⟩ := CZ01_conj_AB hn c d t δ
      let L0 : Op (Fin 2) (Fin (n + 1)) := kron0 (LMat c d) 1
      let M := kron0 1 (B_op hn c d t δ) + kron0 Pauli.Z.matrix ((t : ℂ) • 1 + A_op hn c d t δ)
      have hL0 : Commute L0 Qt := by rw [show L0 = _ from hCA.symm]; exact commute_conj_unitary hcz hA
      have hM : Commute M Qt := by rw [show M = _ from hCB.symm]; exact commute_conj_unitary hcz hB
      let W : Op (Fin 2) (Fin (n + 1)) := ((1 / 2 : ℂ)) • (M - L0 * M * L0)
      have hW_comm : Commute W Qt := (hM.sub_left (commute_mul_l (commute_mul_l hL0 hM) hL0)).smul_left _
      have hW_eq : W = kron0 (LpMat c d) ((d : ℂ) • ((t : ℂ) • 1 + A_op hn c d t δ)) := by
        have hLL := LMat_sq unit
        have hLLp : LMat c d * LpMat c d * LMat c d = -LpMat c d := by
          have ha := LMat_LpMat_anti (c := c) (d := d)
          calc LMat c d * LpMat c d * LMat c d = -(LpMat c d * LMat c d) * LMat c d := by
                rw [eq_neg_of_add_eq_zero_left ha]
            _ = -LpMat c d * (LMat c d * LMat c d) := by rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.neg_mul]
            _ = -LpMat c d := by rw [hLL, mul_one]
        have hL1 : LMat c d * (1 : Matrix (Fin 2) (Fin 2) ℂ) * LMat c d = 1 := by rw [mul_one, hLL]
        have hLZ : LMat c d * Pauli.Z.matrix * LMat c d = (c : ℂ) • LMat c d - (d : ℂ) • LpMat c d := by
          rw [Z_eq_LMat_LpMat unit, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, hLL, one_mul, hLLp, smul_neg, sub_eq_add_neg]
        have hconj_k (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Op (Fin 2) (Fin n)) :
            L0 * kron0 X Y * L0 = kron0 (LMat c d * X * LMat c d) Y := by
          simp only [L0, kron0_mul, mul_one, one_mul]
        dsimp [W, M]
        rw [mul_add, add_mul, hconj_k, hconj_k, hL1, hLZ]
        conv_lhs => rw [Z_eq_LMat_LpMat unit]
        simp only [kron0_add_left, kron0_smul_left, sub_eq_add_neg]
        ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
          kron0, smul_eq_mul, Complex.real_smul]; ring
      have hW_sq : W * W = ((d : ℂ) ^ 2 * ((t : ℂ) ^ 2 + 1)) • (1 : Op (Fin 2) (Fin (n + 1))) +
          ((2 * t * d ^ 2 : ℝ) : ℂ) • kron0 1 (A_op hn c d t δ) := by
        rw [hW_eq, kron0_mul, LpMat_sq unit, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          one_mul, one_mul, mul_one, A_op_sq hn unit hδ, smul_smul]
        simp only [kron0_add_right, kron0_smul_right, kron0_one]
        ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, kron0, smul_eq_mul]; push_cast; ring
      have hA_sub : Commute (kron0 1 (A_op hn c d t δ)) Qt := by
        have hsqc : Commute (W * W) Qt := commute_mul_l hW_comm hW_comm
        rw [hW_sq] at hsqc
        have hsub := hsqc.sub_left ((Commute.one_left Qt).smul_left ((d : ℂ) ^ 2 * ((t : ℂ) ^ 2 + 1)))
        rw [add_sub_cancel_left] at hsub
        have hnz : ((2 * t * d ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero ht) (pow_ne_zero 2 hd))
        have := hsub.smul_left ((2 * t * d ^ 2 : ℝ) : ℂ)⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at this
      have hB_sub : Commute (kron0 1 (B_op hn c d t δ)) Qt := by
        have hMeq : M - W - (c : ℂ) • (L0 * ((t : ℂ) • 1 + kron0 1 (A_op hn c d t δ))) =
            kron0 1 (B_op hn c d t δ) := by
          dsimp only [M, L0]
          rw [hW_eq, Z_eq_LMat_LpMat unit, mul_add, Matrix.mul_smul, kron0_mul, mul_one, mul_one, one_mul]
          ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, kron0, smul_eq_mul]; ring
        rw [← hMeq]
        have h2a : Commute ((t : ℂ) • (1 : Op (Fin 2) (Fin (n + 1))) + kron0 1 (A_op hn c d t δ)) Qt :=
          ((Commute.one_left Qt).smul_left _).add_left hA_sub
        exact (hM.sub_left hW_comm).sub_left ((commute_mul_l hL0 h2a).smul_left _)
      have hAs := (comm_kron0_one_iff _ Qt).mp hA_sub
      have hBs := (comm_kron0_one_iff _ Qt).mp hB_sub
      have hs_scalar : ∀ i j, ∃ α : ℂ, slice0 Qt i j = α • (1 : Op (Fin 2) (Fin n)) :=
        fun i j => ih hn (slice0 Qt i j) (hAs i j) (hBs i j)
      obtain ⟨M0, hQt_eq⟩ := kron0_eq_of_slices_scalar Qt hs_scalar
      have hM0_L : Commute (LMat c d) M0 := by
        ext i j
        have e := congrFun (congrFun (congrArg (fun X => slice0 X i j) (by simpa [hQt_eq] using hL0.eq)) (fun _ => 0)) (fun _ => 0)
        simpa [L0, kron0_mul, slice0_kron0] using e
      have hM0_Lp : Commute (LpMat c d) M0 := by
        have hW_M0 : Commute W (kron0 M0 1) := by rwa [← hQt_eq]
        have hsub : kron0 (LpMat c d * M0 - M0 * LpMat c d) ((d : ℂ) • ((t : ℂ) • 1 + A_op hn c d t δ)) = 0 := by
          have hs := sub_eq_zero.mpr hW_M0.eq
          rw [hW_eq, kron0_mul, kron0_mul, mul_one, one_mul] at hs
          ext x y; have e := congrFun (congrFun hs x) y
          simp only [Matrix.sub_apply, Matrix.zero_apply, kron0] at e ⊢; linear_combination e
        rw [Commute, SemiconjBy]; rw [← sub_eq_zero]
        ext i j
        have htr := congrArg Matrix.trace (congrArg (fun X => slice0 X i j) hsub)
        have hsz : slice0 (0 : Op (Fin 2) (Fin (n + 1))) i j = 0 := rfl
        simp only [slice0_kron0, hsz, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
          Matrix.trace_zero, A_op_trace hn, smul_eq_mul, add_zero] at htr
        have hnz : (d : ℂ) * ((t : ℂ) * (Fintype.card (Fin n → Fin 2) : ℂ)) ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) (by simp))
        exact (mul_eq_zero.mp (by linear_combination htr :
          (LpMat c d * M0 - M0 * LpMat c d) i j * ((d : ℂ) * ((t : ℂ) * (Fintype.card (Fin n → Fin 2) : ℂ))) = 0)).resolve_right hnz
      obtain ⟨α, hα⟩ := scalar_of_comm_L_Lp unit M0 hM0_L hM0_Lp
      refine ⟨α, ?_⟩
      have hQt_α : Qt = α • 1 := by rw [hQt_eq, hα, kron0_smul_left, kron0_one]
      calc Q = CZ01 h2 * Qt * CZ01 h2 := by simp only [Qt, ← mul_assoc, hcz, one_mul]; rw [mul_assoc, hcz, mul_one]
        _ = CZ01 h2 * (α • 1) * CZ01 h2 := by rw [hQt_α]
        _ = α • 1 := by rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, hcz]

private lemma commutant_AB_case3_eq {m : ℕ} (hm : 1 ≤ m) {c d t δ : ℝ}
    (unit : c ^ 2 + d ^ 2 = 1) (hd : d ≠ 0) (ht : t ≠ 0) (hδ : δ ^ 2 = 1) (hzt : t + δ * c = 0)
    (Q : Op (Fin 2) (Fin m))
    (hA : Commute (A_op hm c d t δ) Q) (hB : Commute (B_op hm c d t δ) Q) :
    ∃ α β : ℂ, Q = α • 1 + β • W2_tail hm c d δ := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [A_op_one] at hA
      let M : Matrix (Fin 2) (Fin 2) ℂ := fun i j => Q (fun _ => i) (fun _ => j)
      let A1 : Matrix (Fin 2) (Fin 2) ℂ := (c : ℂ) • Pauli.Z.matrix + ((δ * d : ℝ) : ℂ) • Pauli.X.matrix
      have hsum (f : (Fin 1 → Fin 2) → ℂ) : (∑ z : Fin 1 → Fin 2, f z) = ∑ k : Fin 2, f (fun _ => k) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ (fun z => by
          congr 1; funext a; fin_cases a; rfl)
      have hAM : Commute A1 M := by
        ext i j
        have e := congrFun (congrFun hA.eq (fun _ => i)) (fun _ => j)
        simp only [Matrix.mul_apply, hsum, Op.site, Op.tensor_apply, Fin.prod_univ_one,
          Function.update_self] at e ⊢
        exact e
      have hu : (c : ℂ) ^ 2 + ((δ * d : ℝ) : ℂ) ^ 2 = 1 := by
        have : c ^ 2 + (δ * d) ^ 2 = 1 := by nlinarith [unit, hδ]
        exact_mod_cast this
      have hδd : δ * d ≠ 0 := mul_ne_zero (fun h => by rw [h] at hδ; norm_num at hδ) hd
      have hδdC : ((δ * d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδd
      have h00 := congrFun (congrFun hAM.eq 0) 0
      have h01 := congrFun (congrFun hAM.eq 0) 1
      simp only [A1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
        Pauli.matrix, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        mul_zero, mul_one, add_zero, zero_add] at h00 h01
      have h10_eq : M 1 0 = M 0 1 := by
        have : ((δ * d : ℝ) : ℂ) * (M 1 0 - M 0 1) = 0 := by linear_combination h00
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hδdC)
      have hdiff : ((δ * d : ℝ) : ℂ) * (M 1 1 - M 0 0) + 2 * (c : ℂ) * M 0 1 = 0 := by linear_combination h01
      let α : ℂ := ((1 / 2 : ℂ)) * (M 0 0 + M 1 1)
      let β : ℂ := ((1 / 2 : ℂ)) * ((c : ℂ) * (M 0 0 - M 1 1) + 2 * ((δ * d : ℝ) : ℂ) * M 0 1)
      have hu' : (c : ℂ) ^ 2 + ((δ : ℂ) * (d : ℂ)) ^ 2 = 1 := by push_cast at hu; exact hu
      have hdiff' : ((δ : ℂ) * (d : ℂ)) * (M 1 1 - M 0 0) + 2 * (c : ℂ) * M 0 1 = 0 := by
        push_cast at hdiff; exact hdiff
      have hM_eq : M = α • 1 + β • A1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [α, β, A1, Pauli.matrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
            Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
            Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, h10_eq, Complex.ofReal_mul,
            Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ite_true, ite_false]
        · linear_combination -(1 / 2 : ℂ) * (M 0 0 - M 1 1) * hu' -
            (1 / 2 : ℂ) * ((δ : ℂ) * (d : ℂ)) * hdiff'
        · linear_combination -M 0 1 * hu' + (1 / 2 : ℂ) * (c : ℂ) * hdiff'
        · linear_combination -M 0 1 * hu' + (1 / 2 : ℂ) * (c : ℂ) * hdiff'
        · linear_combination -(1 / 2 : ℂ) * (M 1 1 - M 0 0) * hu' +
            (1 / 2 : ℂ) * ((δ : ℂ) * (d : ℂ)) * hdiff'
      refine ⟨α, β, ?_⟩
      ext x y
      have hx : x = fun _ => x 0 := funext fun a => by fin_cases a; rfl
      have hy : y = fun _ => y 0 := funext fun a => by fin_cases a; rfl
      rw [hx, hy]
      have e := congrFun (congrFun hM_eq (x 0)) (y 0)
      rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0
      · simp only [hx0, hy0, M, A1, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
        simpa [hx0, hy0, W2_tail, Op.site, Op.tensor_apply, Fin.prod_univ_one, Function.update_self] using e
      · simp only [hx0, hy0, M, A1, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne zero_ne_one, smul_eq_mul, mul_zero, zero_add] at e
        simp only [hx0, hy0, W2_tail, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          Op.site, Op.tensor_apply, Fin.prod_univ_one, Function.update_self, smul_eq_mul,
          ite_eq_right (fun h : (fun _ : Fin 1 => (0 : Fin 2)) = (fun _ => 1) => zero_ne_one (congrFun h 0)),
          mul_zero, zero_add]
        exact e
      · simp only [hx0, hy0, M, A1, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne one_ne_zero, smul_eq_mul, mul_zero, zero_add] at e
        simp only [hx0, hy0, W2_tail, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          Op.site, Op.tensor_apply, Fin.prod_univ_one, Function.update_self, smul_eq_mul,
          ite_eq_right (fun h : (fun _ : Fin 1 => (1 : Fin 2)) = (fun _ => 0) => one_ne_zero (congrFun h 0)),
          mul_zero, zero_add]
        exact e
      · simp only [hx0, hy0, M, A1, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at e
        simpa [hx0, hy0, W2_tail, Op.site, Op.tensor_apply, Fin.prod_univ_one, Function.update_self] using e
    | succ m' =>
      let n := m' + 1
      have hn : 1 ≤ n := Nat.succ_pos m'
      have h2 : 2 ≤ n + 1 := by omega
      have hcz := CZ01_sq h2
      let Qt := CZ01 h2 * Q * CZ01 h2
      have ⟨hCA, hCB⟩ := CZ01_conj_AB hn c d t δ
      let L0 : Op (Fin 2) (Fin (n + 1)) := kron0 (LMat c d) 1
      let M := kron0 1 (B_op hn c d t δ) + kron0 Pauli.Z.matrix ((t : ℂ) • 1 + A_op hn c d t δ)
      have hL0 : Commute L0 Qt := by rw [show L0 = _ from hCA.symm]; exact commute_conj_unitary hcz hA
      have hM : Commute M Qt := by rw [show M = _ from hCB.symm]; exact commute_conj_unitary hcz hB
      let W : Op (Fin 2) (Fin (n + 1)) := ((1 / 2 : ℂ)) • (M - L0 * M * L0)
      have hW_comm : Commute W Qt := (hM.sub_left (commute_mul_l (commute_mul_l hL0 hM) hL0)).smul_left _
      have hW_eq : W = kron0 (LpMat c d) ((d : ℂ) • ((t : ℂ) • 1 + A_op hn c d t δ)) := by
        have hLL := LMat_sq unit
        have hLLp : LMat c d * LpMat c d * LMat c d = -LpMat c d := by
          have ha := LMat_LpMat_anti (c := c) (d := d)
          calc LMat c d * LpMat c d * LMat c d = -(LpMat c d * LMat c d) * LMat c d := by
                rw [eq_neg_of_add_eq_zero_left ha]
            _ = -LpMat c d * (LMat c d * LMat c d) := by rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.neg_mul]
            _ = -LpMat c d := by rw [hLL, mul_one]
        have hL1 : LMat c d * (1 : Matrix (Fin 2) (Fin 2) ℂ) * LMat c d = 1 := by rw [mul_one, hLL]
        have hLZ : LMat c d * Pauli.Z.matrix * LMat c d = (c : ℂ) • LMat c d - (d : ℂ) • LpMat c d := by
          rw [Z_eq_LMat_LpMat unit, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, hLL, one_mul, hLLp, smul_neg, sub_eq_add_neg]
        have hconj_k (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Op (Fin 2) (Fin n)) :
            L0 * kron0 X Y * L0 = kron0 (LMat c d * X * LMat c d) Y := by
          simp only [L0, kron0_mul, mul_one, one_mul]
        dsimp [W, M]
        rw [mul_add, add_mul, hconj_k, hconj_k, hL1, hLZ]
        conv_lhs => rw [Z_eq_LMat_LpMat unit]
        simp only [kron0_add_left, kron0_smul_left, sub_eq_add_neg]
        ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
          kron0, smul_eq_mul, Complex.real_smul]; ring
      have hW_sq : W * W = ((d : ℂ) ^ 2 * ((t : ℂ) ^ 2 + 1)) • (1 : Op (Fin 2) (Fin (n + 1))) +
          ((2 * t * d ^ 2 : ℝ) : ℂ) • kron0 1 (A_op hn c d t δ) := by
        rw [hW_eq, kron0_mul, LpMat_sq unit, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          add_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          one_mul, one_mul, mul_one, A_op_sq hn unit hδ, smul_smul]
        simp only [kron0_add_right, kron0_smul_right, kron0_one]
        ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, kron0, smul_eq_mul]; push_cast; ring
      have hA_sub : Commute (kron0 1 (A_op hn c d t δ)) Qt := by
        have hsqc : Commute (W * W) Qt := commute_mul_l hW_comm hW_comm
        rw [hW_sq] at hsqc
        have hsub := hsqc.sub_left ((Commute.one_left Qt).smul_left ((d : ℂ) ^ 2 * ((t : ℂ) ^ 2 + 1)))
        rw [add_sub_cancel_left] at hsub
        have hnz : ((2 * t * d ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero ht) (pow_ne_zero 2 hd))
        have := hsub.smul_left ((2 * t * d ^ 2 : ℝ) : ℂ)⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at this
      have hB_sub : Commute (kron0 1 (B_op hn c d t δ)) Qt := by
        have hMeq : M - W - (c : ℂ) • (L0 * ((t : ℂ) • 1 + kron0 1 (A_op hn c d t δ))) =
            kron0 1 (B_op hn c d t δ) := by
          dsimp only [M, L0]
          rw [hW_eq, Z_eq_LMat_LpMat unit, mul_add, Matrix.mul_smul, kron0_mul, mul_one, mul_one, one_mul]
          ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, kron0, smul_eq_mul]; ring
        rw [← hMeq]
        have h2a : Commute ((t : ℂ) • (1 : Op (Fin 2) (Fin (n + 1))) + kron0 1 (A_op hn c d t δ)) Qt :=
          ((Commute.one_left Qt).smul_left _).add_left hA_sub
        exact (hM.sub_left hW_comm).sub_left ((commute_mul_l hL0 h2a).smul_left _)
      have hAs := (comm_kron0_one_iff _ Qt).mp hA_sub
      have hBs := (comm_kron0_one_iff _ Qt).mp hB_sub
      have hs_span : ∀ i j, ∃ α β : ℂ, slice0 Qt i j = α • (1 : Op (Fin 2) (Fin n)) + β • W2_tail hn c d δ :=
        fun i j => ih hn (slice0 Qt i j) (hAs i j) (hBs i j)
      let M0 : Matrix (Fin 2) (Fin 2) ℂ := fun i j => (hs_span i j).choose
      let N0 : Matrix (Fin 2) (Fin 2) ℂ := fun i j => (hs_span i j).choose_spec.choose
      have hQt_eq : Qt = kron0 M0 1 + kron0 N0 (W2_tail hn c d δ) := by
        ext x y
        have e := congrFun (congrFun (hs_span (x 0) (y 0)).choose_spec.choose_spec (Fin.tail x)) (Fin.tail y)
        simpa [slice0, kron0, M0, N0, Fin.cons_self_tail] using e
      have hL_comm : kron0 (LMat c d * M0 - M0 * LMat c d) (1 : Op (Fin 2) (Fin n)) +
          kron0 (LMat c d * N0 - N0 * LMat c d) (W2_tail hn c d δ) = 0 := by
        have hs : L0 * Qt - Qt * L0 = 0 := sub_eq_zero.mpr hL0.eq
        rw [hQt_eq] at hs
        simp only [L0, mul_add, add_mul, kron0_mul, mul_one, one_mul] at hs
        ext x y; have e := congrFun (congrFun hs x) y
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, kron0] at e ⊢
        linear_combination e
      obtain ⟨hML0, hNL0⟩ := eq_zero_of_kron0_one_W2 hn unit hδ _ _ hL_comm
      have hM0_L : Commute (LMat c d) M0 := sub_eq_zero.mp hML0
      have hN0_L : Commute (LMat c d) N0 := sub_eq_zero.mp hNL0
      -- Use [W, Qt] = 0 and left-multiply by kron0 1 (t•1 - A_op hn) to cancel (t•1 + A_op hn)!
      have hW_comm0 : kron0 (LpMat c d * M0 - M0 * LpMat c d) ((d : ℂ) • ((t : ℂ) • 1 + A_op hn c d t δ)) +
          kron0 (LpMat c d * N0 - N0 * LpMat c d) ((d : ℂ) • (((t : ℂ) • 1 + A_op hn c d t δ) * W2_tail hn c d δ)) = 0 := by
        have hs : W * Qt - Qt * W = 0 := sub_eq_zero.mpr hW_comm.eq
        rw [hQt_eq, hW_eq] at hs
        have hAW : ((t : ℂ) • 1 + A_op hn c d t δ) * W2_tail hn c d δ =
            W2_tail hn c d δ * ((t : ℂ) • 1 + A_op hn c d t δ) :=
          (((Commute.one_left _).smul_left _).add_left (commute_A_op_W2_tail hn c d t δ)).eq
        rw [mul_add, add_mul, kron0_mul, kron0_mul, kron0_mul, kron0_mul, mul_one, one_mul,
          Matrix.smul_mul, Matrix.mul_smul, ← hAW] at hs
        ext x y; have e := congrFun (congrFun hs x) y
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, kron0] at e ⊢
        linear_combination e
      have hmul_left := congrArg (fun X => kron0 1 ((t : ℂ) • 1 - A_op hn c d t δ) * X) hW_comm0
      have hdiff_sq : ((t : ℂ) • (1 : Op (Fin 2) (Fin n)) - A_op hn c d t δ) *
          ((t : ℂ) • 1 + A_op hn c d t δ) = ((-(d ^ 2) : ℝ) : ℂ) • 1 := by
        have ht_eq : t = -(δ * c) := by linarith
        have ht2 : t ^ 2 - 1 = -(d ^ 2) := by
          have : t ^ 2 = δ ^ 2 * c ^ 2 := by rw [ht_eq]; ring
          rw [hδ, one_mul] at this; linarith
        have ht2C : ((t : ℂ) ^ 2 - 1) = ((-(d ^ 2) : ℝ) : ℂ) := by exact_mod_cast ht2
        rw [sub_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, one_mul, one_mul, mul_one, A_op_sq hn unit hδ, smul_smul]
        ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← ht2C]; ring
      rw [mul_add, kron0_mul, kron0_mul, one_mul, one_mul, mul_zero,
        Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, hdiff_sq, Matrix.smul_mul, one_mul,
        smul_smul, smul_smul, kron0_smul_right, kron0_smul_right, ← smul_add] at hmul_left
      have hnz_d3 : (d : ℂ) * ((-(d ^ 2) : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (pow_ne_zero 2 hd)))
      have hLp_comm : kron0 (LpMat c d * M0 - M0 * LpMat c d) (1 : Op (Fin 2) (Fin n)) +
          kron0 (LpMat c d * N0 - N0 * LpMat c d) (W2_tail hn c d δ) = 0 := by
        have hsc := congrArg (fun X => ((d : ℂ) * ((-(d ^ 2) : ℝ) : ℂ))⁻¹ • X) hmul_left
        rw [smul_smul, inv_mul_cancel₀ hnz_d3, one_smul, smul_zero] at hsc
        exact hsc
      obtain ⟨hMLp0, hNLp0⟩ := eq_zero_of_kron0_one_W2 hn unit hδ _ _ hLp_comm
      have hM0_Lp : Commute (LpMat c d) M0 := sub_eq_zero.mp hMLp0
      have hN0_Lp : Commute (LpMat c d) N0 := sub_eq_zero.mp hNLp0
      obtain ⟨α, hα⟩ := scalar_of_comm_L_Lp unit M0 hM0_L hM0_Lp
      obtain ⟨β, hβ⟩ := scalar_of_comm_L_Lp unit N0 hN0_L hN0_Lp
      refine ⟨α, β, ?_⟩
      have hQt_ab : Qt = α • 1 + β • kron0 1 (W2_tail hn c d δ) := by
        rw [hQt_eq, hα, hβ, kron0_smul_left, kron0_smul_left, kron0_one]
      calc Q = CZ01 h2 * Qt * CZ01 h2 := by simp only [Qt, ← mul_assoc, hcz, one_mul]; rw [mul_assoc, hcz, mul_one]
        _ = CZ01 h2 * (α • 1 + β • kron0 1 (W2_tail hn c d δ)) * CZ01 h2 := by rw [hQt_ab]
        _ = α • 1 + β • W2_tail (Nat.succ_pos n) c d δ := by
            rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
              mul_one, hcz, CZ01_conj_W2_tail hn c d δ]

private lemma commutant_H'_delta_Z0 {m : ℕ} (hm : 1 ≤ m) {c d t δ : ℝ}
    (unit : c ^ 2 + d ^ 2 = 1) (hd : d ≠ 0) (ht : t ≠ 0) (hδ : δ ^ 2 = 1)
    (R : Op (Fin 2) (Fin m))
    (hH : Commute (H'_delta hm c d t δ) R)
    (hZ : Commute (Op.site Pauli.Z.matrix ⟨0, hm⟩) R) :
    (t + δ * c ≠ 0 → ∃ α : ℂ, R = α • 1) ∧
    (∃ α β : ℂ, R = α • 1 + β • W2_tail hm c d δ) := by
  cases m with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [H'_delta_one] at hH
      let M : Matrix (Fin 2) (Fin 2) ℂ := fun i j => R (fun _ => i) (fun _ => j)
      have hsum (f : (Fin 1 → Fin 2) → ℂ) : (∑ z : Fin 1 → Fin 2, f z) = ∑ k : Fin 2, f (fun _ => k) :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ (fun z => by
          congr 1; funext a; fin_cases a; rfl)
      have hZM : Commute Pauli.Z.matrix M := by
        ext i j; have e := congrFun (congrFun hZ.eq (fun _ => i)) (fun _ => j)
        simpa [Matrix.mul_apply, hsum, Op.site, Op.tensor_apply, Fin.prod_univ_one] using e
      have hXM : Commute Pauli.X.matrix M := by
        have h1 : Commute (((t + δ * c : ℝ) : ℂ) • Pauli.Z.matrix + ((δ * d : ℝ) : ℂ) • Pauli.X.matrix) M := by
          ext i j; have e := congrFun (congrFun hH.eq (fun _ => i)) (fun _ => j)
          simpa [Matrix.mul_apply, hsum, Op.site, Op.tensor_apply, Fin.prod_univ_one] using e
        have h2 := h1.sub_left (hZM.smul_left ((t + δ * c : ℝ) : ℂ))
        rw [add_sub_cancel_left] at h2
        have hδ0 : δ ≠ 0 := fun h => by rw [h] at hδ; norm_num at hδ
        have hnz : ((δ * d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hδ0 hd)
        have := h2.smul_left ((δ * d : ℝ) : ℂ)⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at this
      obtain ⟨α, hα⟩ := scalar_of_comm_X_Z M hXM hZM
      have hR : R = α • 1 := by
        ext x y
        have hx : x = fun _ => x 0 := funext fun a => by fin_cases a; rfl
        have hy : y = fun _ => y 0 := funext fun a => by fin_cases a; rfl
        rw [hx, hy]
        have hxy := congrFun (congrFun hα (x 0)) (y 0)
        rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0
        · simpa [M, hx0, hy0] using hxy
        · simp only [hx0, hy0, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          rw [ite_eq_right (fun h => zero_ne_one (congrFun h 0)), mul_zero]
          simpa [M, hx0, hy0] using hxy
        · simp only [hx0, hy0, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          rw [ite_eq_right (fun h => one_ne_zero (congrFun h 0)), mul_zero]
          simpa [M, hx0, hy0] using hxy
        · simpa [M, hx0, hy0] using hxy
      exact ⟨fun _ => ⟨α, hR⟩, ⟨α, 0, by simp [hR]⟩⟩
    | succ m' =>
      let n := m' + 1
      have hn : 1 ≤ n := Nat.succ_pos m'
      have h2 : 2 ≤ n + 1 := by omega
      have hcz := CZ01_sq h2
      let Z0 : Op (Fin 2) (Fin (n + 1)) := kron0 Pauli.Z.matrix 1
      have hZ0 : Commute Z0 R := by dsimp only [Z0]; rw [← kron0_site0]; exact hZ
      let Hfull := H'_delta (Nat.succ_pos n) c d t δ
      let Hodd : Op (Fin 2) (Fin (n + 1)) := ((1 / 2 : ℂ)) • (Hfull - Z0 * Hfull * Z0)
      let Heven : Op (Fin 2) (Fin (n + 1)) := ((1 / 2 : ℂ)) • (Hfull + Z0 * Hfull * Z0) - (t : ℂ) • Z0
      have hZ0H : Commute (Z0 * Hfull * Z0) R := commute_mul_l (commute_mul_l hZ0 hH) hZ0
      have hHodd_c : Commute Hodd R := (hH.sub_left hZ0H).smul_left _
      have hHeven_c : Commute Heven R := ((hH.add_left hZ0H).smul_left _).sub_left (hZ0.smul_left _)
      let Rt := CZ01 h2 * R * CZ01 h2
      have hRt_Z0 : Commute Z0 Rt := by
        have hCZ : CZ01 h2 * Z0 * CZ01 h2 = Z0 := by
          ext x y; simp only [CZ01, Z0, Matrix.mul_diagonal, Matrix.diagonal_mul, kron0]
          by_cases hxy : x = y
          · subst hxy; split_ifs <;> ring
          · by_cases h0 : x 0 = y 0
            · have htail : Fin.tail x ≠ Fin.tail y := fun ht => hxy (by
                rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h0, ht])
              simp [htail]
            · rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0
              · exact absurd (hx0.trans hy0.symm) h0
              · simp [hx0, hy0, Pauli.matrix]
              · simp [hx0, hy0, Pauli.matrix]
              · exact absurd (hx0.trans hy0.symm) h0
        rw [← hCZ]; exact commute_conj_unitary hcz hZ0
      have hCHodd : CZ01 h2 * Hodd * CZ01 h2 = (d : ℂ) • kron0 Pauli.X.matrix 1 := by
        have hZ0_site : Op.site Pauli.Z.matrix (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = Z0 := by
          dsimp only [Z0]; rw [show (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 from rfl, kron0_site0]
        have hHodd_eq : Hodd = kron0 ((d : ℂ) • Pauli.X.matrix) (Op.site Pauli.Z.matrix ⟨0, hn⟩) := by
          have := A_op_succ hn c d t δ
          dsimp only [A_op, Hodd, Hfull] at this ⊢
          rw [hZ0_site] at this
          have hsub := congrArg (fun X => X - (c : ℂ) • Z0) this
          simp only [add_sub_cancel_right] at hsub
          rw [hsub]; dsimp only [Z0]; rw [← kron0_smul_left, add_sub_cancel_right]
        rw [hHodd_eq]
        have h1eq : (⟨1, h2⟩ : Fin (n + 1)) = 1 :=
          Fin.ext (by change 1 = 1 % (n + 1); exact (Nat.mod_eq_of_lt (by omega)).symm)
        have hsite0 : ∀ z : Fin (n + 1) → Fin 2, z ⟨0, by omega⟩ = z 0 := fun _ => rfl
        have hsite1 : ∀ z : Fin (n + 1) → Fin 2, Fin.tail z ⟨0, hn⟩ = z 1 := fun z => by
          rw [← h1eq]; rfl
        ext x y
        simp only [CZ01, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, kron0,
          site_Z_apply, smul_eq_mul, hsite0, hsite1, h1eq]
        by_cases htail : Fin.tail x = Fin.tail y
        · have h1y : y 1 = x 1 := by
            have := congrFun htail ⟨0, hn⟩; rw [hsite1 x, hsite1 y] at this; exact this.symm
          rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;>
            rcases fin2_cases (x 1) with hx1 | hx1 <;>
            simp [htail, h1y, hx0, hy0, hx1, Pauli.matrix, Matrix.one_apply]
        · rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0 <;>
            simp [htail, hx0, hy0, Pauli.matrix, Matrix.one_apply_ne]
      have hRt_X0 : Commute (kron0 Pauli.X.matrix (1 : Op (Fin 2) (Fin n))) Rt := by
        have h1 : Commute ((d : ℂ) • kron0 Pauli.X.matrix (1 : Op (Fin 2) (Fin n))) Rt := by
          rw [← hCHodd]; exact commute_conj_unitary hcz hHodd_c
        have hnz : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
        have := h1.smul_left (d : ℂ)⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at this
      have hRt_eq : Rt = kron0 1 (slice0 Rt 0 0) := eq_kron0_one_of_comm_X_Z Rt hRt_X0 hRt_Z0
      have hCHeven : CZ01 h2 * Heven * CZ01 h2 =
          kron0 1 (B_op hn c d t δ) + kron0 Pauli.Z.matrix (A_op hn c d t δ) := by
        have hHeven_eq : Heven = B_op (Nat.succ_pos n) c d t δ - (t : ℂ) • Z0 := by
          dsimp only [Heven, B_op, Hfull]
          dsimp only [Z0]
          rw [show Op.site Pauli.Z.matrix (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) =
            kron0 Pauli.Z.matrix 1 by rw [show (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = 0 from rfl, kron0_site0]]
        have hCZ : CZ01 h2 * Z0 * CZ01 h2 = Z0 := by
          ext x y; simp only [CZ01, Z0, Matrix.mul_diagonal, Matrix.diagonal_mul, kron0]
          by_cases hxy : x = y
          · subst hxy; split_ifs <;> ring
          · by_cases h0 : x 0 = y 0
            · have htail : Fin.tail x ≠ Fin.tail y := fun ht => hxy (by
                rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h0, ht])
              simp [htail]
            · rcases fin2_cases (x 0) with hx0 | hx0 <;> rcases fin2_cases (y 0) with hy0 | hy0
              · exact absurd (hx0.trans hy0.symm) h0
              · simp [hx0, hy0, Pauli.matrix]
              · simp [hx0, hy0, Pauli.matrix]
              · exact absurd (hx0.trans hy0.symm) h0
        rw [hHeven_eq, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hCZ,
          (CZ01_conj_AB hn c d t δ).2]
        dsimp only [Z0]; rw [kron0_add_right, kron0_smul_right, ← kron0_smul_left]
        ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, kron0, smul_eq_mul]; ring
      let Q0 := slice0 Rt 0 0
      have hRt_Heven : Commute (kron0 1 (B_op hn c d t δ) + kron0 Pauli.Z.matrix (A_op hn c d t δ)) (kron0 1 Q0) := by
        have h1 : Commute (kron0 1 (B_op hn c d t δ) + kron0 Pauli.Z.matrix (A_op hn c d t δ)) Rt := by
          rw [← hCHeven]; exact commute_conj_unitary hcz hHeven_c
        rwa [hRt_eq] at h1
      have h00 := congrArg (fun M => slice0 M 0 0) hRt_Heven.eq
      have h11 := congrArg (fun M => slice0 M 1 1) hRt_Heven.eq
      simp only [add_mul, mul_add, kron0_mul, mul_one, one_mul, slice0_add, slice0_kron0,
        Matrix.one_apply_eq, Pauli.matrix, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_smul, neg_smul] at h00 h11
      have hB0 : Commute (B_op hn c d t δ) Q0 := by
        rw [Commute, SemiconjBy]
        have hadd := congrArg₂ (· + ·) h00 h11
        ext x y; have e := congrFun (congrFun hadd x) y
        simp only [Matrix.add_apply, Matrix.neg_apply] at e; linear_combination (1 / 2 : ℂ) * e
      have hA0 : Commute (A_op hn c d t δ) Q0 := by
        rw [Commute, SemiconjBy]
        have hsub := congrArg₂ (· - ·) h00 h11
        ext x y; have e := congrFun (congrFun hsub x) y
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply] at e; linear_combination (1 / 2 : ℂ) * e
      constructor
      · intro hnt
        obtain ⟨α, hα⟩ := commutant_AB_case3_ne hn unit hd ht hδ hnt Q0 hA0 hB0
        refine ⟨α, ?_⟩
        have hRt_α : Rt = α • 1 := by
          rw [hRt_eq]; change kron0 1 Q0 = α • 1; rw [hα, kron0_smul_right, kron0_one]
        calc R = CZ01 h2 * Rt * CZ01 h2 := by simp only [Rt, ← mul_assoc, hcz, one_mul]; rw [mul_assoc, hcz, mul_one]
          _ = CZ01 h2 * (α • 1) * CZ01 h2 := by rw [hRt_α]
          _ = α • 1 := by rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, hcz]
      · by_cases hnt : t + δ * c = 0
        · obtain ⟨α, β, hαβ⟩ := commutant_AB_case3_eq hn unit hd ht hδ hnt Q0 hA0 hB0
          refine ⟨α, β, ?_⟩
          have hRt_ab : Rt = α • 1 + β • kron0 1 (W2_tail hn c d δ) := by
            rw [hRt_eq]; change kron0 1 Q0 = _
            rw [hαβ, kron0_add_right, kron0_smul_right, kron0_smul_right, kron0_one]
          calc R = CZ01 h2 * Rt * CZ01 h2 := by simp only [Rt, ← mul_assoc, hcz, one_mul]; rw [mul_assoc, hcz, mul_one]
            _ = CZ01 h2 * (α • 1 + β • kron0 1 (W2_tail hn c d δ)) * CZ01 h2 := by rw [hRt_ab]
            _ = α • 1 + β • W2_tail (Nat.succ_pos n) c d δ := by
                rw [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
                  mul_one, hcz, CZ01_conj_W2_tail hn c d δ]
        · obtain ⟨α, hα⟩ := commutant_AB_case3_ne hn unit hd ht hδ hnt Q0 hA0 hB0
          refine ⟨α, 0, ?_⟩
          have hRt_α : Rt = α • 1 := by
            rw [hRt_eq]; change kron0 1 Q0 = α • 1; rw [hα, kron0_smul_right, kron0_one]
          calc R = CZ01 h2 * Rt * CZ01 h2 := by simp only [Rt, ← mul_assoc, hcz, one_mul]; rw [mul_assoc, hcz, mul_one]
            _ = CZ01 h2 * (α • 1) * CZ01 h2 := by rw [hRt_α]
            _ = α • 1 + (0 : ℂ) • W2_tail (Nat.succ_pos n) c d δ := by
                rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, hcz, zero_smul, add_zero]

/-! Last-site block decomposition (`sliceLast` / `kronLast`) and off-diagonal intertwining kill. -/

private def sliceLast {m : ℕ} (M : Op (Fin 2) (Fin (m + 1))) (a b : Fin 2) : Op (Fin 2) (Fin m) :=
  fun x y => M (Fin.snoc x a) (Fin.snoc y b)

private def kronLast {m : ℕ} (A : Op (Fin 2) (Fin m)) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    Op (Fin 2) (Fin (m + 1)) :=
  fun x y => A (Fin.init x) (Fin.init y) * B (x (Fin.last m)) (y (Fin.last m))

private lemma kronLast_mul {m : ℕ} (A₁ A₂ : Op (Fin 2) (Fin m)) (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kronLast A₁ B₁ * kronLast A₂ B₂ = kronLast (A₁ * A₂) (B₁ * B₂) := by
  let e : (Fin (m + 1) → Fin 2) ≃ (Fin m → Fin 2) × Fin 2 :=
    { toFun := fun x => (Fin.init x, x (Fin.last m))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun x => Fin.snoc_init_self x
      right_inv := fun p => Prod.ext (by simp) (by simp) }
  ext x y
  change ∑ z : Fin (m + 1) → Fin 2, (A₁ (Fin.init x) (Fin.init z) * B₁ (x (Fin.last m)) (z (Fin.last m))) *
      (A₂ (Fin.init z) (Fin.init y) * B₂ (z (Fin.last m)) (y (Fin.last m))) =
    (∑ z : Fin m → Fin 2, A₁ (Fin.init x) z * A₂ z (Fin.init y)) *
    (∑ k : Fin 2, B₁ (x (Fin.last m)) k * B₂ k (y (Fin.last m)))
  rw [Fintype.sum_equiv e
      (fun z => (A₁ (Fin.init x) (Fin.init z) * B₁ (x (Fin.last m)) (z (Fin.last m))) *
        (A₂ (Fin.init z) (Fin.init y) * B₂ (z (Fin.last m)) (y (Fin.last m))))
      (fun p => (A₁ (Fin.init x) p.1 * B₁ (x (Fin.last m)) p.2) *
        (A₂ p.1 (Fin.init y) * B₂ p.2 (y (Fin.last m))))
      (fun _ => rfl), Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun k _ => by ring

private lemma kronLast_one {m : ℕ} :
    kronLast (1 : Op (Fin 2) (Fin m)) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext x y
  simp only [kronLast, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have h : ¬ (Fin.init x = Fin.init y ∧ x (Fin.last m) = y (Fin.last m)) := fun ⟨hi, hl⟩ =>
      hxy (by rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, hi, hl])
    by_cases hi : Fin.init x = Fin.init y
    · have hl : x (Fin.last m) ≠ y (Fin.last m) := fun h' => h ⟨hi, h'⟩
      simp [hxy, hi, hl]
    · simp [hxy, hi]

private lemma kronLast_add_left {m : ℕ} (A₁ A₂ : Op (Fin 2) (Fin m)) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    kronLast (A₁ + A₂) B = kronLast A₁ B + kronLast A₂ B := by
  ext x y; simp [kronLast, add_mul]

private lemma kronLast_add_right {m : ℕ} (A : Op (Fin 2) (Fin m)) (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kronLast A (B₁ + B₂) = kronLast A B₁ + kronLast A B₂ := by
  ext x y; simp [kronLast, mul_add]

private lemma kronLast_smul_left {m : ℕ} (c : ℂ) (A : Op (Fin 2) (Fin m)) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    kronLast (c • A) B = c • kronLast A B := by
  ext x y; simp [kronLast, mul_assoc]

private lemma kronLast_smul_right {m : ℕ} (c : ℂ) (A : Op (Fin 2) (Fin m)) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    kronLast A (c • B) = c • kronLast A B := by
  ext x y; simp [kronLast]; ring

private lemma kron0_kronLast {n : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (M : Op (Fin 2) (Fin n))
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    kron0 A (kronLast M B) = kronLast (kron0 A M) B := by
  ext x y
  simp only [kron0, kronLast]
  have h1 : Fin.init (Fin.tail x) = Fin.tail (Fin.init x) := funext fun i => by
    simp [Fin.init, Fin.tail]
  have h2 : Fin.init (Fin.tail y) = Fin.tail (Fin.init y) := funext fun i => by
    simp [Fin.init, Fin.tail]
  have h3 : Fin.tail x (Fin.last n) = x (Fin.last (n + 1)) := rfl
  have h4 : Fin.tail y (Fin.last n) = y (Fin.last (n + 1)) := rfl
  have h5 : Fin.init x 0 = x 0 := rfl
  have h6 : Fin.init y 0 = y 0 := rfl
  rw [h1, h2, h3, h4, h5, h6, mul_assoc]

private lemma site_castSucc_eq_kronLast {m : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin m) :
    Op.site A i.castSucc = kronLast (Op.site A i) 1 := by
  ext x y
  simp only [Op.site, Op.tensor_apply, kronLast, Fin.prod_univ_castSucc,
    Function.update_of_ne (Fin.castSucc_lt_last i).ne']
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : j = i
  · subst hij; simp [Fin.init]
  · simp [Fin.init, Function.update_of_ne hij,
      Function.update_of_ne (show j.castSucc ≠ i.castSucc from fun h => hij (Fin.castSucc_injective _ h))]

private lemma hamiltonian_open_init {m : ℕ} (hm : 1 ≤ m) (c d t : ℝ) :
    hamiltonian .openFree (canonical c d 0 t 0) (m + 1) =
      kronLast (hamiltonian .openFree (canonical c d 0 t 0) m) 1 +
      kronLast (Op.site (LMat c d) ⟨m - 1, by omega⟩) Pauli.Z.matrix +
      kronLast 1 ((t : ℂ) • Pauli.Z.matrix) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      -- Base m = 1, m + 1 = 2
      change hamiltonian .openFree (canonical c d 0 t 0) (1 + 1) =
        kronLast (hamiltonian .openFree (canonical c d 0 t 0) 1) 1 +
        kronLast (Op.site (LMat c d) (0 : Fin 1)) Pauli.Z.matrix +
        kronLast 1 ((t : ℂ) • Pauli.Z.matrix)
      rw [hamiltonian_open_succ (le_refl 1) c d 0 t 0, hamiltonian_open_one]
      ext x y
      simp only [Matrix.add_apply, Matrix.smul_apply, kron0, kronLast, Op.site, Op.tensor_apply,
        Fin.prod_univ_one, show (⟨0, le_refl 1⟩ : Fin 1) = 0 from rfl, Function.update_self,
        smul_eq_mul, Complex.ofReal_zero, zero_mul, zero_add, neg_zero]
      have h0 : Fin.init x 0 = x 0 := rfl
      have h0' : Fin.init y 0 = y 0 := rfl
      have h1 : Fin.tail x 0 = x 1 := rfl
      have h1' : Fin.tail y 0 = y 1 := rfl
      have hl : x (Fin.last 1) = x 1 := rfl
      have hl' : y (Fin.last 1) = y 1 := rfl
      have h1f (a b : Fin 1 → Fin 2) : (1 : Op (Fin 2) (Fin 1)) a b = (1 : Matrix (Fin 2) (Fin 2) ℂ) (a 0) (b 0) := by
        simp only [Matrix.one_apply]
        have : a = b ↔ a 0 = b 0 := ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
        simp [this]
      rw [h1f (Fin.tail x) (Fin.tail y), h1f (Fin.init x) (Fin.init y), h0, h0', h1, h1', hl, hl']
      ring
    | succ m' =>
      let n := m' + 1
      have hn : 1 ≤ n := Nat.succ_pos m'
      conv_lhs => rw [hamiltonian_open_succ (Nat.succ_pos n) c d 0 t 0, ih hn]
      rw [kron0_add_right, kron0_add_right, kron0_kronLast, kron0_kronLast, kron0_kronLast,
        kron0_one]
      have hsiteZ : Op.site Pauli.Z.matrix (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) =
          kronLast (Op.site Pauli.Z.matrix (⟨0, hn⟩ : Fin n)) 1 := by
        have hidx : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc := Fin.ext rfl
        rw [hidx, site_castSucc_eq_kronLast]
      have hsiteL : kron0 (1 : Matrix (Fin 2) (Fin 2) ℂ) (Op.site (LMat c d) (⟨n - 1, by omega⟩ : Fin n)) =
          Op.site (LMat c d) (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) := by
        have hidx : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = (⟨n - 1, by omega⟩ : Fin n).succ :=
          Fin.ext (by simp; omega)
        rw [hidx, kron0_site_succ]
      have hidx_last : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp)
      simp only [Complex.ofReal_zero, zero_mul, zero_smul, neg_zero, zero_add]
      rw [hsiteZ, kron0_kronLast,
        show kron0 ((t : ℂ) • Pauli.Z.matrix) (1 : Op (Fin 2) (Fin (n + 1))) =
          kronLast (kron0 ((t : ℂ) • Pauli.Z.matrix) (1 : Op (Fin 2) (Fin n))) 1 by
            rw [← kronLast_one (m := n), kron0_kronLast],
        hsiteL, ← hidx_last, hamiltonian_open_succ (m := m' + 1) hn c d 0 t 0]
      simp only [Complex.ofReal_zero, zero_mul, zero_smul, neg_zero, zero_add,
        kronLast_add_left]
      abel

private lemma sliceLast_mul_diag {m : ℕ} (H₀ H₁ : Op (Fin 2) (Fin m)) (P : Op (Fin 2) (Fin (m + 1)))
    (D : Op (Fin 2) (Fin (m + 1)))
    (hD00 : sliceLast D 0 0 = H₀) (hD11 : sliceLast D 1 1 = H₁)
    (hD01 : sliceLast D 0 1 = 0) (hD10 : sliceLast D 1 0 = 0) (hDP : Commute D P) :
    Commute H₀ (sliceLast P 0 0) ∧ Commute H₁ (sliceLast P 1 1) ∧
    H₀ * sliceLast P 0 1 = sliceLast P 0 1 * H₁ ∧
    H₁ * sliceLast P 1 0 = sliceLast P 1 0 * H₀ := by
  let e : (Fin (m + 1) → Fin 2) ≃ (Fin m → Fin 2) × Fin 2 :=
    { toFun := fun x => (Fin.init x, x (Fin.last m))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun x => Fin.snoc_init_self x
      right_inv := fun p => Prod.ext (by simp) (by simp) }
  have hmul (A B : Op (Fin 2) (Fin (m + 1))) (a b : Fin 2) :
      sliceLast (A * B) a b = sliceLast A a 0 * sliceLast B 0 b + sliceLast A a 1 * sliceLast B 1 b := by
    ext x y
    simp only [sliceLast, Matrix.mul_apply, Matrix.add_apply]
    rw [Fintype.sum_equiv e _ (fun p => A (Fin.snoc x a) (Fin.snoc p.1 p.2) * B (Fin.snoc p.1 p.2) (Fin.snoc y b))
      (fun z => by simp [e, Fin.snoc_init_self])]
    rw [Fintype.sum_prod_type_right, Fin.sum_univ_two]
  have heq (a b : Fin 2) :
      sliceLast D a 0 * sliceLast P 0 b + sliceLast D a 1 * sliceLast P 1 b =
      sliceLast P a 0 * sliceLast D 0 b + sliceLast P a 1 * sliceLast D 1 b := by
    have := congrArg (fun X => sliceLast X a b) hDP.eq
    rwa [hmul, hmul] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := heq 0 0; rwa [hD00, hD01, hD10, zero_mul, mul_zero, add_zero, add_zero] at this
  · have := heq 1 1; rwa [hD11, hD01, hD10, zero_mul, mul_zero, zero_add, zero_add] at this
  · have := heq 0 1; rwa [hD00, hD11, hD01, zero_mul, mul_zero, add_zero, zero_add] at this
  · have := heq 1 0; rwa [hD00, hD11, hD10, zero_mul, mul_zero, zero_add, add_zero] at this

private lemma eq_zero_of_mul_conjTranspose_eq_zero {ι : Type*} [Fintype ι]
    (E : Matrix ι ι ℂ) (h : E * Eᴴ = 0) : E = 0 := by
  ext x y
  have hxx := congrFun (congrFun h x) x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at hxx
  have hre := congrArg Complex.re hxx
  simp only [Complex.zero_re] at hre
  have hnonneg : ∀ z ∈ (Finset.univ : Finset ι), 0 ≤ (E x z * star (E x z)).re := fun z _ => by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
    nlinarith
  have hre' : ∑ z : ι, (E x z * star (E x z)).re = 0 := by simpa using hre
  have hy := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre' y (Finset.mem_univ y)
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] at hy
  apply Complex.ext
  · simp; nlinarith
  · simp; nlinarith

private lemma intertwine_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Ha Hb E : Matrix ι ι ℂ} {t : ℝ} (ht : t ≠ 0)
    (hHa_tr : Ha.trace = 0) (hHb_tr : Hb.trace = 0)
    (hinter : (Ha + (t : ℂ) • 1) * E = E * (Hb - (t : ℂ) • 1))
    (hscalar : (∃ α : ℂ, E * Eᴴ = α • 1) ∨ (∃ α : ℂ, Eᴴ * E = α • 1)) :
    E = 0 := by
  have hmain : ∀ (M₁ M₂ X : Matrix ι ι ℂ) (u : ℝ), u ≠ 0 →
      M₁.trace = 0 → M₂.trace = 0 →
      (M₁ + (u : ℂ) • 1) * X = X * (M₂ - (u : ℂ) • 1) →
      (∃ α : ℂ, X * Xᴴ = α • 1) → X = 0 := by
    intro M₁ M₂ X u hu htr₁ htr₂ hint ⟨α, hα⟩
    by_cases hα0 : α = 0
    · rw [hα0, zero_smul] at hα
      exact eq_zero_of_mul_conjTranspose_eq_zero X hα
    · have hinvR : X * (α⁻¹ • Xᴴ) = 1 := by
        rw [Matrix.mul_smul, hα, smul_smul, inv_mul_cancel₀ hα0, one_smul]
      have hinvL : (α⁻¹ • Xᴴ) * X = 1 := mul_eq_one_comm.mp hinvR
      have hXstarX : Xᴴ * X = α • 1 := by
        have := congrArg (fun M => α • M) hinvL
        rwa [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hα0, one_smul] at this
      have hmul := congrArg (fun M => M * Xᴴ) hint
      have htr := congrArg Matrix.trace hmul
      have hL_tr : ((M₁ + (u : ℂ) • 1) * X * Xᴴ).trace = α * ((u : ℂ) * (Fintype.card ι : ℂ)) := by
        rw [Matrix.mul_assoc, hα, Matrix.mul_smul, mul_one, Matrix.trace_smul, Matrix.trace_add,
          htr₁, zero_add, Matrix.trace_smul, Matrix.trace_one]; simp [smul_eq_mul]
      have hR_tr : (X * (M₂ - (u : ℂ) • 1) * Xᴴ).trace = -(α * ((u : ℂ) * (Fintype.card ι : ℂ))) := by
        rw [Matrix.trace_mul_cycle, hXstarX, Matrix.smul_mul, one_mul,
          Matrix.trace_smul, Matrix.trace_sub, htr₂, zero_sub,
          Matrix.trace_smul, Matrix.trace_one]; simp [smul_eq_mul]
      rw [hL_tr, hR_tr] at htr
      have hcard : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
      have h0 : 2 * α * (u : ℂ) * (Fintype.card ι : ℂ) = 0 := by linear_combination htr
      exact absurd h0 (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hα0) huC) hcard)
  rcases hscalar with h1 | ⟨α, hα⟩
  · exact hmain Ha Hb E t ht hHa_tr hHb_tr hinter h1
  · by_cases hα0 : α = 0
    · rw [hα0, zero_smul] at hα
      have hEstar : Eᴴ = 0 := eq_zero_of_mul_conjTranspose_eq_zero Eᴴ (by simpa using hα)
      simpa using congrArg Matrix.conjTranspose hEstar
    · have hinvL : (α⁻¹ • Eᴴ) * E = 1 := by
        rw [Matrix.smul_mul, hα, smul_smul, inv_mul_cancel₀ hα0, one_smul]
      have hinvR : E * (α⁻¹ • Eᴴ) = 1 := mul_eq_one_comm.mp hinvL
      have hEEstar : E * Eᴴ = α • 1 := by
        have := congrArg (fun M => α • M) hinvR
        rwa [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hα0, one_smul] at this
      exact hmain Ha Hb E t ht hHa_tr hHb_tr hinter ⟨α, hEEstar⟩

/-- **Case 3 (`s = 0, t ≠ 0, g = 0`)** of the finite-segment commutant theorem:
every operator `P` commuting with `H_open(m, c, d, 0, t, 0)` and `Z_0` is supported
strictly on the last three sites `{m - 3, m - 2, m - 1}`, hence lies in `rangeLE .openFree m 3`. -/
private lemma commutant_Z0_range3_of_s_g_zero {m : ℕ} (hm : 3 ≤ m)
    {c d t : ℝ} (unit : c ^ 2 + d ^ 2 = 1) (hd : d ≠ 0) (ht : t ≠ 0)
    (P : Op (Fin 2) (Fin m))
    (hH : Commute (hamiltonian .openFree (canonical c d 0 t 0) m) P)
    (hZ : Commute (Op.site Pauli.Z.matrix ⟨0, by omega⟩) P) :
    P ∈ Chain.rangeLE (Fin 2) .openFree m 3 := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hr : 2 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  -- Decompose H_open(r + 1) in the Z_{last} basis using hamiltonian_open_init
  let H₀ := H'_delta hr1 c d t 1 + (t : ℂ) • 1
  let H₁ := H'_delta hr1 c d t (-1) - (t : ℂ) • 1
  have hH_init := hamiltonian_open_init hr1 c d t
  have hD00 : sliceLast (hamiltonian .openFree (canonical c d 0 t 0) (r + 1)) 0 0 = H₀ := by
    rw [hH_init]; ext x y
    simp [sliceLast, kronLast, H₀, H'_delta, Pauli.matrix, Matrix.one_apply, Fin.init_snoc, Fin.snoc_last]
  have hD11 : sliceLast (hamiltonian .openFree (canonical c d 0 t 0) (r + 1)) 1 1 = H₁ := by
    rw [hH_init]; ext x y
    simp [sliceLast, kronLast, H₁, H'_delta, Pauli.matrix, Matrix.one_apply, Fin.init_snoc, Fin.snoc_last]; ring
  have hD01 : sliceLast (hamiltonian .openFree (canonical c d 0 t 0) (r + 1)) 0 1 = 0 := by
    rw [hH_init]; ext x y
    simp [sliceLast, kronLast, Pauli.matrix, Fin.snoc_last]
  have hD10 : sliceLast (hamiltonian .openFree (canonical c d 0 t 0) (r + 1)) 1 0 = 0 := by
    rw [hH_init]; ext x y
    simp [sliceLast, kronLast, Pauli.matrix, Fin.snoc_last]
  obtain ⟨hP00_H0, hP11_H1, hE01, hE10⟩ := sliceLast_mul_diag H₀ H₁ P _ hD00 hD11 hD01 hD10 hH
  have hP00_H : Commute (H'_delta hr1 c d t 1) (sliceLast P 0 0) := by
    have := hP00_H0.sub_left ((Commute.one_left _).smul_left (t : ℂ))
    rwa [add_sub_cancel_right] at this
  have hP11_H : Commute (H'_delta hr1 c d t (-1)) (sliceLast P 1 1) := by
    have := hP11_H1.add_left ((Commute.one_left _).smul_left (t : ℂ))
    rwa [sub_add_cancel] at this
  -- Z_0 acts on site 0 < Fin.last r, so it commutes with every sliceLast block!
  have hZ_slices (a b : Fin 2) : Commute (Op.site Pauli.Z.matrix ⟨0, hr1⟩) (sliceLast P a b) := by
    have hZ_eq : Op.site Pauli.Z.matrix (⟨0, by omega⟩ : Fin (r + 1)) =
        kronLast (Op.site Pauli.Z.matrix ⟨0, hr1⟩) 1 := by
      have hidx : (⟨0, by omega⟩ : Fin (r + 1)) = (⟨0, hr1⟩ : Fin r).castSucc := Fin.ext rfl
      rw [hidx, site_castSucc_eq_kronLast]
    rw [hZ_eq] at hZ
    have e := congrArg (fun X => sliceLast X a b) hZ.eq
    let ev : (Fin (r + 1) → Fin 2) ≃ (Fin r → Fin 2) × Fin 2 :=
      { toFun := fun x => (Fin.init x, x (Fin.last r))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun x => Fin.snoc_init_self x
        right_inv := fun p => Prod.ext (by simp) (by simp) }
    rw [Commute, SemiconjBy]; ext x y
    have hxy := congrFun (congrFun e x) y
    simp only [sliceLast, Matrix.mul_apply] at hxy ⊢
    rw [Fintype.sum_equiv ev _ (fun p => kronLast (Op.site Pauli.Z.matrix ⟨0, hr1⟩) 1 (Fin.snoc x a) (Fin.snoc p.1 p.2) *
        P (Fin.snoc p.1 p.2) (Fin.snoc y b)) (fun z => by simp [ev, Fin.snoc_init_self])] at hxy
    rw [Fintype.sum_equiv ev _ (fun p => P (Fin.snoc x a) (Fin.snoc p.1 p.2) *
        kronLast (Op.site Pauli.Z.matrix ⟨0, hr1⟩) 1 (Fin.snoc p.1 p.2) (Fin.snoc y b))
      (fun z => by simp [ev, Fin.snoc_init_self])] at hxy
    simp only [Fintype.sum_prod_type_right, Fin.sum_univ_two, kronLast, Fin.init_snoc] at hxy
    rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
      simpa [Matrix.one_apply] using hxy
  -- Kill off-diagonal blocks E01 = sliceLast P 0 1 and E10 = sliceLast P 1 0!
  have ht1_herm : ((t : ℂ) • (1 : Op (Fin 2) (Fin r))).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext x y; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  have hH0_herm : H₀.IsHermitian := Matrix.IsHermitian.add (H'_delta_isHermitian hr1 c d t 1) ht1_herm
  have hH1_herm : H₁.IsHermitian := Matrix.IsHermitian.sub (H'_delta_isHermitian hr1 c d t (-1)) ht1_herm
  have hZ0_herm : (Op.site Pauli.Z.matrix (⟨0, hr1⟩ : Fin r)).IsHermitian :=
    site_isHermitian (by rw [Matrix.IsHermitian]; ext i j; fin_cases i <;> fin_cases j <;> simp [Pauli.matrix]) _
  have hcomm_conj_pair (A B X : Op (Fin 2) (Fin r)) (hA : A.IsHermitian) (hB : B.IsHermitian)
      (hAB : A * X = X * B) : Commute A (X * Xᴴ) ∧ Commute B (Xᴴ * X) := by
    have hABstar : Xᴴ * A = B * Xᴴ := by
      have := congrArg Matrix.conjTranspose hAB
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hB.eq] at this
    constructor
    · rw [Commute, SemiconjBy, ← Matrix.mul_assoc, hAB, Matrix.mul_assoc, ← hABstar, ← Matrix.mul_assoc]
    · rw [Commute, SemiconjBy, ← Matrix.mul_assoc, ← hABstar, Matrix.mul_assoc, hAB, ← Matrix.mul_assoc]
  have htc : t + 1 * c ≠ 0 ∨ t + (-1) * c ≠ 0 := by
    by_contra h; push Not at h; exact ht (by linarith)
  have hP01_zero : sliceLast P 0 1 = 0 := by
    let E := sliceLast P 0 1
    have ⟨hEEstar_H0, hEstarE_H1⟩ := hcomm_conj_pair H₀ H₁ E hH0_herm hH1_herm hE01
    have hEEstar_H : Commute (H'_delta hr1 c d t 1) (E * Eᴴ) := by
      have := hEEstar_H0.sub_left ((Commute.one_left _).smul_left (t : ℂ)); rwa [add_sub_cancel_right] at this
    have hEstarE_H : Commute (H'_delta hr1 c d t (-1)) (Eᴴ * E) := by
      have := hEstarE_H1.add_left ((Commute.one_left _).smul_left (t : ℂ)); rwa [sub_add_cancel] at this
    have ⟨hEEstar_Z, hEstarE_Z⟩ := hcomm_conj_pair _ _ E hZ0_herm hZ0_herm (hZ_slices 0 1).eq
    have hsc : (∃ α : ℂ, E * Eᴴ = α • 1) ∨ (∃ α : ℂ, Eᴴ * E = α • 1) := by
      rcases htc with h1 | h2
      · exact Or.inl ((commutant_H'_delta_Z0 hr1 unit hd ht (by norm_num) (E * Eᴴ) hEEstar_H hEEstar_Z).1 h1)
      · exact Or.inr ((commutant_H'_delta_Z0 hr1 unit hd ht (by norm_num) (Eᴴ * E) hEstarE_H hEstarE_Z).1 h2)
    exact intertwine_eq_zero ht (H'_delta_trace hr1 c d t 1) (H'_delta_trace hr1 c d t (-1)) hE01 hsc
  have hP10_zero : sliceLast P 1 0 = 0 := by
    let E := sliceLast P 1 0
    have ⟨hEEstar_H1, hEstarE_H0⟩ := hcomm_conj_pair H₁ H₀ E hH1_herm hH0_herm hE10
    have hEEstar_H : Commute (H'_delta hr1 c d t (-1)) (E * Eᴴ) := by
      have := hEEstar_H1.add_left ((Commute.one_left _).smul_left (t : ℂ)); rwa [sub_add_cancel] at this
    have hEstarE_H : Commute (H'_delta hr1 c d t 1) (Eᴴ * E) := by
      have := hEstarE_H0.sub_left ((Commute.one_left _).smul_left (t : ℂ)); rwa [add_sub_cancel_right] at this
    have ⟨hEEstar_Z, hEstarE_Z⟩ := hcomm_conj_pair _ _ E hZ0_herm hZ0_herm (hZ_slices 1 0).eq
    have hsc : (∃ α : ℂ, E * Eᴴ = α • 1) ∨ (∃ α : ℂ, Eᴴ * E = α • 1) := by
      rcases htc with h1 | h2
      · exact Or.inr ((commutant_H'_delta_Z0 hr1 unit hd ht (by norm_num) (Eᴴ * E) hEstarE_H hEstarE_Z).1 h1)
      · exact Or.inl ((commutant_H'_delta_Z0 hr1 unit hd ht (by norm_num) (E * Eᴴ) hEEstar_H hEEstar_Z).1 h2)
    have hE10' : (H'_delta hr1 c d t (-1) + ((-t : ℝ) : ℂ) • 1) * E = E * (H'_delta hr1 c d t 1 - ((-t : ℝ) : ℂ) • 1) := by
      simpa [H₁, H₀, sub_eq_add_neg] using hE10
    exact intertwine_eq_zero (neg_ne_zero.mpr ht) (H'_delta_trace hr1 c d t (-1)) (H'_delta_trace hr1 c d t 1) hE10' hsc
  -- Classify diagonal blocks P00, P11 into span{1, W2_tail r}
  obtain ⟨α₀, β₀, hP00_eq⟩ := (commutant_H'_delta_Z0 hr1 unit hd ht (by norm_num) _ hP00_H (hZ_slices 0 0)).2
  obtain ⟨α₁, β₁, hP11_eq⟩ := (commutant_H'_delta_Z0 hr1 unit hd ht (by norm_num) _ hP11_H (hZ_slices 1 1)).2
  -- Reconstruct P as a linear combination of matrices supported on the last 3 sites {r-2, r-1, r}!
  let E00 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let E11 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
  have hP_recon : P = α₀ • kronLast 1 E00 + α₁ • kronLast 1 E11 +
      β₀ • kronLast (W2_tail hr1 c d 1) E00 + β₁ • kronLast (W2_tail hr1 c d (-1)) E11 := by
    ext x y
    have hxy_s : P x y = sliceLast P (x (Fin.last r)) (y (Fin.last r)) (Fin.init x) (Fin.init y) := by
      simp [sliceLast, Fin.snoc_init_self]
    rw [hxy_s]
    rcases fin2_cases (x (Fin.last r)) with hx | hx <;> rcases fin2_cases (y (Fin.last r)) with hy | hy
    · simp [kronLast, hx, hy, hP00_eq, E00, E11]
    · simp [kronLast, hx, hy, hP01_zero, E00, E11]
    · simp [kronLast, hx, hy, hP10_zero, E00, E11]
    · simp [kronLast, hx, hy, hP11_eq, E00, E11]
  -- Show kronLast 1 B and kronLast (W2_tail r) B lie in rangeLE .openFree (r + 1) 3
  have hmem_last1 (B : Matrix (Fin 2) (Fin 2) ℂ) :
      kronLast (1 : Op (Fin 2) (Fin r)) B ∈ Chain.rangeLE (Fin 2) .openFree (r + 1) 3 := by
    have heq : kronLast (1 : Op (Fin 2) (Fin r)) B =
        Op.embed (Chain.shift (Fin.last r) (by omega : 1 ≤ r + 1)) (Op.site B (0 : Fin 1)) := by
      ext x y
      simp only [kronLast, Op.embed_apply, Op.site, Op.tensor_apply, Fin.prod_univ_one,
        Function.update_self, Function.comp_def]
      have hsh0 : Chain.shift (Fin.last r) (by omega : 1 ≤ r + 1) 0 = Fin.last r := by
        ext; simp [Chain.shift, Chain.offset, Nat.mod_eq_of_lt (Nat.lt_succ_self r)]
      rw [hsh0]
      by_cases hi : Fin.init x = Fin.init y
      · have hcond : ∀ i : Fin (r + 1), (∀ a : Fin 1, Chain.shift (Fin.last r) (by omega : 1 ≤ r + 1) a ≠ i) → x i = y i := by
          intro i hmiss
          have hne : i ≠ Fin.last r := fun h => hmiss 0 (hsh0.trans h.symm)
          have hlt : i.val < r := by have := i.isLt; have : i.val ≠ r := fun hv => hne (Fin.ext hv); omega
          have := congrFun hi ⟨i.val, hlt⟩
          simpa [Fin.init] using this
        rw [ite_eq_left hcond, hi, Matrix.one_apply_eq, one_mul]
      · have hcond : ¬ ∀ i : Fin (r + 1), (∀ a : Fin 1, Chain.shift (Fin.last r) (by omega : 1 ≤ r + 1) a ≠ i) → x i = y i := by
          intro hall; apply hi; funext j
          exact hall j.castSucc fun a ha => by
            have := congrArg Fin.val (ha.symm.trans (by fin_cases a; exact hsh0))
            simp at this; omega
        rw [ite_eq_right hcond, Matrix.one_apply_ne hi, zero_mul]
    rw [heq]
    exact Chain.embed_shift_mem_rangeLE (by omega) (by omega) (by simp [Boundary.starts]) _
  have hmem_W2 (δ : ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
      kronLast (W2_tail hr1 c d δ) B ∈ Chain.rangeLE (Fin 2) .openFree (r + 1) 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    let s3 : Fin (k + 3) := ⟨k, by omega⟩
    have hs3 : 3 ≤ k + 3 := by omega
    have hsh (a : Fin 3) : Chain.shift s3 hs3 a = ⟨k + a.val, by omega⟩ := by
      ext; simp [Chain.shift, Chain.offset, s3, Nat.mod_eq_of_lt (by omega : k + a.val < k + 3)]
    let loc : Op (Fin 2) (Fin 3) :=
      (c : ℂ) • (Op.site Pauli.Z.matrix 1 * Op.site B 2) +
      ((δ * d : ℝ) : ℂ) • (Op.site Pauli.Z.matrix 0 * Op.site Pauli.X.matrix 1 * Op.site B 2)
    have heq : kronLast (W2_tail hr1 c d δ) B = Op.embed (Chain.shift s3 hs3) loc := by
      -- Prove via PauliWord/site decomposition: both sides agree entrywise!
      ext x y
      simp only [kronLast, W2_tail, loc, Op.embed_apply, Matrix.add_apply, Matrix.smul_apply,
        Function.comp_def, smul_eq_mul]
      have hz_mul {m' : ℕ} (i : Fin m') (M : Op (Fin 2) (Fin m')) (u v : Fin m' → Fin 2) :
          (Op.site Pauli.Z.matrix i * M) u v = (if u i = 0 then (1 : ℂ) else -1) * M u v := by
        have hz : Op.site Pauli.Z.matrix i =
            Matrix.diagonal (fun z : Fin m' → Fin 2 => if z i = 0 then (1 : ℂ) else -1) := by
          ext p q; rw [site_Z_apply, Matrix.diagonal_apply]
        rw [hz, Matrix.diagonal_mul]
      have hmul_B (M : Op (Fin 2) (Fin 3)) (hM2 : ∀ u v, M u v ≠ 0 → u 2 = v 2) (u v : Fin 3 → Fin 2) :
          (M * Op.site B (2 : Fin 3)) u v = M u (Function.update v 2 (u 2)) * B (u 2) (v 2) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update v 2 (u 2))]
        · congr 1
          simp only [Op.site, Op.tensor_apply]
          rw [Finset.prod_eq_single (2 : Fin 3)]
          · simp [Function.update_self]
          · intro j _ hj; simp [Function.update_of_ne hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro z _ hz
          by_cases h01 : ∀ j : Fin 3, j ≠ 2 → z j = v j
          · by_cases h2z : z 2 = u 2
            · exfalso; apply hz; funext j
              by_cases hj : j = 2
              · subst hj; simp [h2z]
              · simp [Function.update_of_ne hj, h01 j hj]
            · have hMz : M u z = 0 := by by_contra hne; exact h2z (hM2 u z hne).symm
              rw [hMz, zero_mul]
          · push Not at h01
            obtain ⟨j, hj2, hjne⟩ := h01
            have hBz : Op.site B (2 : Fin 3) z v = 0 := by
              simp only [Op.site, Op.tensor_apply]
              refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
              rw [Function.update_of_ne hj2, Matrix.one_apply_ne hjne]
            rw [hBz, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hZ1_2 : ∀ u v : Fin 3 → Fin 2, Op.site Pauli.Z.matrix (1 : Fin 3) u v ≠ 0 → u 2 = v 2 := by
        intro u v h; rw [site_Z_apply] at h
        have huv : u = v := by by_contra hne; simp [hne] at h
        rw [huv]
      have hZX_2 : ∀ u v : Fin 3 → Fin 2,
          (Op.site Pauli.Z.matrix (0 : Fin 3) * Op.site Pauli.X.matrix (1 : Fin 3)) u v ≠ 0 → u 2 = v 2 := by
        intro u v h; rw [hz_mul, site_X_apply] at h
        by_contra hne
        have : ¬ ((∀ j : Fin 3, j ≠ 1 → u j = v j) ∧ u 1 ≠ v 1) := fun ha => hne (ha.1 2 (by decide))
        simp [this] at h
      rw [hz_mul, site_Z_apply, site_X_apply, hmul_B _ hZ1_2, hmul_B _ hZX_2,
        hz_mul, site_Z_apply, site_X_apply]
      by_cases hout : ∀ i : Fin (k + 3), (∀ a : Fin 3, Chain.shift s3 hs3 a ≠ i) → x i = y i
      · rw [ite_eq_left hout]
        have hout_lt : ∀ j : Fin (k + 2), j.val < k → Fin.init x j = Fin.init y j := fun j hj => by
          have := hout j.castSucc fun a ha => by
            have := congrArg Fin.val (ha.symm.trans (hsh a)); simp at this; omega
          simpa [Fin.init] using this
        have hcomp (a : Fin 3) : (x ∘ Chain.shift s3 hs3) a = x ⟨k + a.val, by omega⟩ := by
          simp [hsh a]
        have hcomp_y (a : Fin 3) : (y ∘ Chain.shift s3 hs3) a = y ⟨k + a.val, by omega⟩ := by
          simp [hsh a]
        have hlast_x : (x ∘ Chain.shift s3 hs3) 2 = x (Fin.last (k + 2)) := by
          rw [hcomp 2]; rfl
        have hlast_y : (y ∘ Chain.shift s3 hs3) 2 = y (Fin.last (k + 2)) := by
          rw [hcomp_y 2]; rfl
        have hcomp0 : (x ∘ Chain.shift s3 hs3) 0 = Fin.init x ⟨k, by omega⟩ := by rw [hcomp 0]; rfl
        have hcomp1 : (x ∘ Chain.shift s3 hs3) 1 = Fin.init x ⟨k + 1, by omega⟩ := by rw [hcomp 1]; rfl
        have hcomp0y : (y ∘ Chain.shift s3 hs3) 0 = Fin.init y ⟨k, by omega⟩ := by rw [hcomp_y 0]; rfl
        have hcomp1y : (y ∘ Chain.shift s3 hs3) 1 = Fin.init y ⟨k + 1, by omega⟩ := by rw [hcomp_y 1]; rfl
        have hiff1 : (Fin.init x = Fin.init y) ↔
            ((x ∘ Chain.shift s3 hs3) = Function.update (y ∘ Chain.shift s3 hs3) 2 ((x ∘ Chain.shift s3 hs3) 2)) := by
          constructor
          · intro hi; funext a; fin_cases a
            · change (x ∘ Chain.shift s3 hs3) 0 = Function.update (y ∘ Chain.shift s3 hs3) 2 ((x ∘ Chain.shift s3 hs3) 2) 0
              rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), hcomp0, hcomp0y, hi]
            · change (x ∘ Chain.shift s3 hs3) 1 = Function.update (y ∘ Chain.shift s3 hs3) 2 ((x ∘ Chain.shift s3 hs3) 2) 1
              rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), hcomp1, hcomp1y, hi]
            · change (x ∘ Chain.shift s3 hs3) 2 = Function.update (y ∘ Chain.shift s3 hs3) 2 ((x ∘ Chain.shift s3 hs3) 2) 2
              rw [Function.update_self]
          · intro hu; funext j
            by_cases hj : j.val < k
            · exact hout_lt j hj
            · by_cases hjk : j.val = k
              · rw [show j = ⟨k, by omega⟩ from Fin.ext hjk]
                have e0 := congrFun hu 0
                rwa [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), hcomp0, hcomp0y] at e0
              · have hjlt := j.isLt
                rw [show j = ⟨k + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
                have e1 := congrFun hu 1
                rwa [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), hcomp1, hcomp1y] at e1
        have hiff2 : ((∀ j : Fin (k + 2), j ≠ ⟨k + 1, by omega⟩ → Fin.init x j = Fin.init y j) ∧
              Fin.init x ⟨k + 1, by omega⟩ ≠ Fin.init y ⟨k + 1, by omega⟩) ↔
            ((∀ a : Fin 3, a ≠ 1 → (x ∘ Chain.shift s3 hs3) a =
              Function.update (y ∘ Chain.shift s3 hs3) 2 ((x ∘ Chain.shift s3 hs3) 2) a) ∧
              (x ∘ Chain.shift s3 hs3) 1 ≠
              Function.update (y ∘ Chain.shift s3 hs3) 2 ((x ∘ Chain.shift s3 hs3) 2) 1) := by
          constructor
          · rintro ⟨hall, hne⟩
            refine ⟨fun a ha => ?_, ?_⟩
            · fin_cases a
              · change (x ∘ Chain.shift s3 hs3) 0 = Function.update (y ∘ Chain.shift s3 hs3) 2 ((x ∘ Chain.shift s3 hs3) 2) 0
                rw [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), hcomp0, hcomp0y]
                exact hall ⟨k, by omega⟩ (by intro h; have := congrArg Fin.val h; simp at this)
              · exact (ha rfl).elim
              · change (x ∘ Chain.shift s3 hs3) 2 = Function.update (y ∘ Chain.shift s3 hs3) 2 ((x ∘ Chain.shift s3 hs3) 2) 2
                rw [Function.update_self]
            · rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), hcomp1, hcomp1y]; exact hne
          · rintro ⟨hall, hne⟩
            refine ⟨fun j hj => ?_, ?_⟩
            · by_cases hlt : j.val < k
              · exact hout_lt j hlt
              · have hjlt := j.isLt
                have hne1 : j.val ≠ k + 1 := fun h => hj (Fin.ext h)
                rw [show j = ⟨k, by omega⟩ from Fin.ext (by dsimp; omega)]
                have e0 := hall 0 (by decide)
                rwa [Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), hcomp0, hcomp0y] at e0
            · rwa [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), hcomp1, hcomp1y] at hne
        change ((c : ℂ) * (if Fin.init x = Fin.init y then if Fin.init x ⟨k + 1, by omega⟩ = 0 then 1 else -1 else 0) +
          ((δ * d : ℝ) : ℂ) * ((if Fin.init x ⟨k, by omega⟩ = 0 then 1 else -1) *
            (if (∀ j : Fin (k + 2), j ≠ ⟨k + 1, by omega⟩ → Fin.init x j = Fin.init y j) ∧
              Fin.init x ⟨k + 1, by omega⟩ ≠ Fin.init y ⟨k + 1, by omega⟩ then 1 else 0))) * B (x (Fin.last (k + 2))) (y (Fin.last (k + 2))) =
          (c : ℂ) * ((if (x ∘ Chain.shift s3 hs3) = Function.update (y ∘ Chain.shift s3 hs3) 2 ((x ∘ Chain.shift s3 hs3) 2) then
            if (x ∘ Chain.shift s3 hs3) 1 = 0 then 1 else -1 else 0) * B ((x ∘ Chain.shift s3 hs3) 2) ((y ∘ Chain.shift s3 hs3) 2)) +
          ((δ * d : ℝ) : ℂ) * (((if (x ∘ Chain.shift s3 hs3) 0 = 0 then 1 else -1) *
            (if (∀ a : Fin 3, a ≠ 1 → (x ∘ Chain.shift s3 hs3) a = Function.update (y ∘ Chain.shift s3 hs3) 2 ((x ∘ Chain.shift s3 hs3) 2) a) ∧
              (x ∘ Chain.shift s3 hs3) 1 ≠ Function.update (y ∘ Chain.shift s3 hs3) 2 ((x ∘ Chain.shift s3 hs3) 2) 1 then 1 else 0)) *
            B ((x ∘ Chain.shift s3 hs3) 2) ((y ∘ Chain.shift s3 hs3) 2))
        simp only [hiff1, hiff2, hcomp0, hcomp1, hlast_x, hlast_y]; ring
      · rw [ite_eq_right hout]
        push Not at hout
        obtain ⟨i, hmiss, hine⟩ := hout
        have hilt : i.val < k := by
          by_contra hge
          have : i.val - k < 3 := by have := i.isLt; omega
          exact hmiss ⟨i.val - k, this⟩ (by rw [hsh]; ext; simp; omega)
        have hcast : (⟨i.val, by omega⟩ : Fin (k + 2)).castSucc = i := Fin.ext rfl
        have hne_init : Fin.init x ≠ Fin.init y := fun h =>
          hine (by have := congrFun h ⟨i.val, by omega⟩; simpa [Fin.init, hcast] using this)
        have hnot_all : ¬ ((∀ j : Fin (k + 2), j ≠ ⟨k + 1, by omega⟩ → Fin.init x j = Fin.init y j) ∧
            Fin.init x ⟨k + 1, by omega⟩ ≠ Fin.init y ⟨k + 1, by omega⟩) :=
          fun h => hine (by
            have := h.1 ⟨i.val, by omega⟩ (by intro he; have := congrArg Fin.val he; simp at this; omega)
            simpa [Fin.init, hcast] using this)
        rw [ite_eq_right hne_init, ite_eq_right hnot_all]; ring
    rw [heq]
    exact Chain.embed_shift_mem_rangeLE hs3 le_rfl (by simp [Boundary.starts, s3]) loc
  rw [hP_recon]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (hmem_last1 E00))
    (Submodule.smul_mem _ _ (hmem_last1 E11)))
    (Submodule.smul_mem _ _ (hmem_W2 1 E00)))
    (Submodule.smul_mem _ _ (hmem_W2 (-1) E11))

/-! ### Section 7: Central-cut splitting, open reflection, and main hierarchy refutation -/

/-- Unified finite-segment commutant theorem (combining Cases 1, 2, 3):
when `m ≥ 3`, `c^2 + d^2 = 1`, `d ≠ 0`, and `s ≠ 0 ∨ t ≠ 0`, every operator `P`
commuting with `H_open(m, c, d, s, t, g)` and `Z_0` lies in `rangeLE .openFree m 3`. -/
private lemma commutant_Z0_range3 {m : ℕ} (hm : 3 ≤ m) {c d s t g : ℝ}
    (unit : c ^ 2 + d ^ 2 = 1) (hd : d ≠ 0) (hfield : s ≠ 0 ∨ t ≠ 0)
    (P : Op (Fin 2) (Fin m))
    (hH : Commute (hamiltonian .openFree (canonical c d s t g) m) P)
    (hZ : Commute (Op.site Pauli.Z.matrix ⟨0, by omega⟩) P) :
    P ∈ Chain.rangeLE (Fin 2) .openFree m 3 := by
  by_cases hs : s ≠ 0
  · obtain ⟨α, rfl⟩ := commutant_Z0_scalar_of_s_ne_zero (by omega) c d s t g hd hs P hH hZ
    exact Submodule.smul_mem _ α Chain.one_mem_rangeLE
  · push Not at hs; subst hs
    have ht : t ≠ 0 := hfield.resolve_left (by simp)
    by_cases hg : g ≠ 0
    · obtain ⟨α, rfl⟩ := commutant_Z0_scalar_of_g_ne_zero (by omega) unit hd ht hg P hH hZ
      exact Submodule.smul_mem _ α Chain.one_mem_rangeLE
    · push Not at hg; subst hg
      exact commutant_Z0_range3_of_s_g_zero hm unit hd ht P hH hZ

/-! Embedding helpers for splitting an open chain at an interior cut site `M_mid`. -/

private lemma embed_site {m N : ℕ} (e : Fin m ↪ Fin N) (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin m) :
    Op.embed e (Op.site A i) = Op.site A (e i) := by
  ext x y
  simp only [Op.embed_apply, Op.site, Op.tensor_apply, Function.comp_def]
  by_cases hout : ∀ k : Fin N, (∀ a : Fin m, e a ≠ k) → x k = y k
  · rw [ite_eq_left hout]
    refine Fintype.prod_of_injective e e.injective
      (fun a : Fin m => Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) i A a (x (e a)) (y (e a)))
      (fun k : Fin N => Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (e i) A k (x k) (y k))
      (fun k hk => ?_) (fun a => ?_)
    · have hne : k ≠ e i := fun h => hk ⟨i, h.symm⟩
      rw [Function.update_of_ne hne, hout k (fun a ha => hk ⟨a, ha⟩), Matrix.one_apply_eq]
    · by_cases hai : a = i
      · subst hai; simp [Function.update_self]
      · simp [Function.update_of_ne hai, Function.update_of_ne (fun h => hai (e.injective h))]
  · rw [ite_eq_right hout]
    push Not at hout
    obtain ⟨k, hmiss, hne⟩ := hout
    have hki : k ≠ e i := fun h => hmiss i h.symm
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [Function.update_of_ne hki, Matrix.one_apply_ne hne]

private lemma embed_mul_clean {m N : ℕ} (e : Fin m ↪ Fin N) (A B : Op (Fin 2) (Fin m)) :
    Op.embed e (A * B) = Op.embed e A * Op.embed e B := by
  classical
  ext x y
  simp only [Op.embed_apply, Matrix.mul_apply, Function.comp_def]
  by_cases hout : ∀ k : Fin N, (∀ a : Fin m, e a ≠ k) → x k = y k
  · rw [ite_eq_left hout]
    let f : (Fin m → Fin 2) → (Fin N → Fin 2) := fun u k =>
      if h : ∃ a : Fin m, e a = k then u h.choose else x k
    have hf_comp (u : Fin m → Fin 2) : f u ∘ e = u := funext fun a => by
      have hex : ∃ b : Fin m, e b = e a := ⟨a, rfl⟩
      have heq : hex.choose = a := e.injective hex.choose_spec
      simp [f]
    have hf_out_x (u : Fin m → Fin 2) : ∀ k : Fin N, (∀ a : Fin m, e a ≠ k) → x k = f u k := by
      intro k hk; have hno : ¬ ∃ a : Fin m, e a = k := fun ⟨a, ha⟩ => hk a ha
      simp [f, hno]
    have hf_out_y (u : Fin m → Fin 2) : ∀ k : Fin N, (∀ a : Fin m, e a ≠ k) → f u k = y k := by
      intro k hk; rw [← hf_out_x u k hk, hout k hk]
    have hsum_img : (∑ z : Fin N → Fin 2,
        (if ∀ k, (∀ a, e a ≠ k) → x k = z k then A (x ∘ e) (z ∘ e) else 0) *
        (if ∀ k, (∀ a, e a ≠ k) → z k = y k then B (z ∘ e) (y ∘ e) else 0)) =
        ∑ u : Fin m → Fin 2, A (x ∘ e) u * B u (y ∘ e) := by
      rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun u₁ _ u₂ _ h => funext fun a => by
          have := congrFun h (e a); have hex : ∃ b : Fin m, e b = e a := ⟨a, rfl⟩
          have heq : hex.choose = a := e.injective hex.choose_spec
          simpa [f, hex, heq] using this)]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [ite_eq_left (hf_out_x u), ite_eq_left (hf_out_y u), hf_comp]
      · intro z _ hz
        by_cases h1 : ∀ k, (∀ a, e a ≠ k) → x k = z k
        · exfalso; apply hz; refine Finset.mem_image.mpr ⟨z ∘ e, Finset.mem_univ _, ?_⟩
          funext k
          by_cases hk : ∃ a : Fin m, e a = k
          · simp only [f, hk, dite_true, Function.comp_def, hk.choose_spec]
          · simp only [f, hk, dite_false]
            exact h1 k (fun a ha => hk ⟨a, ha⟩)
        · rw [ite_eq_right h1, zero_mul]
    exact hsum_img.symm
  · rw [ite_eq_right hout]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ k : Fin N, (∀ a : Fin m, e a ≠ k) → x k = z k
    · have h2 : ¬ ∀ k : Fin N, (∀ a : Fin m, e a ≠ k) → z k = y k := fun h =>
        hout fun k hk => (h1 k hk).trans (h k hk)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private lemma embed_disjoint_comm {m₁ m₂ N : ℕ} (e₁ : Fin m₁ ↪ Fin N) (e₂ : Fin m₂ ↪ Fin N)
    (hdisj : ∀ a b, e₁ a ≠ e₂ b) (A : Op (Fin 2) (Fin m₁)) (B : Op (Fin 2) (Fin m₂)) :
    Commute (Op.embed e₁ A) (Op.embed e₂ B) := by
  classical
  have hAB : ∀ x y : Fin N → Fin 2, (Op.embed e₁ A * Op.embed e₂ B) x y =
      if ∀ k, (∀ a, e₁ a ≠ k) → (∀ b, e₂ b ≠ k) → x k = y k then
        A (x ∘ e₁) (y ∘ e₁) * B (x ∘ e₂) (y ∘ e₂) else 0 := by
    intro x y
    simp only [Matrix.mul_apply, Op.embed_apply]
    by_cases hout : ∀ k, (∀ a, e₁ a ≠ k) → (∀ b, e₂ b ≠ k) → x k = y k
    · rw [ite_eq_left hout]
      let z0 : Fin N → Fin 2 := fun k => if ∃ a : Fin m₁, e₁ a = k then y k else x k
      rw [Finset.sum_eq_single z0]
      · have h1 : ∀ k, (∀ a, e₁ a ≠ k) → x k = z0 k := fun k hk => by
          have hno : ¬ ∃ a, e₁ a = k := fun ⟨a, ha⟩ => hk a ha; simp [z0, hno]
        have h2 : ∀ k, (∀ b, e₂ b ≠ k) → z0 k = y k := fun k hk => by
          by_cases h : ∃ a, e₁ a = k
          · simp [z0, h]
          · simp only [z0, h, ite_false]; exact hout k (fun a ha => h ⟨a, ha⟩) hk
        have hz1 : z0 ∘ e₁ = y ∘ e₁ := funext fun a => by
          have hex : ∃ b, e₁ b = e₁ a := ⟨a, rfl⟩; simp [z0]
        have hz2 : z0 ∘ e₂ = x ∘ e₂ := funext fun b => by
          have hno : ¬ ∃ a, e₁ a = e₂ b := fun ⟨a, ha⟩ => hdisj a b ha; simp [z0, hno]
        rw [ite_eq_left h1, ite_eq_left h2, hz1, hz2]
      · intro z _ hz
        by_cases h1 : ∀ k, (∀ a, e₁ a ≠ k) → x k = z k
        · by_cases h2 : ∀ k, (∀ b, e₂ b ≠ k) → z k = y k
          · exfalso; apply hz; funext k
            by_cases h : ∃ a, e₁ a = k
            · obtain ⟨a, rfl⟩ := h
              simp only [z0, show ∃ a', e₁ a' = e₁ a from ⟨a, rfl⟩, ite_true]
              exact h2 (e₁ a) (fun b hb => hdisj a b hb.symm)
            · simp only [z0, h, ite_false]
              exact (h1 k (fun a ha => h ⟨a, ha⟩)).symm
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hout]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h1 : ∀ k, (∀ a, e₁ a ≠ k) → x k = z k
      · have h2 : ¬ ∀ k, (∀ b, e₂ b ≠ k) → z k = y k := fun h =>
          hout fun k hk1 hk2 => (h1 k hk1).trans (h k hk2)
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  have hBA : ∀ x y : Fin N → Fin 2, (Op.embed e₂ B * Op.embed e₁ A) x y =
      if ∀ k, (∀ a, e₁ a ≠ k) → (∀ b, e₂ b ≠ k) → x k = y k then
        B (x ∘ e₂) (y ∘ e₂) * A (x ∘ e₁) (y ∘ e₁) else 0 := by
    intro x y
    simp only [Matrix.mul_apply, Op.embed_apply]
    by_cases hout : ∀ k, (∀ a, e₁ a ≠ k) → (∀ b, e₂ b ≠ k) → x k = y k
    · rw [ite_eq_left hout]
      let z0 : Fin N → Fin 2 := fun k => if ∃ b : Fin m₂, e₂ b = k then y k else x k
      rw [Finset.sum_eq_single z0]
      · have h2 : ∀ k, (∀ b, e₂ b ≠ k) → x k = z0 k := fun k hk => by
          have hno : ¬ ∃ b, e₂ b = k := fun ⟨b, hb⟩ => hk b hb; simp [z0, hno]
        have h1 : ∀ k, (∀ a, e₁ a ≠ k) → z0 k = y k := fun k hk => by
          by_cases h : ∃ b, e₂ b = k
          · simp [z0, h]
          · simp only [z0, h, ite_false]; exact hout k hk (fun b hb => h ⟨b, hb⟩)
        have hz2 : z0 ∘ e₂ = y ∘ e₂ := funext fun b => by
          have hex : ∃ b', e₂ b' = e₂ b := ⟨b, rfl⟩; simp [z0]
        have hz1 : z0 ∘ e₁ = x ∘ e₁ := funext fun a => by
          have hno : ¬ ∃ b, e₂ b = e₁ a := fun ⟨b, hb⟩ => hdisj a b hb.symm; simp [z0, hno]
        rw [ite_eq_left h2, ite_eq_left h1, hz1, hz2]
      · intro z _ hz
        by_cases h2 : ∀ k, (∀ b, e₂ b ≠ k) → x k = z k
        · by_cases h1 : ∀ k, (∀ a, e₁ a ≠ k) → z k = y k
          · exfalso; apply hz; funext k
            by_cases h : ∃ b, e₂ b = k
            · obtain ⟨b, rfl⟩ := h
              simp only [z0, show ∃ b', e₂ b' = e₂ b from ⟨b, rfl⟩, ite_true]
              exact h1 (e₂ b) (fun a ha => hdisj a b ha)
            · simp only [z0, h, ite_false]
              exact (h2 k (fun b hb => h ⟨b, hb⟩)).symm
          · rw [ite_eq_right h1, mul_zero]
        · rw [ite_eq_right h2, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hout]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h2 : ∀ k, (∀ b, e₂ b ≠ k) → x k = z k
      · have h1 : ¬ ∀ k, (∀ a, e₁ a ≠ k) → z k = y k := fun h =>
          hout fun k hk1 hk2 => (h2 k hk2).trans (h k hk1)
        rw [ite_eq_right h1, mul_zero]
      · rw [ite_eq_right h2, zero_mul]
  rw [Commute, SemiconjBy]; ext x y; rw [hAB, hBA]; split_ifs <;> ring

private lemma site_eq_embed_one {N : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin N) :
    Op.site A i = Op.embed (⟨fun _ : Fin 1 => i, fun a b _ => Subsingleton.elim a b⟩ : Fin 1 ↪ Fin N)
      (Op.site A (0 : Fin 1)) := by
  rw [embed_site]; rfl

private lemma embed_bond_canonical {N : ℕ} (hN2 : 2 ≤ N) (c d s t g : ℝ) (j : Fin N) (hj : j.val + 2 ≤ N) :
    Op.embed (Chain.shift j hN2) (bondDensity (canonical c d s t g)) =
      Op.site (LMat c d) j * Op.site Pauli.Z.matrix ⟨j.val + 1, by omega⟩ := by
  have hbd : bondDensity (canonical c d s t g) =
      (d : ℂ) • PauliWord.matrix (![Pauli.X, Pauli.Z] : PauliWord 2) +
      (c : ℂ) • PauliWord.matrix (![Pauli.Z, Pauli.Z] : PauliWord 2) := by
    simp [bondDensity, canonical, axis, Fin.sum_univ_three, PauliWord.matrix]
  have hpair (a : Pauli) : Op.embed (Chain.shift j hN2) (PauliWord.matrix (![a, Pauli.Z] : PauliWord 2)) =
      Op.site a.matrix j * Op.site Pauli.Z.matrix ⟨j.val + 1, by omega⟩ := by
    have hsh0 : Chain.shift j hN2 0 = j := by ext; simp [Chain.shift, Chain.offset, Nat.mod_eq_of_lt j.isLt]
    have hsh1 : Chain.shift j hN2 1 = ⟨j.val + 1, by omega⟩ := by
      ext; simp [Chain.shift, Chain.offset, Nat.mod_eq_of_lt (by omega : j.val + 1 < N)]
    have hz : Op.site Pauli.Z.matrix (⟨j.val + 1, by omega⟩ : Fin N) =
        Matrix.diagonal (fun z : Fin N → Fin 2 => if z ⟨j.val + 1, by omega⟩ = 0 then (1 : ℂ) else -1) := by
      ext p q; rw [site_Z_apply, Matrix.diagonal_apply]
    ext x y
    rw [hz, Matrix.mul_diagonal]
    simp only [Op.embed_apply, PauliWord.matrix, PauliString.toOp, Op.site, Op.tensor_apply,
      Fin.prod_univ_two, Function.comp_def, hsh0, hsh1, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hout : ∀ k : Fin N, (∀ u : Fin 2, Chain.shift j hN2 u ≠ k) → x k = y k
    · rw [ite_eq_left hout]
      by_cases hj1 : x ⟨j.val + 1, by omega⟩ = y ⟨j.val + 1, by omega⟩
      · have hprod : (∏ k : Fin N, Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j a.matrix k (x k) (y k)) =
            a.matrix (x j) (y j) := by
          rw [Finset.prod_eq_single j]
          · simp [Function.update_self]
          · intro k _ hkj
            rw [Function.update_of_ne hkj]
            by_cases hk1 : k = ⟨j.val + 1, by omega⟩
            · subst hk1; rw [hj1, Matrix.one_apply_eq]
            · have hmiss : ∀ u : Fin 2, Chain.shift j hN2 u ≠ k := fun u => by
                rcases fin2_cases u with rfl | rfl
                · rw [hsh0]; exact Ne.symm hkj
                · rw [hsh1]; exact Ne.symm hk1
              rw [hout k hmiss, Matrix.one_apply_eq]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hprod, hj1]
        rcases fin2_cases (y ⟨j.val + 1, by omega⟩) with hy1 | hy1 <;> simp [hy1, Pauli.matrix]
      · have hZ0 : Pauli.Z.matrix (x ⟨j.val + 1, by omega⟩) (y ⟨j.val + 1, by omega⟩) = 0 := by
          rcases fin2_cases (x ⟨j.val + 1, by omega⟩) with hx1 | hx1 <;>
            rcases fin2_cases (y ⟨j.val + 1, by omega⟩) with hy1 | hy1 <;>
            simp [hx1, hy1, Pauli.matrix] at hj1 ⊢
        have hprod0 : (∏ k : Fin N, Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j a.matrix k (x k) (y k)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ (⟨j.val + 1, by omega⟩ : Fin N)) ?_
          rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this),
            Matrix.one_apply_ne hj1]
        rw [hZ0, hprod0, mul_zero, zero_mul]
    · rw [ite_eq_right hout]
      push Not at hout
      obtain ⟨k, hmiss, hkne⟩ := hout
      have hkj : k ≠ j := fun h => hmiss 0 (hsh0.trans h.symm)
      have hprod0 : (∏ l : Fin N, Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j a.matrix l (x l) (y l)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        rw [Function.update_of_ne hkj, Matrix.one_apply_ne hkne]
      rw [hprod0, zero_mul]
  rw [hbd, Op.embed_add, Op.embed_smul, Op.embed_smul, hpair .X, hpair .Z]
  have hsite_add : Op.site (LMat c d) j = (d : ℂ) • Op.site Pauli.X.matrix j + (c : ℂ) • Op.site Pauli.Z.matrix j := by
    ext x y
    simp only [Op.site, Op.tensor_apply, Matrix.add_apply, Matrix.smul_apply, LMat, smul_eq_mul]
    by_cases hoff : ∀ k, k ≠ j → x k = y k
    · rw [Finset.prod_eq_single j, Finset.prod_eq_single j, Finset.prod_eq_single j]
      · simp [Function.update_self]
      · intro k _ hk; simp [Function.update_of_ne hk, hoff k hk]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [Function.update_of_ne hk, hoff k hk]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [Function.update_of_ne hk, hoff k hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hoff; obtain ⟨k, hkj, hkne⟩ := hoff
      have h0 (M : Matrix (Fin 2) (Fin 2) ℂ) :
          (∏ l : Fin N, Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j M l (x l) (y l)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by rw [Function.update_of_ne hkj, Matrix.one_apply_ne hkne])
      rw [h0, h0, h0]; ring
  rw [hsite_add, add_mul, Matrix.smul_mul, Matrix.smul_mul]

private def leftEmb (M_mid N : ℕ) (h : M_mid ≤ N) : Fin M_mid ↪ Fin N :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ he => Fin.ext (by simpa using congrArg Fin.val he)⟩

private def rightEmb (M_mid R_len N : ℕ) (h : M_mid + 1 + R_len ≤ N) : Fin R_len ↪ Fin N :=
  ⟨fun j => ⟨M_mid + 1 + j.val, by omega⟩, fun _ _ he => Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega)⟩

@[simp] private lemma leftEmb_val {M_mid N : ℕ} (h : M_mid ≤ N) (i : Fin M_mid) :
    (leftEmb M_mid N h i).val = i.val := rfl

@[simp] private lemma rightEmb_val {M_mid R_len N : ℕ} (h : M_mid + 1 + R_len ≤ N) (j : Fin R_len) :
    (rightEmb M_mid R_len N h j).val = M_mid + 1 + j.val := rfl

/-- Exact central-cut decomposition of `H_open(N)` around cut site `M_mid`:
`H(N) = embed embL H_L + embed embR H_R + L_{M_mid-1} Z_{mid} + L_{mid} Z_{M_mid+1} + F_{mid}`. -/
private lemma hamiltonian_open_split {M_mid R_len N : ℕ} (hM : 3 ≤ M_mid) (hR : 3 ≤ R_len)
    (hN : M_mid + 1 + R_len = N) (c d s t g : ℝ) :
    let embL := leftEmb M_mid N (by omega)
    let embR := rightEmb M_mid R_len N (by omega)
    let midFin : Fin N := ⟨M_mid, by omega⟩
    hamiltonian .openFree (canonical c d s t g) N =
      Op.embed embL (hamiltonian .openFree (canonical c d s t g) M_mid) +
      Op.embed embR (hamiltonian .openFree (canonical c d s t g) R_len) +
      Op.embed embL (Op.site (LMat c d) ⟨M_mid - 1, by omega⟩) * Op.site Pauli.Z.matrix midFin +
      Op.site (LMat c d) midFin * Op.embed embR (Op.site Pauli.Z.matrix ⟨0, by omega⟩) +
      Op.site (((s * d : ℝ) : ℂ) • Pauli.X.matrix + ((-g : ℝ) : ℂ) • Pauli.Y.matrix +
        ((s * c + t : ℝ) : ℂ) • Pauli.Z.matrix) midFin := by
  intro embL embR midFin
  have hN2 : 2 ≤ N := by omega
  have hM2 : 2 ≤ M_mid := by omega
  have hR2 : 2 ≤ R_len := by omega
  unfold hamiltonian
  rw [dite_eq_left hN2, dite_eq_left hM2, dite_eq_left hR2, Op.embed_add, Op.embed_add]
  -- Split bond sum into left bonds (< M_mid - 1), bond M_mid - 1, bond M_mid, and right bonds (> M_mid)
  have hbonds : Chain.translationSum .openFree hN2 (bondDensity (canonical c d s t g)) =
      Op.embed embL (Chain.translationSum .openFree hM2 (bondDensity (canonical c d s t g))) +
      Op.embed embR (Chain.translationSum .openFree hR2 (bondDensity (canonical c d s t g))) +
      Op.embed embL (Op.site (LMat c d) ⟨M_mid - 1, by omega⟩) * Op.site Pauli.Z.matrix midFin +
      Op.site (LMat c d) midFin * Op.embed embR (Op.site Pauli.Z.matrix ⟨0, by omega⟩) := by
    unfold Chain.translationSum
    rw [Op.embed_sum, Op.embed_sum]
    have hL_sum : (∑ j ∈ Boundary.openFree.starts M_mid 2,
        Op.embed embL (Op.embed (Chain.shift j hM2) (bondDensity (canonical c d s t g)))) =
        ∑ j ∈ (Boundary.openFree.starts N 2).filter (fun j : Fin N => j.val + 1 < M_mid),
          Op.embed (Chain.shift j hN2) (bondDensity (canonical c d s t g)) := by
      refine Finset.sum_bij (fun j _ => embL j)
        (fun j hj => by simp [Boundary.starts, embL] at hj ⊢; omega)
        (fun a _ b _ h => embL.injective h)
        (fun j hj => by
          simp only [Finset.mem_filter, Boundary.starts, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.val, by omega⟩, by simp [Boundary.starts]; omega, Fin.ext rfl⟩)
        (fun j hj => by
          rw [Op.embed_embed]; congr 1
          apply Function.Embedding.ext; intro a; ext
          simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [Chain.shift, Chain.offset, embL, Nat.mod_eq_of_lt (by omega : j.val + a.val < M_mid),
            Nat.mod_eq_of_lt (by omega : j.val + a.val < N)])
    have hR_sum : (∑ j ∈ Boundary.openFree.starts R_len 2,
        Op.embed embR (Op.embed (Chain.shift j hR2) (bondDensity (canonical c d s t g)))) =
        ∑ j ∈ (Boundary.openFree.starts N 2).filter (fun j : Fin N => M_mid < j.val),
          Op.embed (Chain.shift j hN2) (bondDensity (canonical c d s t g)) := by
      refine Finset.sum_bij (fun j _ => embR j)
        (fun j hj => by simp [Boundary.starts, embR] at hj ⊢; omega)
        (fun a _ b _ h => embR.injective h)
        (fun j hj => by
          simp only [Finset.mem_filter, Boundary.starts, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.val - (M_mid + 1), by omega⟩, by simp [Boundary.starts]; omega, Fin.ext (by dsimp [embR]; omega)⟩)
        (fun j hj => by
          rw [Op.embed_embed]; congr 1
          apply Function.Embedding.ext; intro a; ext
          simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [Chain.shift, Chain.offset, embR, Nat.mod_eq_of_lt (by omega : j.val + a.val < R_len),
            Nat.mod_eq_of_lt (by omega : M_mid + 1 + j.val + a.val < N)]; omega)
    let jL : Fin N := ⟨M_mid - 1, by omega⟩
    have hjL_val : jL.val = M_mid - 1 := rfl
    have hmid_val : midFin.val = M_mid := rfl
    have hjL_mem : jL ∈ Boundary.openFree.starts N 2 := by simp [Boundary.starts, hjL_val]; omega
    have hjR_mem : midFin ∈ Boundary.openFree.starts N 2 := by simp [Boundary.starts, hmid_val]; omega
    have hbL : Op.embed (Chain.shift jL hN2) (bondDensity (canonical c d s t g)) =
        Op.embed embL (Op.site (LMat c d) ⟨M_mid - 1, by omega⟩) * Op.site Pauli.Z.matrix midFin := by
      rw [embed_bond_canonical hN2 c d s t g jL (by rw [hjL_val]; omega), embed_site]
      have h1 : embL ⟨M_mid - 1, by omega⟩ = jL := Fin.ext rfl
      have h2 : (⟨jL.val + 1, by omega⟩ : Fin N) = midFin := Fin.ext (by simp [hjL_val, hmid_val]; omega)
      rw [h1, h2]
    have hbR : Op.embed (Chain.shift midFin hN2) (bondDensity (canonical c d s t g)) =
        Op.site (LMat c d) midFin * Op.embed embR (Op.site Pauli.Z.matrix ⟨0, by omega⟩) := by
      rw [embed_bond_canonical hN2 c d s t g midFin (by rw [hmid_val]; omega), embed_site]
      have h2 : (⟨midFin.val + 1, by omega⟩ : Fin N) = embR ⟨0, by omega⟩ := Fin.ext (by simp [hmid_val, embR])
      rw [h2]
    rw [hL_sum, hR_sum, ← hbL, ← hbR]
    let S := Boundary.openFree.starts N 2
    have hpart : S = S.filter (fun j : Fin N => j.val + 1 < M_mid) ∪
        S.filter (fun j : Fin N => M_mid < j.val) ∪ {jL, midFin} := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hj
        by_cases h1 : j.val + 1 < M_mid
        · exact Or.inl (Or.inl ⟨hj, h1⟩)
        · by_cases h2 : M_mid < j.val
          · exact Or.inl (Or.inr ⟨hj, h2⟩)
          · by_cases h3 : j.val = M_mid - 1
            · exact Or.inr (Or.inl (Fin.ext h3))
            · exact Or.inr (Or.inr (Fin.ext (by rw [hmid_val]; omega)))
      · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | (rfl | rfl)) <;> assumption
    have hd1 : Disjoint (S.filter (fun j : Fin N => j.val + 1 < M_mid))
        (S.filter (fun j : Fin N => M_mid < j.val)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
    have hd2 : Disjoint (S.filter (fun j : Fin N => j.val + 1 < M_mid) ∪
        S.filter (fun j : Fin N => M_mid < j.val)) {jL, midFin} := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h2 with rfl | rfl <;> rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> dsimp [jL, midFin] at h <;> omega
    have hne_j : jL ≠ midFin := by intro h; have := congrArg Fin.val h; dsimp [jL, midFin] at this; omega
    conv_lhs => rw [show Boundary.openFree.starts N 2 = S from rfl, hpart]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_pair hne_j]; abel
  -- Split site-field sum into left sites (< M_mid), midFin, and right sites (> M_mid)
  have hfields : (∑ α : Fin 3, ((canonical c d s t g).b α : ℂ) • ∑ j : Fin N, Op.site (axis α).matrix j) =
      Op.embed embL (∑ α : Fin 3, ((canonical c d s t g).b α : ℂ) • ∑ j : Fin M_mid, Op.site (axis α).matrix j) +
      Op.embed embR (∑ α : Fin 3, ((canonical c d s t g).b α : ℂ) • ∑ j : Fin R_len, Op.site (axis α).matrix j) +
      Op.site (((s * d : ℝ) : ℂ) • Pauli.X.matrix + ((-g : ℝ) : ℂ) • Pauli.Y.matrix +
        ((s * c + t : ℝ) : ℂ) • Pauli.Z.matrix) midFin := by
    have hsplit_site (α : Fin 3) : (∑ j : Fin N, Op.site (axis α).matrix j) =
        Op.embed embL (∑ j : Fin M_mid, Op.site (axis α).matrix j) +
        Op.embed embR (∑ j : Fin R_len, Op.site (axis α).matrix j) +
        Op.site (axis α).matrix midFin := by
      rw [Op.embed_sum, Op.embed_sum]
      simp only [embed_site]
      have hL : (∑ j : Fin M_mid, Op.site (axis α).matrix (embL j)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < M_mid), Op.site (axis α).matrix j :=
        Finset.sum_bij (fun j _ => embL j) (fun j _ => by simp [embL])
          (fun a _ b _ h => embL.injective h)
          (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)
      have hR : (∑ j : Fin R_len, Op.site (axis α).matrix (embR j)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin N => M_mid < j.val), Op.site (axis α).matrix j :=
        Finset.sum_bij (fun j _ => embR j) (fun j _ => by simp [embR]; omega)
          (fun a _ b _ h => embR.injective h)
          (fun j hj => ⟨⟨j.val - (M_mid + 1), by simp at hj; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [embR]; simp at hj; omega)⟩)
          (fun _ _ => rfl)
      rw [hL, hR]
      have huniv : (Finset.univ : Finset (Fin N)) =
          Finset.univ.filter (fun j : Fin N => j.val < M_mid) ∪
          Finset.univ.filter (fun j : Fin N => M_mid < j.val) ∪ {midFin} := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, true_and, true_iff]
        by_cases h1 : j.val < M_mid
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : M_mid < j.val
          · exact Or.inl (Or.inr h2)
          · exact Or.inr (Fin.ext (by dsimp [midFin]; omega))
      have hd1 : Disjoint (Finset.univ.filter (fun j : Fin N => j.val < M_mid))
          (Finset.univ.filter (fun j : Fin N => M_mid < j.val)) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
      have hd2 : Disjoint (Finset.univ.filter (fun j : Fin N => j.val < M_mid) ∪
          Finset.univ.filter (fun j : Fin N => M_mid < j.val)) {midFin} := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ, true_and] at h1 h2
        subst h2; rcases h1 with h | h <;> dsimp [midFin] at h <;> omega
      conv_lhs => rw [huniv]
      rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
    simp only [hsplit_site, smul_add, Finset.sum_add_distrib, Op.embed_sum, Op.embed_smul]
    congr 1
    ext x y
    simp only [canonical, axis, Fin.sum_univ_three, Op.site, Op.tensor_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, smul_eq_mul]
    by_cases hoff : ∀ k, k ≠ midFin → x k = y k
    · rw [Finset.prod_eq_single midFin, Finset.prod_eq_single midFin, Finset.prod_eq_single midFin,
        Finset.prod_eq_single midFin]
      · simp [Function.update_self]
      · intro k _ hk; simp [Function.update_of_ne hk, hoff k hk]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [Function.update_of_ne hk, hoff k hk]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [Function.update_of_ne hk, hoff k hk]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [Function.update_of_ne hk, hoff k hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hoff; obtain ⟨k, hkm, hkne⟩ := hoff
      have h0 (M : Matrix (Fin 2) (Fin 2) ℂ) :
          (∏ l : Fin N, Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) midFin M l (x l) (y l)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) (by rw [Function.update_of_ne hkm, Matrix.one_apply_ne hkne])
      rw [h0, h0, h0, h0]; ring
  rw [hbonds, hfields]; abel

/-- Splitting `Q1` at `mid = L + 4`: if `Q1 ∈ rangeLE .openFree N k`, `WindowRangeLE Q1 L R 2`,
`[H_open(N), Q1] = 0`, and every Pauli word touching `mid` vanishes in `Q1`, then
`Q1 = μ • 1 + Op.embed embL Q_L + Op.embed embR Q_R` with `Q_L` commuting with `H_L, L_{M_mid-1}`
and `Q_R` commuting with `H_R, Z_0`. -/
private lemma open_split_middle {N k L R : ℕ} (hk : 2 ≤ k) (hL : 2 ≤ L) (hLR : L + k + 16 ≤ R)
    (hRN : R + 2 < N) {c d s t g : ℝ} (hd : d ≠ 0)
    {Q1 : Op (Fin 2) (Fin N)}
    (hQ1_range : Q1 ∈ Chain.rangeLE (Fin 2) .openFree N k)
    (hQ1_comm : Commute (hamiltonian .openFree (canonical c d s t g) N) Q1)
    (hW1 : WindowRangeLE Q1 L R 2)
    (hmid_zero : ∀ w : PauliWord N, w ⟨L + 4, by omega⟩ ≠ .I → w.coeff Q1 = 0) :
    let M_mid := L + 4
    let R_len := N - M_mid - 1
    let embL := leftEmb M_mid N (by omega)
    let embR := rightEmb M_mid R_len N (by omega)
    ∃ (μ : ℂ) (Q_L : Op (Fin 2) (Fin M_mid)) (Q_R : Op (Fin 2) (Fin R_len)),
      Q1 = μ • 1 + Op.embed embL Q_L + Op.embed embR Q_R ∧
      Commute (hamiltonian .openFree (canonical c d s t g) M_mid) Q_L ∧
      Commute (Op.site (LMat c d) ⟨M_mid - 1, by omega⟩) Q_L ∧
      Commute (hamiltonian .openFree (canonical c d s t g) R_len) Q_R ∧
      Commute (Op.site Pauli.Z.matrix ⟨0, by omega⟩) Q_R := by
  classical
  intro M_mid R_len embL embR
  have hM3 : 3 ≤ M_mid := by dsimp [M_mid]; omega
  have hR3 : 3 ≤ R_len := by dsimp [M_mid, R_len]; omega
  have hsum_N : M_mid + 1 + R_len = N := by dsimp [M_mid, R_len]; omega
  let midFin : Fin N := ⟨M_mid, by omega⟩
  -- Every Pauli word straddling midFin has zero coefficient in Q1!
  have hno_cross : ∀ w : PauliWord N,
      (∃ a : Fin N, a.val < M_mid ∧ w a ≠ .I) →
      (∃ b : Fin N, M_mid < b.val ∧ w b ≠ .I) →
      w.coeff Q1 = 0 := by
    rintro w ⟨a, haM, hwa⟩ ⟨b, hbM, hwb⟩
    by_cases hbR : b.val ≤ R
    · exact hW1 w ⟨b, by dsimp [M_mid] at hbM; omega, hbR, hwb⟩ ⟨a, b, hwa, hwb, by omega⟩
    · by_cases haL : L ≤ a.val
      · exact hW1 w ⟨a, haL, by dsimp [M_mid] at haM; omega, hwa⟩ ⟨a, b, hwa, hwb, by omega⟩
      · exact coeff_eq_zero_of_not_openSpan (by omega) hQ1_range w
          (not_openSpan_of_pair w a b hwa hwb (by omega))
  -- Build Q_L, Q_R, μ directly from Pauli coefficients
  let extL : PauliWord M_mid → PauliWord N := fun v i => if h : i.val < M_mid then v ⟨i.val, h⟩ else .I
  let extR : PauliWord R_len → PauliWord N := fun v i =>
    if h : M_mid + 1 ≤ i.val then v ⟨i.val - M_mid - 1, by omega⟩ else .I
  have hextL_lt (v : PauliWord M_mid) (i : Fin N) (h : i.val < M_mid) : extL v i = v ⟨i.val, h⟩ := dite_eq_left h
  have hextL_ge (v : PauliWord M_mid) (i : Fin N) (h : ¬ i.val < M_mid) : extL v i = .I := dite_eq_right h
  have hextR_ge (v : PauliWord R_len) (i : Fin N) (h : M_mid + 1 ≤ i.val) :
      extR v i = v ⟨i.val - M_mid - 1, by omega⟩ := dite_eq_left h
  have hextR_lt (v : PauliWord R_len) (i : Fin N) (h : ¬ M_mid + 1 ≤ i.val) : extR v i = .I := dite_eq_right h
  have hextR_emb (v : PauliWord R_len) (a : Fin R_len) : extR v (embR a) = v a := by
    rw [hextR_ge v (embR a) (by simp [embR])]
    congr 1; ext; simp [embR]; omega
  have hembL_word (v : PauliWord M_mid) : Op.embed embL v.matrix = (extL v).matrix := by
    refine PauliWord.embed_matrix embL v (extL v) (fun a => ?_) (fun i hi => ?_)
    · rw [hextL_lt v (embL a) a.isLt]; rfl
    · exact hextL_ge v i (fun h => hi ⟨⟨i.val, h⟩, Fin.ext rfl⟩)
  have hembR_word (v : PauliWord R_len) : Op.embed embR v.matrix = (extR v).matrix := by
    refine PauliWord.embed_matrix embR v (extR v) (fun a => ?_) (fun i hi => ?_)
    · exact hextR_emb v a
    · exact hextR_lt v i (fun h => hi ⟨⟨i.val - M_mid - 1, by omega⟩, Fin.ext (by simp [embR]; omega)⟩)
  let μ : ℂ := PauliWord.coeff (fun _ : Fin N => Pauli.I) Q1
  let Q_L : Op (Fin 2) (Fin M_mid) :=
    ∑ v : PauliWord M_mid, (if v = fun _ => .I then 0 else (extL v).coeff Q1) • v.matrix
  let Q_R : Op (Fin 2) (Fin R_len) :=
    ∑ v : PauliWord R_len, (if v = fun _ => .I then 0 else (extR v).coeff Q1) • v.matrix
  have hmem_all (X : Op (Fin 2) (Fin N)) : X ∈ Chain.rangeLE (Fin 2) .periodic N N := by
    let z0 : Fin N := ⟨0, by omega⟩
    have hid : Op.embed (Chain.shift z0 le_rfl) X = X := by
      have hsh : Chain.shift z0 le_rfl = Function.Embedding.refl _ := by
        ext a; simp [Chain.shift, Chain.offset, z0, Nat.mod_eq_of_lt a.isLt]
      rw [hsh]; ext x y; simp [Op.embed_apply, Function.comp_def]
    rw [← hid]
    exact Chain.embed_shift_mem_rangeLE le_rfl le_rfl (Finset.mem_univ z0) X
  have hdecomp : Q1 = μ • 1 + Op.embed embL Q_L + Op.embed embR Q_R := by
    rw [← PauliWord.reconstruct (hmem_all Q1)]
    dsimp only [Q_L, Q_R]
    rw [Op.embed_sum, Op.embed_sum]
    simp only [Op.embed_smul, hembL_word, hembR_word, ← PauliWord.identity_matrix]
    have hL_coeff (w : PauliWord N) :
        w.coeff (∑ v : PauliWord M_mid, (if v = fun _ => .I then 0 else (extL v).coeff Q1) • (extL v).matrix) =
        if (w ≠ fun _ => .I) ∧ (∀ i : Fin N, M_mid ≤ i.val → w i = .I) then w.coeff Q1 else 0 := by
      rw [PauliWord.coeff_sum]
      simp only [PauliWord.coeff_smul, PauliWord.coeff_matrix]
      by_cases hw : (w ≠ fun _ => .I) ∧ (∀ i : Fin N, M_mid ≤ i.val → w i = .I)
      · rw [ite_eq_left hw]
        let v0 : PauliWord M_mid := fun a => w (embL a)
        have hv0_ext : extL v0 = w := funext fun i => by
          by_cases h : i.val < M_mid
          · rw [hextL_lt v0 i h]; exact congrArg w (Fin.ext rfl)
          · rw [hextL_ge v0 i h, hw.2 i (by omega)]
        have hv0_ne : v0 ≠ fun _ => .I := fun h => hw.1 (by rw [← hv0_ext]; funext i; by_cases hi : i.val < M_mid <;> simp [extL, hi, congrFun h])
        rw [Finset.sum_eq_single v0]
        · simp [hv0_ne, hv0_ext]
        · intro v _ hv
          have hne : w ≠ extL v := fun heq => hv (funext fun a => by
            have := congrFun heq (embL a); simpa [v0, extL, a.isLt, embL] using this.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hw]
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases hv : v = fun _ => .I
        · simp [hv]
        · have hne : w ≠ extL v := by
            intro heq; apply hw; refine ⟨?_, fun i hi => ?_⟩
            · intro hwid; apply hv; funext a
              have := congrFun (hwid.symm.trans heq) (embL a)
              simpa [extL, a.isLt, embL] using this.symm
            · rw [heq]; simp [extL, show ¬ i.val < M_mid by omega]
          simp [hne]
    have hR_coeff (w : PauliWord N) :
        w.coeff (∑ v : PauliWord R_len, (if v = fun _ => .I then 0 else (extR v).coeff Q1) • (extR v).matrix) =
        if (w ≠ fun _ => .I) ∧ (∀ i : Fin N, i.val ≤ M_mid → w i = .I) then w.coeff Q1 else 0 := by
      rw [PauliWord.coeff_sum]
      simp only [PauliWord.coeff_smul, PauliWord.coeff_matrix]
      by_cases hw : (w ≠ fun _ => .I) ∧ (∀ i : Fin N, i.val ≤ M_mid → w i = .I)
      · rw [ite_eq_left hw]
        let v0 : PauliWord R_len := fun a => w (embR a)
        have hv0_ext : extR v0 = w := funext fun i => by
          by_cases h : M_mid + 1 ≤ i.val
          · rw [hextR_ge v0 i h]; dsimp only [v0]; congr 1; ext; simp [embR]; omega
          · rw [hextR_lt v0 i h, hw.2 i (by omega)]
        have hv0_ne : v0 ≠ fun _ => .I := fun h => hw.1 (by
          rw [← hv0_ext]; funext i
          by_cases hi : M_mid + 1 ≤ i.val
          · rw [hextR_ge v0 i hi, congrFun h]
          · rw [hextR_lt v0 i hi])
        rw [Finset.sum_eq_single v0]
        · simp [hv0_ne, hv0_ext]
        · intro v _ hv
          have hne : w ≠ extR v := fun heq => hv (funext fun a => by
            have := congrFun heq (embR a)
            rw [hextR_emb v a] at this
            exact this.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hw]
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases hv : v = fun _ => .I
        · simp [hv]
        · have hne : w ≠ extR v := by
            intro heq; apply hw; refine ⟨?_, fun i hi => ?_⟩
            · intro hwid; apply hv; funext a
              have := congrFun (hwid.symm.trans heq) (embR a)
              rw [hextR_emb v a] at this
              exact this.symm
            · rw [heq, hextR_lt v i (by omega)]
          simp [hne]
    -- Compare coefficients of every PauliWord w on both sides!
    let RHS : Op (Fin 2) (Fin N) :=
      μ • PauliWord.matrix (fun _ : Fin N => Pauli.I) +
        (∑ v : PauliWord M_mid, (if v = fun _ => .I then 0 else (extL v).coeff Q1) • (extL v).matrix) +
        (∑ v : PauliWord R_len, (if v = fun _ => .I then 0 else (extR v).coeff Q1) • (extR v).matrix)
    have hcoeff_eq : ∀ w : PauliWord N,
        w.coeff (∑ u : PauliWord N, u.coeff Q1 • u.matrix) = w.coeff RHS := by
      dsimp only [RHS]
      intro w
      rw [PauliWord.coeff_sum, PauliWord.coeff_add, PauliWord.coeff_add, PauliWord.coeff_smul,
        PauliWord.coeff_matrix, hL_coeff, hR_coeff]
      have hLHS : (∑ u : PauliWord N, w.coeff (u.coeff Q1 • u.matrix)) = w.coeff Q1 := by
        rw [Finset.sum_eq_single w]
        · rw [PauliWord.coeff_smul, PauliWord.coeff_matrix, ite_eq_left rfl, mul_one]
        · intro u _ hu; rw [PauliWord.coeff_smul, PauliWord.coeff_matrix, ite_eq_right (Ne.symm hu), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hLHS]
      by_cases hwid : w = fun _ => .I
      · subst hwid; simp [μ]
      · simp only [ite_eq_right hwid, mul_zero, zero_add]
        by_cases hmid : w midFin ≠ .I
        · have h1 : ¬ ((w ≠ fun _ => .I) ∧ ∀ i : Fin N, M_mid ≤ i.val → w i = .I) :=
            fun h => hmid (h.2 midFin (le_refl M_mid))
          have h2 : ¬ ((w ≠ fun _ => .I) ∧ ∀ i : Fin N, i.val ≤ M_mid → w i = .I) :=
            fun h => hmid (h.2 midFin (le_refl M_mid))
          rw [ite_eq_right h1, ite_eq_right h2, add_zero]
          exact hmid_zero w hmid
        · push Not at hmid
          by_cases hhasL : ∃ a : Fin N, a.val < M_mid ∧ w a ≠ .I
          · by_cases hhasR : ∃ b : Fin N, M_mid < b.val ∧ w b ≠ .I
            · have h1 : ¬ ((w ≠ fun _ => .I) ∧ ∀ i : Fin N, M_mid ≤ i.val → w i = .I) := by
                obtain ⟨b, hbM, hwb⟩ := hhasR; exact fun h => hwb (h.2 b (by omega))
              have h2 : ¬ ((w ≠ fun _ => .I) ∧ ∀ i : Fin N, i.val ≤ M_mid → w i = .I) := by
                obtain ⟨a, haM, hwa⟩ := hhasL; exact fun h => hwa (h.2 a (by omega))
              rw [ite_eq_right h1, ite_eq_right h2, add_zero]
              exact hno_cross w hhasL hhasR
            · push Not at hhasR
              have h1 : (w ≠ fun _ => .I) ∧ ∀ i : Fin N, M_mid ≤ i.val → w i = .I :=
                ⟨hwid, fun i hi => if heq : i.val = M_mid then by convert hmid; exact Fin.ext heq else hhasR i (by omega)⟩
              have h2 : ¬ ((w ≠ fun _ => .I) ∧ ∀ i : Fin N, i.val ≤ M_mid → w i = .I) := by
                obtain ⟨a, haM, hwa⟩ := hhasL; exact fun h => hwa (h.2 a (by omega))
              rw [ite_eq_left h1, ite_eq_right h2, add_zero]
          · push Not at hhasL
            have h1 : ¬ ((w ≠ fun _ => .I) ∧ ∀ i : Fin N, M_mid ≤ i.val → w i = .I) := by
              intro h; apply hwid; funext i
              by_cases hi : i.val < M_mid
              · exact hhasL i hi
              · exact h.2 i (by omega)
            have h2 : (w ≠ fun _ => .I) ∧ ∀ i : Fin N, i.val ≤ M_mid → w i = .I :=
              ⟨hwid, fun i hi => if heq : i.val = M_mid then by convert hmid; exact Fin.ext heq else hhasL i (by omega)⟩
            rw [ite_eq_right h1, ite_eq_left h2, zero_add]
    change (∑ u : PauliWord N, u.coeff Q1 • u.matrix) = RHS
    rw [← PauliWord.reconstruct (hmem_all (∑ u : PauliWord N, u.coeff Q1 • u.matrix)),
        ← PauliWord.reconstruct (hmem_all RHS)]
    refine Finset.sum_congr rfl fun w _ => by rw [hcoeff_eq w]
  -- Extract all 4 commutations from [H_open(N), Q1] = 0 using stitch!
  have hH_split := hamiltonian_open_split hM3 hR3 hsum_N c d s t g
  let H_L := hamiltonian .openFree (canonical c d s t g) M_mid
  let H_R := hamiltonian .openFree (canonical c d s t g) R_len
  let L_end := Op.site (LMat c d) (⟨M_mid - 1, by omega⟩ : Fin M_mid)
  let Z_start := Op.site Pauli.Z.matrix (⟨0, by omega⟩ : Fin R_len)
  let C_L := H_L * Q_L - Q_L * H_L
  let C_R := H_R * Q_R - Q_R * H_R
  let B_L := L_end * Q_L - Q_L * L_end
  let B_R := Z_start * Q_R - Q_R * Z_start
  have hdisj_LR : ∀ (a : Fin M_mid) (b : Fin R_len), embL a ≠ embR b := fun a b h => by
    have := congrArg Fin.val h; simp only [embL, embR, leftEmb_val, rightEmb_val] at this; have := a.isLt; omega
  have hdisj_Lm : ∀ (a : Fin M_mid) (_ : Fin 1), embL a ≠ midFin := fun a _ h => by
    have := congrArg Fin.val h; simp only [embL, midFin, leftEmb_val] at this; have := a.isLt; omega
  have hdisj_Rm : ∀ (b : Fin R_len) (_ : Fin 1), embR b ≠ midFin := fun b _ h => by
    have := congrArg Fin.val h; simp only [embR, midFin, rightEmb_val] at this; omega
  have hcomm_LR (A : Op (Fin 2) (Fin M_mid)) (B : Op (Fin 2) (Fin R_len)) :
      Op.embed embL A * Op.embed embR B = Op.embed embR B * Op.embed embL A :=
    (embed_disjoint_comm embL embR hdisj_LR A B).eq
  have hcomm_Lm (A : Op (Fin 2) (Fin M_mid)) (M : Matrix (Fin 2) (Fin 2) ℂ) :
      Op.embed embL A * Op.site M midFin = Op.site M midFin * Op.embed embL A := by
    rw [site_eq_embed_one M midFin]
    exact (embed_disjoint_comm embL _ hdisj_Lm A _).eq
  have hcomm_Rm (B : Op (Fin 2) (Fin R_len)) (M : Matrix (Fin 2) (Fin 2) ℂ) :
      Op.embed embR B * Op.site M midFin = Op.site M midFin * Op.embed embR B := by
    rw [site_eq_embed_one M midFin]
    exact (embed_disjoint_comm embR _ hdisj_Rm B _).eq
  have hcomm_zero :
      Op.embed embL C_L + Op.embed embR C_R +
      Op.embed embL B_L * Op.site Pauli.Z.matrix midFin +
      Op.site (LMat c d) midFin * Op.embed embR B_R = 0 := by
    have h0 : hamiltonian .openFree (canonical c d s t g) N * Q1 -
        Q1 * hamiltonian .openFree (canonical c d s t g) N = 0 := sub_eq_zero.mpr hQ1_comm.eq
    rw [hH_split, hdecomp] at h0
    dsimp only [C_L, C_R, B_L, B_R, H_L, H_R, L_end, Z_start]
    simp only [Op.embed_sub, embed_mul_clean]
    have h1 : (Op.embed embL H_L + Op.embed embR H_R +
        Op.embed embL L_end * Op.site Pauli.Z.matrix midFin +
        Op.site (LMat c d) midFin * Op.embed embR Z_start +
        Op.site (((s * d : ℝ) : ℂ) • Pauli.X.matrix + ((-g : ℝ) : ℂ) • Pauli.Y.matrix +
          ((s * c + t : ℝ) : ℂ) • Pauli.Z.matrix) midFin) *
        (μ • 1 + Op.embed embL Q_L + Op.embed embR Q_R) -
      (μ • 1 + Op.embed embL Q_L + Op.embed embR Q_R) *
      (Op.embed embL H_L + Op.embed embR H_R +
        Op.embed embL L_end * Op.site Pauli.Z.matrix midFin +
        Op.site (LMat c d) midFin * Op.embed embR Z_start +
        Op.site (((s * d : ℝ) : ℂ) • Pauli.X.matrix + ((-g : ℝ) : ℂ) • Pauli.Y.matrix +
          ((s * c + t : ℝ) : ℂ) • Pauli.Z.matrix) midFin) =
      (Op.embed embL H_L * Op.embed embL Q_L - Op.embed embL Q_L * Op.embed embL H_L) +
      (Op.embed embR H_R * Op.embed embR Q_R - Op.embed embR Q_R * Op.embed embR H_R) +
      (Op.embed embL L_end * Op.embed embL Q_L - Op.embed embL Q_L * Op.embed embL L_end) * Op.site Pauli.Z.matrix midFin +
      Op.site (LMat c d) midFin * (Op.embed embR Z_start * Op.embed embR Q_R - Op.embed embR Q_R * Op.embed embR Z_start) := by
      simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
        Matrix.mul_assoc]
      let F_mid := (((s * d : ℝ) : ℂ) • Pauli.X.matrix + ((-g : ℝ) : ℂ) • Pauli.Y.matrix +
        ((s * c + t : ℝ) : ℂ) • Pauli.Z.matrix)
      have hc0L : Op.site F_mid midFin * Op.embed embL Q_L = Op.embed embL Q_L * Op.site F_mid midFin :=
        (hcomm_Lm Q_L F_mid).symm
      have hc0R : Op.site F_mid midFin * Op.embed embR Q_R = Op.embed embR Q_R * Op.site F_mid midFin :=
        (hcomm_Rm Q_R F_mid).symm
      have hc1 : Op.embed embL L_end * (Op.site Pauli.Z.matrix midFin * Op.embed embL Q_L) =
          Op.embed embL L_end * (Op.embed embL Q_L * Op.site Pauli.Z.matrix midFin) := by
        rw [hcomm_Lm Q_L Pauli.Z.matrix]
      have hc2 : Op.embed embL L_end * (Op.site Pauli.Z.matrix midFin * Op.embed embR Q_R) =
          Op.embed embR Q_R * (Op.embed embL L_end * Op.site Pauli.Z.matrix midFin) := by
        rw [← hcomm_Rm Q_R Pauli.Z.matrix, ← Matrix.mul_assoc, hcomm_LR L_end Q_R, Matrix.mul_assoc]
      have hc3 : Op.site (LMat c d) midFin * (Op.embed embR Z_start * Op.embed embL Q_L) =
          Op.embed embL Q_L * (Op.site (LMat c d) midFin * Op.embed embR Z_start) := by
        rw [← hcomm_LR Q_L Z_start, ← Matrix.mul_assoc, ← hcomm_Lm Q_L (LMat c d), Matrix.mul_assoc]
      have hc4 : Op.embed embR Q_R * (Op.site (LMat c d) midFin * Op.embed embR Z_start) =
          Op.site (LMat c d) midFin * (Op.embed embR Q_R * Op.embed embR Z_start) := by
        rw [← Matrix.mul_assoc, hcomm_Rm Q_R (LMat c d), Matrix.mul_assoc]
      change _ = _
      rw [hcomm_LR H_L Q_R, hcomm_LR Q_L H_R, hc0L, hc0R, hc1, hc2, hc3, hc4,
        ← Matrix.mul_assoc (Op.embed embL L_end) (Op.embed embL Q_L),
        ← Matrix.mul_assoc (Op.embed embL Q_L) (Op.embed embL L_end)]
      abel
    rw [← h1]; exact h0
  -- Stitch evaluation on (xL, a, xR) and (yL, b, yR)!
  let stitch (xL : Fin M_mid → Fin 2) (a : Fin 2) (xR : Fin R_len → Fin 2) : Fin N → Fin 2 :=
    fun i => if hL : i.val < M_mid then xL ⟨i.val, hL⟩
      else if i.val = M_mid then a else xR ⟨i.val - M_mid - 1, by omega⟩
  have hst_L (xL : Fin M_mid → Fin 2) (a : Fin 2) (xR : Fin R_len → Fin 2) :
      stitch xL a xR ∘ embL = xL := funext fun i => by simp [stitch, embL, i.isLt]
  have hst_R (xL : Fin M_mid → Fin 2) (a : Fin 2) (xR : Fin R_len → Fin 2) :
      stitch xL a xR ∘ embR = xR := funext fun j => by
    simp only [Function.comp_def, stitch]
    rw [dite_eq_right (by simp [embR]; omega), ite_eq_right (by simp [embR]; omega)]
    congr 1; ext; simp [embR]; omega
  have hst_m (xL : Fin M_mid → Fin 2) (a : Fin 2) (xR : Fin R_len → Fin 2) :
      stitch xL a xR midFin = a := by simp [stitch, midFin]
  have heval_L (A : Op (Fin 2) (Fin M_mid)) (xL yL : Fin M_mid → Fin 2) (a b : Fin 2) (xR yR : Fin R_len → Fin 2) :
      Op.embed embL A (stitch xL a xR) (stitch yL b yR) = if a = b ∧ xR = yR then A xL yL else 0 := by
    rw [Op.embed_apply, hst_L, hst_L]
    have hiff : (∀ k : Fin N, (∀ i : Fin M_mid, embL i ≠ k) → stitch xL a xR k = stitch yL b yR k) ↔ (a = b ∧ xR = yR) := by
      constructor
      · intro h
        refine ⟨?_, funext fun j => ?_⟩
        · have hm := h midFin (fun i hi => hdisj_Lm i 0 hi); rwa [hst_m, hst_m] at hm
        · have hr := h (embR j) (fun i hi => hdisj_LR i j hi)
          have h1 := congrFun (hst_R xL a xR) j
          have h2 := congrFun (hst_R yL b yR) j
          simp only [Function.comp_def] at h1 h2
          rwa [h1, h2] at hr
      · rintro ⟨rfl, rfl⟩ k hk
        have hge : ¬ k.val < M_mid := fun h => hk ⟨k.val, h⟩ (Fin.ext rfl)
        simp only [stitch, hge, dite_false]
    simp only [hiff]
  have heval_R (B : Op (Fin 2) (Fin R_len)) (xL yL : Fin M_mid → Fin 2) (a b : Fin 2) (xR yR : Fin R_len → Fin 2) :
      Op.embed embR B (stitch xL a xR) (stitch yL b yR) = if xL = yL ∧ a = b then B xR yR else 0 := by
    rw [Op.embed_apply, hst_R, hst_R]
    have hiff : (∀ k : Fin N, (∀ j : Fin R_len, embR j ≠ k) → stitch xL a xR k = stitch yL b yR k) ↔ (xL = yL ∧ a = b) := by
      constructor
      · intro h
        refine ⟨funext fun i => ?_, ?_⟩
        · have hl := h (embL i) (fun j hj => (hdisj_LR i j).symm hj)
          have h1 := congrFun (hst_L xL a xR) i
          have h2 := congrFun (hst_L yL b yR) i
          simp only [Function.comp_def] at h1 h2
          rwa [h1, h2] at hl
        · have hm := h midFin (fun j hj => hdisj_Rm j 0 hj); rwa [hst_m, hst_m] at hm
      · rintro ⟨rfl, rfl⟩ k hk
        have hlt : k.val < M_mid ∨ k.val = M_mid := by
          by_contra h; push Not at h
          exact hk ⟨k.val - M_mid - 1, by omega⟩ (Fin.ext (by simp [embR]; omega))
        rcases hlt with h1 | h2
        · simp [stitch, h1]
        · simp [stitch, h2]
    simp only [hiff]
  have heval_Lm (A : Op (Fin 2) (Fin M_mid)) (M : Matrix (Fin 2) (Fin 2) ℂ)
      (xL yL : Fin M_mid → Fin 2) (a b : Fin 2) (xR yR : Fin R_len → Fin 2) :
      (Op.embed embL A * Op.site M midFin) (stitch xL a xR) (stitch yL b yR) =
        if xR = yR then A xL yL * M a b else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (stitch yL a yR)]
    · rw [heval_L]
      have hsm : Op.site M midFin (stitch yL a yR) (stitch yL b yR) = M a b := by
        simp only [Op.site, Op.tensor_apply]
        rw [Finset.prod_eq_single midFin]
        · simp [Function.update_self, hst_m]
        · intro k _ hk; rw [Function.update_of_ne hk]
          have hne : k.val ≠ M_mid := fun h => hk (Fin.ext h)
          have hst_eq : stitch yL a yR k = stitch yL b yR k := by
            by_cases h1 : k.val < M_mid <;> simp [stitch, h1, hne]
          rw [hst_eq, Matrix.one_apply_eq]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsm]; by_cases hR : xR = yR <;> simp [hR]
    · intro z _ hz
      by_cases hsite : ∀ k : Fin N, k ≠ midFin → z k = stitch yL b yR k
      · by_cases hzm : z midFin = a
        · exfalso; apply hz; funext k
          by_cases hk : k = midFin
          · subst hk; rw [hzm, hst_m]
          · rw [hsite k hk]
            have hne : k.val ≠ M_mid := fun h => hk (Fin.ext h)
            by_cases h1 : k.val < M_mid <;> simp [stitch, h1, hne]
        · have hA0 : Op.embed embL A (stitch xL a xR) z = 0 := by
            rw [Op.embed_apply]
            have hnot : ¬ ∀ k : Fin N, (∀ i, embL i ≠ k) → stitch xL a xR k = z k :=
              fun h => hzm (by have := h midFin (fun i hi => hdisj_Lm i 0 hi); rw [hst_m] at this; exact this.symm)
            rw [ite_eq_right hnot]
          rw [hA0, zero_mul]
      · push Not at hsite; obtain ⟨k, hkm, hkne⟩ := hsite
        have hM0 : Op.site M midFin z (stitch yL b yR) = 0 := by
          simp only [Op.site, Op.tensor_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          rw [Function.update_of_ne hkm, Matrix.one_apply_ne hkne]
        rw [hM0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have heval_Rm (M : Matrix (Fin 2) (Fin 2) ℂ) (B : Op (Fin 2) (Fin R_len))
      (xL yL : Fin M_mid → Fin 2) (a b : Fin 2) (xR yR : Fin R_len → Fin 2) :
      (Op.site M midFin * Op.embed embR B) (stitch xL a xR) (stitch yL b yR) =
        if xL = yL then M a b * B xR yR else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (stitch xL b xR)]
    · rw [heval_R]
      have hsm : Op.site M midFin (stitch xL a xR) (stitch xL b xR) = M a b := by
        simp only [Op.site, Op.tensor_apply]
        rw [Finset.prod_eq_single midFin]
        · simp [Function.update_self, hst_m]
        · intro k _ hk; rw [Function.update_of_ne hk]
          have hne : k.val ≠ M_mid := fun h => hk (Fin.ext h)
          have hst_eq : stitch xL a xR k = stitch xL b xR k := by
            by_cases h1 : k.val < M_mid <;> simp [stitch, h1, hne]
          rw [hst_eq, Matrix.one_apply_eq]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsm]; by_cases hL : xL = yL <;> simp [hL]
    · intro z _ hz
      by_cases hsite : ∀ k : Fin N, k ≠ midFin → stitch xL a xR k = z k
      · by_cases hzm : z midFin = b
        · exfalso; apply hz; funext k
          by_cases hk : k = midFin
          · subst hk; rw [hzm, hst_m]
          · rw [← hsite k hk]
            have hne : k.val ≠ M_mid := fun h => hk (Fin.ext h)
            by_cases h1 : k.val < M_mid <;> simp [stitch, h1, hne]
        · have hB0 : Op.embed embR B z (stitch yL b yR) = 0 := by
            rw [Op.embed_apply]
            have hnot : ¬ ∀ k : Fin N, (∀ j, embR j ≠ k) → z k = stitch yL b yR k :=
              fun h => hzm (by have := h midFin (fun j hj => hdisj_Rm j 0 hj); rwa [hst_m] at this)
            rw [ite_eq_right hnot]
          rw [hB0, mul_zero]
      · push Not at hsite; obtain ⟨k, hkm, hkne⟩ := hsite
        have hM0 : Op.site M midFin (stitch xL a xR) z = 0 := by
          simp only [Op.site, Op.tensor_apply]
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          rw [Function.update_of_ne hkm, Matrix.one_apply_ne hkne]
        rw [hM0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hstitch_eq (xL yL : Fin M_mid → Fin 2) (a b : Fin 2) (xR yR : Fin R_len → Fin 2) :
      (if a = b ∧ xR = yR then C_L xL yL else 0) +
      (if xL = yL ∧ a = b then C_R xR yR else 0) +
      (if xR = yR then B_L xL yL * Pauli.Z.matrix a b else 0) +
      (if xL = yL then LMat c d a b * B_R xR yR else 0) = 0 := by
    have e := congrFun (congrFun hcomm_zero (stitch xL a xR)) (stitch yL b yR)
    simpa only [Matrix.add_apply, Matrix.zero_apply, heval_L, heval_R, heval_Lm, heval_Rm] using e
  -- 1. (a, b) = (0, 1), xL = yL = 0 => d * B_R = 0 => B_R = 0!
  have hBR : B_R = 0 := by
    ext xR yR
    have e := hstitch_eq (fun _ => 0) (fun _ => 0) 0 1 xR yR
    simp [LMat, Pauli.matrix] at e
    exact e.resolve_left hd
  -- 2. (a, b) = (0, 0) minus (1, 1), xR = yR = 0 => 2 * B_L = 0 => B_L = 0!
  have hBL : B_L = 0 := by
    ext xL yL
    have e0 := hstitch_eq xL yL 0 0 (fun _ => 0) (fun _ => 0)
    have e1 := hstitch_eq xL yL 1 1 (fun _ => 0) (fun _ => 0)
    simp only [hBR, Matrix.zero_apply, mul_zero, ite_self, ite_true, and_true, add_zero,
      Pauli.matrix, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    have h2 : (2 : ℂ) * B_L xL yL = 0 := by linear_combination e0 - e1
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  -- 3. Trace over xR = yR with B_L = B_R = 0 => 2^{R_len} * C_L = 0 => C_L = 0!
  have hCL : C_L = 0 := by
    have htrR : C_R.trace = 0 := by
      dsimp only [C_R]; rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    ext xL yL
    have hsum := Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin R_len → Fin 2))) fun xR _ => by
      have e := hstitch_eq xL yL 0 0 xR xR
      simp only [hBL, hBR, Matrix.zero_apply, zero_mul, mul_zero, ite_self, ite_true,
        and_true, add_zero] at e
      exact e
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hsum
    by_cases hxy : xL = yL
    · subst hxy
      simp only [ite_true] at hsum
      change (Fintype.card (Fin R_len → Fin 2) : ℂ) * C_L xL xL + C_R.trace = 0 at hsum
      rw [htrR, add_zero] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left (by simp)
    · simp only [ite_eq_right hxy, Finset.sum_const_zero, add_zero] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left (by simp)
  -- 4. Plug C_L = B_L = B_R = 0 with xL = yL = 0 => C_R = 0!
  have hCR : C_R = 0 := by
    ext xR yR
    have e := hstitch_eq (fun _ => 0) (fun _ => 0) 0 0 xR yR
    simpa [hCL, hBL, hBR] using e
  exact ⟨μ, Q_L, Q_R, hdecomp, sub_eq_zero.mp hCL, sub_eq_zero.mp hBL, sub_eq_zero.mp hCR, sub_eq_zero.mp hBR⟩

/-! Open-chain reflection and explicit `2×2` swap involution `swapU c d`. -/

private noncomputable def openReflected {N : ℕ} (Q : Op (Fin 2) (Fin N)) : Op (Fin 2) (Fin N) :=
  Op.embed Fin.revPerm.toEmbedding Q

private lemma openReflected_twice {N : ℕ} (Q : Op (Fin 2) (Fin N)) :
    openReflected (openReflected Q) = Q := by
  rw [openReflected, openReflected, Op.embed_embed]
  exact IsingTransverse.embed_eq_self _ (fun i => Fin.rev_rev i) _

private lemma openReflected_mul {N : ℕ} (A B : Op (Fin 2) (Fin N)) :
    openReflected (A * B) = openReflected A * openReflected B :=
  embed_mul_clean Fin.revPerm.toEmbedding A B

private lemma openReflected_commute {N : ℕ} {A B : Op (Fin 2) (Fin N)} (h : Commute A B) :
    Commute (openReflected A) (openReflected B) := by
  rw [Commute, SemiconjBy, ← openReflected_mul, ← openReflected_mul, h.eq]

private lemma openReflected_site {N : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin N) :
    openReflected (Op.site A i) = Op.site A i.rev := by
  rw [openReflected, embed_site]; rfl

private lemma openReflected_local {N k : ℕ} {Q : Op (Fin 2) (Fin N)}
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .openFree N k) :
    openReflected Q ∈ Chain.rangeLE (Fin 2) .openFree N k := by
  induction hQ using Submodule.span_induction with
  | mem u hu =>
    rcases hu with rfl | ⟨m, hm, hk, j, hj, A, rfl⟩
    · simpa [openReflected] using (Chain.one_mem_rangeLE (B := Fin 2) (b := .openFree) (N := N) (k := k))
    · by_cases hm0 : m = 0
      · subst hm0
        have hA_sc : Op.embed (Chain.shift j hm) A =
            A (fun i => i.elim0) (fun i => i.elim0) • (1 : Op (Fin 2) (Fin N)) := by
          ext x y
          simp only [Op.embed_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          have hcond : (∀ i : Fin N, (∀ a : Fin 0, Chain.shift j hm a ≠ i) → x i = y i) ↔ x = y :=
            ⟨fun h => funext fun i => h i (fun a => a.elim0), fun h i _ => congrFun h i⟩
          simp only [hcond]
          split_ifs with hxy
          · rw [mul_one]; congr 1 <;> (funext a; exact a.elim0)
          · rw [mul_zero]
        rw [hA_sc, openReflected, Op.embed_smul, Op.embed_one]
        exact Submodule.smul_mem _ _ Chain.one_mem_rangeLE
      · have hjm : j.val + m ≤ N := by simpa [Boundary.starts] using hj
        let j' : Fin N := ⟨N - j.val - m, by omega⟩
        have hflip : (Chain.shift j hm).trans Fin.revPerm.toEmbedding =
            Fin.revPerm.toEmbedding.trans (Chain.shift j' hm) := by
          apply Function.Embedding.ext; intro a; ext
          have ha := a.isLt
          simp only [Function.Embedding.trans_apply, Chain.shift, Function.Embedding.coeFn_mk,
            Chain.offset, Fin.revPerm_apply, Fin.val_rev, j',
            Nat.mod_eq_of_lt (by omega : j.val + a.val < N),
            Nat.mod_eq_of_lt (by omega : N - j.val - m + (m - (a.val + 1)) < N)]
          omega
        rw [openReflected, Op.embed_embed, hflip, ← Op.embed_embed]
        exact Chain.embed_shift_mem_rangeLE hm hk (by simp [Boundary.starts, j']; omega) _
  | zero => simp [openReflected]
  | add A B _ _ ha hb => simpa only [openReflected, Op.embed_add] using Submodule.add_mem _ ha hb
  | smul a A _ ha => simpa only [openReflected, Op.embed_smul] using Submodule.smul_mem _ a ha

private lemma openReflected_hamiltonian (p : Parameters) (N : ℕ) :
    openReflected (hamiltonian .openFree p N) = hamiltonian .openFree (Reflection.reversed p) N := by
  unfold hamiltonian
  rw [openReflected, Op.embed_add]
  congr 1
  · split_ifs with hN
    · unfold Chain.translationSum
      rw [Op.embed_sum]
      have hflip_bd : Op.embed Fin.revPerm.toEmbedding (bondDensity p) = bondDensity (Reflection.reversed p) := by
        ext x y
        rw [Op.embed_apply, ite_eq_left (fun i h => False.elim (h (Fin.revPerm.symm i) (Fin.revPerm.apply_symm_apply i)))]
        simp only [bondDensity, Reflection.reversed, Matrix.transpose_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, PauliString.toOp, Op.tensor_apply, Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply, Equiv.coe_toEmbedding,
          Fin.revPerm_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have h0 : (0 : Fin 2).rev = 1 := rfl
        have h1 : (1 : Fin 2).rev = 0 := rfl
        rw [h0, h1]; ring
      refine Finset.sum_bij (fun j hj => (⟨N - j.val - 2, by simp [Boundary.starts] at hj; omega⟩ : Fin N))
        (fun j hj => by simp [Boundary.starts] at hj ⊢; omega)
        (fun j₁ h₁ j₂ h₂ h => Fin.ext (by
          simp [Boundary.starts] at h₁ h₂
          have := congrArg Fin.val h; dsimp at this; omega))
        (fun j hj => ⟨⟨N - j.val - 2, by simp [Boundary.starts] at hj; omega⟩,
          by simp [Boundary.starts] at hj ⊢; omega,
          Fin.ext (by simp [Boundary.starts] at hj; dsimp; omega)⟩)
        (fun j hj => by
          have hjm : j.val + 2 ≤ N := by simpa [Boundary.starts] using hj
          rw [Op.embed_embed]
          have hsh : (Chain.shift j hN).trans Fin.revPerm.toEmbedding =
              Fin.revPerm.toEmbedding.trans (Chain.shift ⟨N - j.val - 2, by omega⟩ hN) := by
            apply Function.Embedding.ext; intro a; ext
            have ha := a.isLt
            simp only [Function.Embedding.trans_apply, Chain.shift, Function.Embedding.coeFn_mk,
              Chain.offset, Fin.revPerm_apply, Fin.val_rev,
              Nat.mod_eq_of_lt (by omega : j.val + a.val < N),
              Nat.mod_eq_of_lt (by omega : N - j.val - 2 + (2 - (a.val + 1)) < N)]
            omega
          rw [hsh, ← Op.embed_embed, hflip_bd])
    · simp
  · rw [Op.embed_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Op.embed_smul, Op.embed_sum]
    congr 1
    simp only [embed_site]
    exact Equiv.sum_comp Fin.revPerm (fun j : Fin N => Op.site (axis α).matrix j)

/-- Explicit `2×2` real symmetric involution implementing `swapFrame c d`:
`swapU c d = ((1+c)/r) Z + (d/r) X` where `r = √(2(1+c))` (well-defined whenever `c^2+d^2 = 1, 0 < d`). -/
private noncomputable def swapU (c d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let r := Real.sqrt (2 * (1 + c))
  (((1 + c) / r : ℝ) : ℂ) • Pauli.Z.matrix + ((d / r : ℝ) : ℂ) • Pauli.X.matrix

private lemma swapU_pos {c d : ℝ} (unit : c ^ 2 + d ^ 2 = 1) (hd : 0 < d) : 0 < 1 + c := by
  have hc2 : c ^ 2 < 1 := by nlinarith
  nlinarith

private lemma swapU_props {c d : ℝ} (unit : c ^ 2 + d ^ 2 = 1) (hd : 0 < d) :
    swapU c d * swapU c d = 1 ∧
    swapU c d * Pauli.Z.matrix * swapU c d = LMat c d ∧
    swapU c d * LMat c d * swapU c d = Pauli.Z.matrix ∧
    swapU c d * Pauli.Y.matrix * swapU c d = -Pauli.Y.matrix ∧
    swapU c d * Pauli.X.matrix * swapU c d = ((-c : ℝ) : ℂ) • Pauli.X.matrix + (d : ℂ) • Pauli.Z.matrix := by
  have h1c : 0 < 1 + c := swapU_pos unit hd
  have h2c : 0 < 2 * (1 + c) := by linarith
  have hdef : swapU c d =
      (((1 + c) / Real.sqrt (2 * (1 + c)) : ℝ) : ℂ) • Pauli.Z.matrix +
      ((d / Real.sqrt (2 * (1 + c)) : ℝ) : ℂ) • Pauli.X.matrix := rfl
  have hr_pos : 0 < Real.sqrt (2 * (1 + c)) := Real.sqrt_pos.mpr h2c
  have hr2_real : (Real.sqrt (2 * (1 + c))) ^ 2 = 2 * (1 + c) := Real.sq_sqrt h2c.le
  generalize Real.sqrt (2 * (1 + c)) = r at hdef hr_pos hr2_real
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hr2 : (r : ℂ) ^ 2 = 2 * (1 + (c : ℂ)) := by exact_mod_cast hr2_real
  have hu : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by exact_mod_cast unit
  have hsq : swapU c d * swapU c d = 1 := by
    rw [hdef]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Pauli.matrix, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Fin.zero_eta, Fin.mk_one,
        zero_ne_one, one_ne_zero, ite_true, ite_false];
       field_simp [hrC]; first | ring1 | linear_combination hu - hr2)
  have hZ : swapU c d * Pauli.Z.matrix * swapU c d = LMat c d := by
    rw [hdef]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [LMat, Pauli.matrix, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Fin.zero_eta, Fin.mk_one];
       field_simp [hrC];
       first | linear_combination -(c : ℂ) * hr2 - hu | linear_combination (c : ℂ) * hr2 + hu |
               linear_combination -(d : ℂ) * hr2)
  have hL : swapU c d * LMat c d * swapU c d = Pauli.Z.matrix := by
    rw [← hZ]; simp only [← Matrix.mul_assoc, hsq, one_mul]; rw [Matrix.mul_assoc, hsq, mul_one]
  have hY : swapU c d * Pauli.Y.matrix * swapU c d = -Pauli.Y.matrix := by
    rw [hdef]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Pauli.matrix, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.neg_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Fin.zero_eta, Fin.mk_one];
       field_simp [hrC];
       first | ring1 | linear_combination Complex.I * (hu - hr2) | linear_combination -Complex.I * (hu - hr2))
  have hX : swapU c d * Pauli.X.matrix * swapU c d = ((-c : ℝ) : ℂ) • Pauli.X.matrix + (d : ℂ) • Pauli.Z.matrix := by
    rw [hdef]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Pauli.matrix, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_neg,
        Fin.zero_eta, Fin.mk_one];
       field_simp [hrC];
       first | linear_combination (c : ℂ) * hr2 + hu | linear_combination (d : ℂ) * hr2 |
               linear_combination -(d : ℂ) * hr2)
  exact ⟨hsq, hZ, hL, hY, hX⟩

private lemma conj_swapU_hamiltonian {c d s t g : ℝ} (unit : c ^ 2 + d ^ 2 = 1) (hd : 0 < d) (N : ℕ) :
    IsingMixed.conj (swapU c d) (swapU c d) (hamiltonian .openFree (Reflection.reversed (canonical c d s t g)) N) =
      hamiltonian .openFree (canonical c d t s (-g)) N := by
  obtain ⟨hsq, hZ, hL, hY, hX⟩ := swapU_props unit hd
  have hbd_rev : bondDensity (Reflection.reversed (canonical c d s t g)) =
      (d : ℂ) • PauliWord.matrix (![Pauli.Z, Pauli.X] : PauliWord 2) +
      (c : ℂ) • PauliWord.matrix (![Pauli.Z, Pauli.Z] : PauliWord 2) := by
    simp [bondDensity, Reflection.reversed, canonical, axis, Fin.sum_univ_three, PauliWord.matrix]
  have hbd_new : bondDensity (canonical c d t s (-g)) =
      (d : ℂ) • PauliWord.matrix (![Pauli.X, Pauli.Z] : PauliWord 2) +
      (c : ℂ) • PauliWord.matrix (![Pauli.Z, Pauli.Z] : PauliWord 2) := by
    simp [bondDensity, canonical, axis, Fin.sum_univ_three, PauliWord.matrix]
  have hbd_conj : IsingMixed.conj (swapU c d) (swapU c d)
      (bondDensity (Reflection.reversed (canonical c d s t g))) =
      bondDensity (canonical c d t s (-g)) := by
    rw [hbd_rev, hbd_new, IsingMixed.conj_add, IsingMixed.conj_smul, IsingMixed.conj_smul]
    have hp (a b : Pauli) : IsingMixed.conj (swapU c d) (swapU c d) (PauliWord.matrix (![a, b] : PauliWord 2)) =
        Op.tensor ![swapU c d * a.matrix * swapU c d, swapU c d * b.matrix * swapU c d] := by
      rw [PauliWord.matrix, PauliString.toOp, IsingMixed.conj_tensor]
      congr 1; funext i; fin_cases i <;> rfl
    rw [hp .Z .X, hp .Z .Z, hZ, hX]
    ext x y
    simp only [PauliWord.matrix, PauliString.toOp, Op.tensor_apply, Fin.prod_univ_two,
      Matrix.add_apply, Matrix.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, LMat,
      Complex.ofReal_neg, smul_eq_mul]
    have hu : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by exact_mod_cast unit
    linear_combination (Pauli.X.matrix (x 0) (y 0) * Pauli.Z.matrix (x 1) (y 1) * (d : ℂ) +
      Pauli.Z.matrix (x 0) (y 0) * Pauli.Z.matrix (x 1) (y 1) * (c : ℂ)) * hu
  unfold hamiltonian
  rw [IsingMixed.conj_add]
  congr 1
  · split_ifs with hN
    · simp only [Chain.translationSum, IsingMixed.conj_sum, IsingMixed.conj_embed hsq, hbd_conj]
    · simp
  · simp only [IsingMixed.conj_sum, IsingMixed.conj_smul, IsingMixed.conj_site hsq]
    have hsum_eq (j : Fin N) :
        ∑ α : Fin 3, ((Reflection.reversed (canonical c d s t g)).b α : ℂ) •
          Op.site (swapU c d * (axis α).matrix * swapU c d) j =
        ∑ α : Fin 3, ((canonical c d t s (-g)).b α : ℂ) • Op.site (axis α).matrix j := by
      simp only [Reflection.reversed, canonical, axis, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        hX, hY, hZ, LMat]
      ext x y
      simp only [Op.site, Op.tensor_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hoff : ∀ k, k ≠ j → x k = y k
      · rw [Finset.prod_eq_single j, Finset.prod_eq_single j, Finset.prod_eq_single j,
          Finset.prod_eq_single j, Finset.prod_eq_single j, Finset.prod_eq_single j]
        · simp only [Function.update_self, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
          have hu : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by exact_mod_cast unit
          push_cast
          linear_combination (s : ℂ) * Pauli.Z.matrix (x j) (y j) * hu
        all_goals first | (intro k _ hk; simp [Function.update_of_ne hk, hoff k hk]) | (intro h; exact absurd (Finset.mem_univ _) h)
      · push Not at hoff; obtain ⟨k, hkj, hkne⟩ := hoff
        have h0 (M : Matrix (Fin 2) (Fin 2) ℂ) :
            (∏ l : Fin N, Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j M l (x l) (y l)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (by rw [Function.update_of_ne hkj, Matrix.one_apply_ne hkne])
        rw [h0, h0, h0, h0, h0, h0]; ring
    simp only [Finset.smul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hsum_eq j

private lemma embed_left_mem_rangeLE {M_mid N k : ℕ} (hMN : M_mid ≤ N)
    (embL : Fin M_mid ↪ Fin N) (hemb : ∀ i : Fin M_mid, (embL i).val = i.val)
    {Q : Op (Fin 2) (Fin M_mid)} (hQ : Q ∈ Chain.rangeLE (Fin 2) .openFree M_mid k) :
    Op.embed embL Q ∈ Chain.rangeLE (Fin 2) .openFree N k := by
  induction hQ using Submodule.span_induction with
  | mem u hu =>
    rcases hu with rfl | ⟨m, hm, hk, j, hj, A, rfl⟩
    · simpa using (Chain.one_mem_rangeLE (B := Fin 2) (b := .openFree) (N := N) (k := k))
    · have hjm : j.val + m ≤ M_mid := by simpa [Boundary.starts] using hj
      have hcomp : (Chain.shift j hm).trans embL = Chain.shift (embL j) (le_trans hm hMN) := by
        apply Function.Embedding.ext; intro a; ext
        simp only [Function.Embedding.trans_apply, Chain.shift, Function.Embedding.coeFn_mk,
          Chain.offset, hemb, Nat.mod_eq_of_lt (by omega : j.val + a.val < M_mid),
          Nat.mod_eq_of_lt (by omega : j.val + a.val < N)]
      rw [Op.embed_embed, hcomp]
      exact Chain.embed_shift_mem_rangeLE (le_trans hm hMN) hk (by simp [Boundary.starts, hemb]; omega) A
  | zero => simp
  | add A B _ _ ha hb => rw [Op.embed_add]; exact Submodule.add_mem _ ha hb
  | smul a A _ ha => rw [Op.embed_smul]; exact Submodule.smul_mem _ a ha

/-- Main canonical drop theorem on open chains: for `k ≥ 4`, `N ≥ 4k^2 + 10k + 20`,
`c^2 + d^2 = 1`, `0 < d`, `s ≠ 0`, every open-chain local charge of range at most `k`
lies in `rangeLE .openFree N 3 ⊆ rangeLE .openFree N (k - 1)`. -/
private theorem open_drop_canonical {N k : ℕ} (hk : 4 ≤ k) (hN : 4 * k * k + 10 * k + 20 ≤ N)
    {c d s t g : ℝ} (unit : c ^ 2 + d ^ 2 = 1) (hd : 0 < d) (hs : s ≠ 0)
    (Q : Op (Fin 2) (Fin N))
    (hQ : Chain.IsLocalCharge .openFree k (hamiltonian .openFree (canonical c d s t g) N) Q) :
    Q ∈ Chain.rangeLE (Fin 2) .openFree N (k - 1) := by
  have hd_ne : d ≠ 0 := hd.ne'
  have hN2 : 2 ≤ N := by nlinarith
  -- Step 1: Interior descent to WindowRangeLE Q L R 2
  obtain ⟨L, R, hL, hLR, hRN, hW⟩ :=
    open_descend_to_range_two (by omega) hN c d s t g hd_ne hs hQ.2 hQ.1
  -- Step 2: Subtract lam • H_open(N) to kill all Pauli words touching mid = L + 4
  obtain ⟨lam, hmid_zero⟩ := open_middle_cut_zero hN2 (by omega) hRN c d s t g hd_ne hs hQ.2 hW
  let Q1 := Q - lam • hamiltonian .openFree (canonical c d s t g) N
  have hH_mem : hamiltonian .openFree (canonical c d s t g) N ∈ Chain.rangeLE (Fin 2) .openFree N 2 :=
    hamiltonian_mem_rangeLE .openFree (canonical c d s t g) N
  have hQ1_range : Q1 ∈ Chain.rangeLE (Fin 2) .openFree N k :=
    Submodule.sub_mem _ hQ.1 (Submodule.smul_mem _ lam (Chain.rangeLE_mono (by omega : 2 ≤ k) hH_mem))
  have hQ1_comm : Commute (hamiltonian .openFree (canonical c d s t g) N) Q1 :=
    hQ.2.sub_right ((Commute.refl _).smul_right lam)
  have hW1 : WindowRangeLE Q1 L R 2 := by
    intro w hi hpair
    dsimp only [Q1]
    rw [PauliWord.coeff_sub, PauliWord.coeff_smul, hW w hi hpair,
      coeff_eq_zero_of_not_openSpan hN2 hH_mem w (not_openSpan_of_pair w _ _ hpair.choose_spec.choose_spec.1
        hpair.choose_spec.choose_spec.2.1 hpair.choose_spec.choose_spec.2.2)]
    ring
  -- Step 3: Split Q1 at mid = L + 4 into disjoint left and right open segments
  obtain ⟨μ, Q_L, Q_R, hdecomp, hHL, hLL, hHR, hZR⟩ :=
    open_split_middle (by omega) hL hLR hRN hd_ne hQ1_range hQ1_comm hW1 hmid_zero
  let M_mid := L + 4
  let R_len := N - M_mid - 1
  let embL := leftEmb M_mid N (by dsimp [M_mid]; omega)
  let embR := rightEmb M_mid R_len N (by dsimp [M_mid, R_len]; omega)
  -- Step 4: Right segment has s ≠ 0 => Case 1 gives Q_R = α_R • 1!
  obtain ⟨αR, hQR_eq⟩ := commutant_Z0_scalar_of_s_ne_zero (by omega) c d s t g hd_ne hs Q_R hHR hZR
  -- Step 5: Reflect + swapU left segment => satisfies commutant_Z0_range3 with t' = s ≠ 0!
  let Q_L' := IsingMixed.conj (swapU c d) (swapU c d) (openReflected Q_L)
  obtain ⟨hsq, _, hL_swap, _, _⟩ := swapU_props unit hd
  have hQL'_H : Commute (hamiltonian .openFree (canonical c d t s (-g)) M_mid) Q_L' := by
    rw [← conj_swapU_hamiltonian unit hd M_mid, ← openReflected_hamiltonian]
    exact IsingMixed.commute_conj hsq (openReflected_commute hHL)
  have hQL'_Z : Commute (Op.site Pauli.Z.matrix (⟨0, by omega⟩ : Fin M_mid)) Q_L' := by
    have hsite_eq : IsingMixed.conj (swapU c d) (swapU c d)
        (openReflected (Op.site (LMat c d) (⟨M_mid - 1, by dsimp [M_mid]; omega⟩ : Fin M_mid))) =
        Op.site Pauli.Z.matrix (⟨0, by omega⟩ : Fin M_mid) := by
      rw [openReflected_site, IsingMixed.conj_site hsq, hL_swap]
      congr 1; ext; simp [Fin.val_rev]; omega
    rw [← hsite_eq]
    exact IsingMixed.commute_conj hsq (openReflected_commute hLL)
  have hQL'_mem : Q_L' ∈ Chain.rangeLE (Fin 2) .openFree M_mid 3 :=
    commutant_Z0_range3 (by omega) unit hd_ne (Or.inr hs) Q_L' hQL'_H hQL'_Z
  have hQL_mem : Q_L ∈ Chain.rangeLE (Fin 2) .openFree M_mid 3 := by
    have h1 := IsingMixed.conj_mem_rangeLE hsq hQL'_mem
    rw [IsingMixed.conj_conj hsq] at h1
    have h2 := openReflected_local h1
    rwa [openReflected_twice] at h2
  -- Step 6: Reassemble Q ∈ rangeLE .openFree N 3 ⊆ rangeLE .openFree N (k - 1)!
  have hQ_eq : Q = lam • hamiltonian .openFree (canonical c d s t g) N + μ • 1 +
      Op.embed embL Q_L + αR • 1 := by
    have hQR_emb : Op.embed embR Q_R = αR • 1 := by
      rw [hQR_eq, Op.embed_smul, Op.embed_one]
    have : Q = Q1 + lam • hamiltonian .openFree (canonical c d s t g) N := by dsimp [Q1]; abel
    rw [this, hdecomp, hQR_emb]; abel
  have hQ_mem3 : Q ∈ Chain.rangeLE (Fin 2) .openFree N 3 := by
    rw [hQ_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ lam (Chain.rangeLE_mono (by omega : 2 ≤ 3) hH_mem))
      (Submodule.smul_mem _ μ Chain.one_mem_rangeLE))
      (embed_left_mem_rangeLE (by dsimp [M_mid]; omega) embL (fun _ => rfl) hQL_mem))
      (Submodule.smul_mem _ αR Chain.one_mem_rangeLE)
  exact Chain.rangeLE_mono (by omega : 3 ≤ k - 1) hQ_mem3

/-- Lift `open_drop_canonical` from canonical `(s ≠ 0)` to every `chiralRankOneInPlaneField` parameter
via `rank_one_frame`, `SpinFrame.hamiltonian_in_frame`, `openReflected`, and `swapU`. -/
private theorem open_range_of_canonical {N k : ℕ} (hk : 4 ≤ k) (hN : 4 * k * k + 10 * k + 20 ≤ N)
    (p : Parameters) (hp : chiralRankOneInPlaneField p)
    (Q : Op (Fin 2) (Fin N)) (hQ : Chain.IsLocalCharge .openFree k (hamiltonian .openFree p N) Q) :
    Q ∈ Chain.rangeLE (Fin 2) .openFree N (k - 1) := by
  obtain ⟨O, c, d, s, t, g, r, orth, hand, unit, hd, hr, planar, form⟩ := rank_one_frame p hp
  obtain ⟨S, T, inv, hframe⟩ := SpinFrame.hamiltonian_in_frame p O orth hand
  have hmoved : Chain.IsLocalCharge .openFree k (hamiltonian .openFree (SpinFrame.coordinates p O) N)
      (IsingMixed.conj S T Q) := by
    rw [← hframe .openFree N]; exact IsingMixed.isLocalCharge_conj inv hQ
  rw [form] at hmoved
  have hscaled : hamiltonian .openFree (scaled r (canonical c d s t g)) N =
      (r : ℂ) • hamiltonian .openFree (canonical c d s t g) N := by
    have hbd : bondDensity (scaled r (canonical c d s t g)) = (r : ℂ) • bondDensity (canonical c d s t g) := by
      simp only [bondDensity, scaled, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.smul_sum, smul_smul]
    unfold hamiltonian; rw [smul_add]
    have hf (i : Fin 3) : ((scaled r (canonical c d s t g)).b i : ℂ) = (r : ℂ) * ((canonical c d s t g).b i : ℂ) :=
      Complex.ofReal_mul _ _
    split <;> simp only [hbd, Chain.translationSum, hf, Finset.smul_sum, Op.embed_smul, smul_smul, smul_zero]
  rw [hscaled] at hmoved
  have hunscaled : Commute (hamiltonian .openFree (canonical c d s t g) N) (IsingMixed.conj S T Q) := by
    have hnz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have := hmoved.2.smul_left (r : ℂ)⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at this
  have hphys : Chain.IsLocalCharge .openFree k (hamiltonian .openFree (canonical c d s t g) N)
      (IsingMixed.conj S T Q) := ⟨hmoved.1, hunscaled⟩
  have hdrop : IsingMixed.conj S T Q ∈ Chain.rangeLE (Fin 2) .openFree N (k - 1) := by
    rcases planar with hs | ht
    · exact open_drop_canonical hk hN unit hd hs _ hphys
    · obtain ⟨hsq, _, _, _, _⟩ := swapU_props unit hd
      let P' := IsingMixed.conj (swapU c d) (swapU c d) (openReflected (IsingMixed.conj S T Q))
      have hP'_charge : Chain.IsLocalCharge .openFree k (hamiltonian .openFree (canonical c d t s (-g)) N) P' := by
        rw [← conj_swapU_hamiltonian unit hd N, ← openReflected_hamiltonian]
        exact IsingMixed.isLocalCharge_conj hsq ⟨openReflected_local hphys.1, openReflected_commute hphys.2⟩
      have hP'_drop := open_drop_canonical hk hN unit hd ht P' hP'_charge
      have hback1 := IsingMixed.conj_mem_rangeLE hsq hP'_drop
      rw [IsingMixed.conj_conj hsq] at hback1
      have hback2 := openReflected_local hback1
      rwa [openReflected_twice] at hback2
  have hback := IsingMixed.conj_mem_rangeLE (mul_eq_one_comm.mp inv) hdrop
  rwa [IsingMixed.conj_conj inv Q] at hback

/-- Every `chiralRankOneInPlaneField` open chain has interaction range exactly `2`. -/
private theorem open_interactionRange_chiralRankOne {p : Parameters} (hp : chiralRankOneInPlaneField p) :
    LocalConservedQuantityHierarchy.IsInteractionRange (SpinHalfNearestNeighbor.openFree.family p) 2 := by
  refine ⟨⟨0, fun N _ _ => hamiltonian_mem_rangeLE .openFree p N⟩, ?_⟩
  rintro t ht ⟨M, hev⟩
  have hpos : 0 < p.J.rank := by rw [hp.2.1]; decide
  obtain ⟨a, b, hab⟩ := rank_pos_iff_entry.mp hpos
  let N := max M 3
  have hN2 : 2 ≤ N := by dsimp [N]; omega
  have hN1 : N ∈ (SpinHalfNearestNeighbor.openFree.family p).sizes := by
    change 1 ≤ N; omega
  have hmem : hamiltonian .openFree p N ∈ Chain.rangeLE (Fin 2) .openFree N t :=
    hev N hN1 (le_max_left M 3)
  have hmem1 : hamiltonian .openFree p N ∈ Chain.rangeLE (Fin 2) .openFree N 1 :=
    Chain.rangeLE_mono (by omega : t ≤ 1) hmem
  let z0 : Fin N := ⟨0, by dsimp [N]; omega⟩
  let z1 : Fin N := ⟨1, by dsimp [N]; omega⟩
  let w : PauliWord N := placed z0 (![axis a, axis b] : PauliWord 2)
  have hw0 : w z0 ≠ .I := by
    dsimp [w]; rw [placed_bond_0 z0 (by dsimp [z0, N]; omega)]; exact axis_ne_I_open a
  have hw1 : w z1 ≠ .I := by
    dsimp [w]; rw [placed_bond_1 z0 (by dsimp [z0, N]; omega) _ _ z1 (by dsimp [z0, z1])]; exact axis_ne_I_open b
  have hcoeff0 : w.coeff (hamiltonian .openFree p N) = 0 :=
    coeff_eq_zero_of_not_openSpan (by omega) hmem1 w
      (not_openSpan_of_pair w z0 z1 hw0 hw1 (by simp [z0, z1]))
  have hcoeffJ : w.coeff (hamiltonian .openFree p N) = (p.J a b : ℂ) :=
    coeff_bond_hamiltonian hN2 p z0 (by dsimp [z0, N]; omega) a b
  exact hab (Complex.ofReal_eq_zero.mp (hcoeffJ.symm.trans hcoeff0))

/-- Open-chain `LocalConservedQuantityHierarchy` fails across the entire
`chiralRankOneInPlaneField` domain: every local charge of range `k ≥ 4` collapses to
range at most `3 ≤ k - 1` on open chains of length `N ≥ 4k^2 + 10k + 20`. -/
public theorem openChiralRankOneInPlaneField :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.openFree.chiralRankOneInPlaneField where
  nonempty := by
    let p0 : Parameters := ⟨Matrix.vecMulVec ![1, 0, 0] ![0, 0, 1], ![1, 0, 0]⟩
    refine ⟨p0, ?_, ?_, Or.inr ?_⟩
    · intro hsym
      have h02 := congrFun (congrFun hsym 0) 2
      norm_num [p0, Matrix.vecMulVec, Matrix.transpose_apply] at h02
    · have hle : p0.J.rank ≤ 1 := rank_le_one_iff_minors.mpr fun i₁ i₂ j₁ j₂ => by
        fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
          norm_num [p0, Matrix.vecMulVec]
      have hpos : 0 < p0.J.rank :=
        rank_pos_iff_entry.mpr ⟨0, 2, by norm_num [p0, Matrix.vecMulVec]⟩
      omega
    · intro h
      have e := congrFun h 2
      norm_num [p0, Matrix.vecMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e
  applicable p _ :=
    ⟨le_rfl, fun M => ⟨max 1 M, le_max_left 1 M, le_max_right 1 M⟩,
      fun N _ => hamiltonian_isHermitian .openFree p N,
      2, 0, fun N _ _ => hamiltonian_mem_rangeLE .openFree p N⟩
  satisfies p hp := by
    rintro ⟨r, hr, range, threshold, hr1, hstep, hfam⟩
    have hr2 : r = 2 := by
      have h2 := open_interactionRange_chiralRankOne hp
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h2.2 r hlt hr.1
      · exact hr.2 2 hgt h2.1
    subst hr2
    have hlt12 : range 1 < range 2 := (hstep 1 le_rfl).1
    let k := range 2
    have hk4 : 4 ≤ k := by dsimp [k]; omega
    let N := max (max 2 (threshold 2)) (4 * k * k + 10 * k + 20)
    have hN_size : N ∈ (SpinHalfNearestNeighbor.openFree.family p).sizes := by
      change 1 ≤ N; exact le_trans (by decide : 1 ≤ 2) (le_trans (le_max_left 2 (threshold 2)) (le_max_left _ _))
    obtain ⟨Q, hQ_props, _⟩ := hfam N hN_size
    let idx2 : LocalConservedQuantityHierarchy.Available threshold N :=
      ⟨2, by omega, le_trans (le_max_right 2 (threshold 2)) (le_max_left _ _)⟩
    have hQ2 := hQ_props idx2
    have hdrop : Q idx2 ∈ Chain.rangeLE (Fin 2) .openFree N (k - 1) :=
      open_range_of_canonical hk4 (le_max_right _ _) p hp (Q idx2) hQ2.2.1
    exact hQ2.2.2 hdrop


end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
