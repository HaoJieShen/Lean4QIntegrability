module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Drop
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.InteractionRange
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Reduction
import Mathlib.Tactic.LinearCombination

/-! Open-chain `NoHigherLocalCharges` on `isingMixed`:
1. `open_exists_axis_form` conjugates any `isingMixed` Hamiltonian on `.openFree` to
   `axisHamiltonian .openFree q N` with three nonzero couplings `(J, g, h)`.
2. For any open-chain local charge `Q ∈ rangeLE .openFree N (n + 3)`, `open_window_equation`
   recovers the exact periodic window commutator equations away from the missing closing bond
   at `N - 1` (including both boundary sites `s = 0` and `s = N - (n + 3)` when the probe
   contains a non-identity interior letter separated from the cut).
3. Two-sided sliding eliminates all transverse-endpoint and off-exceptional one-Z / double-Z
   words across 100% of open sites.
4. Two finite-horizon literal-Pauli cascades (with zero ring telescoping) prove
   `(2n + 4) h B = 0` (Chiba IV B) and `(2n + 3) h D = 0` (Chiba IV C), dropping `Q` into
   open range `n + 2` for `N ≥ 3(n + 3) + 4`. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

open Lean4QIntegrability.SpinHalfNearestNeighbor IsingMixed
open Chain (offset shift)

/-! ### Open-chain span predicate and top-coefficient reduction -/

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

private lemma open_reduce_of_top_zero {N k : ℕ} (hk : 1 ≤ k) (hN : k + 1 ≤ N)
    {Q : Op (Fin 2) (Fin N)} (hQ : Q ∈ Chain.rangeLE (Fin 2) .openFree N (k + 1))
    (htop : ∀ (s : Fin N), s.val + (k + 1) ≤ N → ∀ (v : PauliWord (k + 1)),
      v 0 ≠ .I → v (Fin.last k) ≠ .I → (placed s v).coeff Q = 0) :
    Q ∈ Chain.rangeLE (Fin 2) .openFree N k := by
  rw [← PauliWord.reconstruct hQ]
  refine Submodule.sum_mem _ fun w _ => ?_
  by_cases hwk : OpenSpan w k
  · exact Submodule.smul_mem _ _ (openSpan_mem_rangeOpen (by omega) w hwk)
  · suffices hz : w.coeff Q = 0 by rw [hz, zero_smul]; exact Submodule.zero_mem _
    by_cases hwk1 : OpenSpan w (k + 1)
    · rcases hwk1 with hid | ⟨s, hsN, inside⟩
      · exact (hwk (Or.inl hid)).elim
      · have hws : w s ≠ .I := by
          intro hI
          apply hwk
          refine Or.inr ⟨⟨s.val + 1, by omega⟩, by dsimp; omega, fun i hi => ?_⟩
          obtain ⟨d, hd, ed⟩ := inside i hi
          have hd0 : d ≠ 0 := by
            intro h0; subst h0; rw [Chain.offset_zero] at ed; exact hi (ed ▸ hI)
          refine ⟨d - 1, by omega, ?_⟩
          rw [ed]; ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + d < N),
            Nat.mod_eq_of_lt (by omega : s.val + 1 + (d - 1) < N)]; omega
        have hwe : w (offset s k) ≠ .I := by
          intro hI
          apply hwk
          refine Or.inr ⟨s, by omega, fun i hi => ?_⟩
          obtain ⟨d, hd, ed⟩ := inside i hi
          have hdl : d ≠ k := by intro hl; subst hl; exact hi (ed ▸ hI)
          exact ⟨d, by omega, ed⟩
        let v : PauliWord (k + 1) := fun d => w (offset s d.val)
        have hv0 : v 0 ≠ .I := by simpa [v, Chain.offset_zero] using hws
        have hvl : v (Fin.last k) ≠ .I := by simpa [v] using hwe
        have hw_eq : w = placed s v := by
          funext i
          by_cases hmem : (i - s).val < k + 1
          · have he : i = offset s (i - s).val := (offset_relative s i).symm
            conv_rhs => rw [he]
            rw [placed_at s v hN ⟨(i - s).val, hmem⟩]
            exact congrArg w he
          · rw [placed_outside s v i (by omega)]
            by_contra hne
            obtain ⟨d, hd, ed⟩ := inside i hne
            have hrel : (i - s).val = d := by
              rw [ed, relative_offset]; exact Nat.mod_eq_of_lt (by omega)
            omega
        rw [hw_eq]
        exact htop s hsN v hv0 hvl
    · exact coeff_eq_zero_of_not_openSpan hN hQ w hwk1

private lemma rangeOpen_le_periodic {N k : ℕ} {Q : Op (Fin 2) (Fin N)}
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .openFree N k) :
    Q ∈ Chain.rangeLE (Fin 2) .periodic N k := by
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => Submodule.add_mem _ ha hb)
    (fun c _ _ ha => Submodule.smul_mem _ c ha) hQ
  rintro _ (rfl | ⟨m, hmN, hm, j, _, A, rfl⟩)
  · exact Chain.one_mem_rangeLE
  · exact Chain.embed_shift_mem_rangeLE hmN hm (by simp [Boundary.starts]) A

/-! ### Open-chain conservation and window equations -/

private lemma bond_product_eq {N : ℕ} (j : Fin N) :
    Chain.productAt ![Pauli.matrix .Z, Pauli.matrix .Z] j = (bondWord j).matrix := by
  have zz : Pauli.Z.matrix * Pauli.Z.matrix = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Fin.isValue]
  simp only [Chain.productAt, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, Fin.val_zero, Chain.offset_zero, Op.site, Op.tensor_mul]
  apply congrArg Op.tensor
  funext i
  change Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j Pauli.Z.matrix i *
    Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (offset j 1) Pauli.Z.matrix i =
    (bondWord j i).matrix
  unfold bondWord
  generalize offset j 1 = l
  by_cases first : i = j <;> by_cases second : i = l <;>
    subst_vars <;> simp_all [Function.update, show Pauli.I.matrix = 1 by rfl]

private lemma axisHamiltonian_periodic_sub_open (p : AxisParameters) {N : ℕ} (hN : 2 ≤ N) :
    axisHamiltonian .periodic p N - axisHamiltonian .openFree p N =
      (-(p.J : ℂ)) • (bondWord ⟨N - 1, by omega⟩).matrix := by
  classical
  have hstarts1 : Boundary.openFree.starts N 1 = Boundary.periodic.starts N 1 := by
    ext j; simp [Boundary.starts]
  have hstarts2 : Boundary.periodic.starts N 2 =
      insert ⟨N - 1, by omega⟩ (Boundary.openFree.starts N 2) := by
    ext j
    simp only [Boundary.starts, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
      Fin.ext_iff]
    constructor
    · intro _; have := j.isLt; omega
    · intro _; trivial
  have hnotmem : (⟨N - 1, by omega⟩ : Fin N) ∉ Boundary.openFree.starts N 2 := by
    simp [Boundary.starts]; omega
  unfold axisHamiltonian Chain.productSum
  rw [hstarts1, hstarts2, Finset.sum_insert hnotmem, smul_add, ← bond_product_eq]
  abel

private lemma open_conservation_equation {N : ℕ} (hN : 2 ≤ N) {p : AxisParameters}
    {Q : Op (Fin 2) (Fin N)} (hc : Commute (axisHamiltonian .openFree p N) Q) (w : PauliWord N) :
    ∑ j : Fin N, rowAt p (·.coeff Q) w j =
      (p.J : ℂ) * termResponse (·.coeff Q) w (bondWord ⟨N - 1, by omega⟩) := by
  have hcomm : axisHamiltonian .periodic p N * Q - Q * axisHamiltonian .periodic p N =
      (-(p.J : ℂ)) • ((bondWord ⟨N - 1, by omega⟩).matrix * Q -
        Q * (bondWord ⟨N - 1, by omega⟩).matrix) := by
    have hH : axisHamiltonian .periodic p N =
        (-(p.J : ℂ)) • (bondWord ⟨N - 1, by omega⟩).matrix + axisHamiltonian .openFree p N :=
      sub_eq_iff_eq_add.mp (axisHamiltonian_periodic_sub_open p hN)
    rw [hH, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hc.eq, smul_sub]
    abel
  have eq := congrArg w.coeff hcomm
  simp only [hamiltonian_eq_sum, interaction, Matrix.sum_mul, Matrix.mul_sum,
    ← Finset.sum_sub_distrib, PauliWord.coeff_sum, add_mul, mul_add, Matrix.smul_mul,
    Matrix.mul_smul, PauliWord.coeff_sub, PauliWord.coeff_add, PauliWord.coeff_smul] at eq
  have hresp (u : PauliWord N) :
      w.coeff (u.matrix * Q) - w.coeff (Q * u.matrix) = termResponse (·.coeff Q) w u := by
    rw [← PauliWord.coeff_sub, PauliWord.response_eq w u Q, PauliWord.response, termResponse]
  have hlhs : -(∑ j : Fin N, rowAt p (·.coeff Q) w j) =
      (-(p.J : ℂ)) * termResponse (·.coeff Q) w (bondWord ⟨N - 1, by omega⟩) := by
    rw [← Finset.sum_neg_distrib]
    refine Eq.trans ?_ (eq.trans (by rw [hresp]))
    apply Finset.sum_congr rfl
    intro j _
    simp only [rowAt]
    have hb := hresp (bondWord j)
    have hx := hresp (fieldWord j .X)
    have hz := hresp (fieldWord j .Z)
    linear_combination (p.J : ℂ) * hb + (p.g : ℂ) * hx + (p.h : ℂ) * hz
  linear_combination -hlhs

private lemma not_openSpan_of_pair {N k : ℕ} (w : PauliWord N) (a b : Fin N)
    (ha : w a ≠ .I) (hb : w b ≠ .I) (hsep : a.val + k ≤ b.val) : ¬ OpenSpan w k := by
  rintro (hid | ⟨s, hsN, inside⟩)
  · exact ha (hid a)
  · obtain ⟨da, hda, ea⟩ := inside a ha
    obtain ⟨db, hdb, eb⟩ := inside b hb
    have hva : a.val = s.val + da := by
      rw [ea]; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + da < N)]
    have hvb : b.val = s.val + db := by
      rw [eb]; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + db < N)]
    omega

private lemma open_window_equation {N m k : ℕ} {p : AxisParameters} {Q : Op (Fin 2) (Fin N)}
    (hN : 2 ≤ N) (hk : 1 ≤ k) (hmk : m + k ≤ N)
    (hQ : Chain.IsLocalCharge .openFree k (axisHamiltonian .openFree p N) Q)
    (j : Fin N) (w : PauliWord m)
    (ends : ∀ d : Fin m, d.val = 0 ∨ d.val + 1 = m → w d = .I)
    (hwin : j.val + m ≤ N ∨
      (j.val = N - 1 ∧ ∃ a : Fin m, 2 ≤ a.val ∧ w a ≠ .I) ∨
      (j.val + m = N + 1 ∧ ∃ a : Fin m, a.val + 2 < m ∧ w a ≠ .I)) :
    ∑ d : Fin m, rowAt p (fun u => (placed j u).coeff Q) w d = 0 := by
  classical
  have hm : m < N := by omega
  let c (u : PauliWord N) := u.coeff Q
  let e (d : Fin m) := offset j d.val
  let f (i : Fin N) := rowAt p c (placed j w) i
  have inj : Function.Injective e := fun a b h =>
    Fin.ext ((offset_injective j (a.isLt.trans hm) (b.isLt.trans hm)).mp h)
  have hcut : termResponse c (placed j w) (bondWord ⟨N - 1, by omega⟩) = 0 := by
    let lastN : Fin N := ⟨N - 1, by omega⟩
    have hnext : offset lastN 1 = ⟨0, by omega⟩ := by
      ext; simp [lastN, Chain.offset, show N - 1 + 1 = N by omega]
    have hne : lastN ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp [lastN] at this; omega
    rcases hwin with hfit | ⟨hjL, a, ha2, hwa⟩ | ⟨hjR, a, ha2, hwa⟩
    · apply termResponse_zero
      intro i
      by_cases hi : i = lastN ∨ i = ⟨0, by omega⟩
      · left
        rcases hi with rfl | rfl
        · by_cases hlt : (lastN - j).val < m
          · have hrel : (lastN - j).val = N - 1 - j.val := by
              have hjlt : j.val < N := j.isLt
              simp only [Fin.sub_def, lastN]
              rw [show N - j.val + (N - 1) = N + (N - 1 - j.val) by omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by omega)]
            have hlast : (lastN - j).val + 1 = m := by omega
            have he := offset_relative j lastN
            rw [← he, placed_at j w hm.le ⟨(lastN - j).val, hlt⟩]
            exact ends _ (Or.inr hlast)
          · exact placed_outside j w lastN (by omega)
        · by_cases h0 : j.val = 0
          · by_cases hm0 : m = 0
            · exact placed_outside j w ⟨0, by omega⟩ (by omega)
            · have hj0 : j = ⟨0, by omega⟩ := Fin.ext h0
              rw [hj0]
              have hzero_off : (⟨0, by omega⟩ : Fin N) = offset ⟨0, by omega⟩ (⟨0, by omega⟩ : Fin m).val := by
                simp [Chain.offset_zero]
              conv_lhs => arg 3; rw [hzero_off]
              rw [placed_at _ w hm.le ⟨0, by omega⟩]
              exact ends _ (Or.inl rfl)
          · apply placed_outside j w ⟨0, by omega⟩
            have hrel : ((⟨0, by omega⟩ : Fin N) - j).val = N - j.val := by
              have hjlt : j.val < N := j.isLt
              simp only [Fin.sub_def, add_zero, Nat.mod_eq_of_lt (by omega : N - j.val < N)]
            omega
      · right
        push Not at hi
        change (if (decide (i = lastN) ^^ decide (i = offset lastN 1)) then Pauli.Z else Pauli.I) = Pauli.I
        rw [hnext]
        simp only [hi.1, hi.2, decide_false, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
    · have ha_lt : a.val < m := a.isLt
      let u := (placed j w).combine (bondWord lastN)
      have hj_eq : j = lastN := Fin.ext hjL
      have hlast_w : placed j w lastN = .I := by
        rw [hj_eq]
        have hzero_off : lastN = offset lastN (⟨0, by omega⟩ : Fin m).val := by simp [Chain.offset_zero]
        conv_lhs => arg 3; rw [hzero_off]
        rw [placed_at lastN w hm.le ⟨0, by omega⟩]
        exact ends _ (Or.inl rfl)
      have hu_last : u lastN ≠ .I := by
        change (placed j w lastN).combine (bondWord lastN lastN) ≠ .I
        rw [hlast_w, bondWord_start hN lastN]; decide
      have ha_site : offset j a.val = ⟨a.val - 1, by omega⟩ := by
        ext; simp only [Chain.offset, hjL]
        rw [show N - 1 + a.val = N + (a.val - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : a.val - 1 < N)]
      have hia_ne0 : (⟨a.val - 1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hia_neL : (⟨a.val - 1, by omega⟩ : Fin N) ≠ lastN := by
        intro h; have := congrArg Fin.val h; dsimp [lastN] at this; omega
      have hu_a : u ⟨a.val - 1, by omega⟩ ≠ .I := by
        change (placed j w ⟨a.val - 1, by omega⟩).combine (bondWord lastN ⟨a.val - 1, by omega⟩) ≠ .I
        have hbw : bondWord lastN ⟨a.val - 1, by omega⟩ = .I := by
          simp [bondWord, hnext, hia_neL, hia_ne0]
        rw [hbw, ← ha_site, placed_at j w hm.le a]
        cases hwa' : w a <;> simp_all [Pauli.combine]
      have hzero : u.coeff Q = 0 :=
        coeff_eq_zero_of_not_openSpan (by omega) hQ.1 u
          (not_openSpan_of_pair u ⟨a.val - 1, by omega⟩ lastN hu_a hu_last (by dsimp [lastN]; omega))
      rw [termResponse]; change _ * u.coeff Q = 0; rw [hzero, mul_zero]
    · have ha_lt : a.val < m := a.isLt
      let u := (placed j w).combine (bondWord lastN)
      have h0_off : offset j (m - 1) = ⟨0, by omega⟩ := by
        ext; simp [Chain.offset, show j.val + (m - 1) = N by omega]
      have h0_w : placed j w ⟨0, by omega⟩ = .I := by
        rw [← h0_off, placed_at j w hm.le ⟨m - 1, by omega⟩]
        exact ends _ (Or.inr (by dsimp; omega))
      have hu_0 : u ⟨0, by omega⟩ ≠ .I := by
        change (placed j w ⟨0, by omega⟩).combine (bondWord lastN ⟨0, by omega⟩) ≠ .I
        rw [h0_w, ← hnext, bondWord_next hN lastN]; decide
      have ha_site : offset j a.val = ⟨j.val + a.val, by omega⟩ := by
        ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : j.val + a.val < N)]
      have hia_ne0 : (⟨j.val + a.val, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hia_neL : (⟨j.val + a.val, by omega⟩ : Fin N) ≠ lastN := by
        intro h; have := congrArg Fin.val h; dsimp [lastN] at this; omega
      have hu_a : u ⟨j.val + a.val, by omega⟩ ≠ .I := by
        change (placed j w ⟨j.val + a.val, by omega⟩).combine (bondWord lastN ⟨j.val + a.val, by omega⟩) ≠ .I
        have hbw : bondWord lastN ⟨j.val + a.val, by omega⟩ = .I := by
          simp [bondWord, hnext, hia_neL, hia_ne0]
        rw [hbw, ← ha_site, placed_at j w hm.le a]
        cases hwa' : w a <;> simp_all [Pauli.combine]
      have hzero : u.coeff Q = 0 :=
        coeff_eq_zero_of_not_openSpan (by omega) hQ.1 u
          (not_openSpan_of_pair u ⟨0, by omega⟩ ⟨j.val + a.val, by omega⟩ hu_0 hu_a (by dsimp; omega))
      rw [termResponse]; change _ * u.coeff Q = 0; rw [hzero, mul_zero]
  have heq : ∑ i, f i = 0 := by
    have h0 := open_conservation_equation hN hQ.2 (placed j w)
    rw [hcut, mul_zero] at h0
    exact h0
  have succ_rel (i : Fin N) : ((offset i 1) - j).val = ((i - j).val + 1) % N := by
    conv_lhs => rw [← offset_relative j i, offset_add, relative_offset]
  have zero_out (i : Fin N) (hi : m ≤ (i - j).val) : placed j w i = .I :=
    placed_outside j w i hi
  have zero_next (i : Fin N) (hi : m ≤ (i - j).val + 1) : placed j w (offset i 1) = .I := by
    by_cases hb : (i - j).val + 1 < N
    · exact zero_out _ (by simpa [succ_rel, Nat.mod_eq_of_lt hb] using hi)
    · have hlast : (i - j).val + 1 = N := by have := (i - j).isLt; omega
      have hzero : ((offset i 1) - j).val = 0 := by simp [succ_rel, hlast]
      unfold placed
      split
      · exact ends _ (Or.inl hzero)
      · rfl
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) (f := f)] at heq
  · rw [Finset.sum_image inj.injOn] at heq
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) heq
    change _ = rowAt p c (placed j w) (offset j d.val)
    by_cases hd : d.val + 1 < m
    · simp [rowAt, ← placed_bond hm.le j d hd, ← placed_field hm.le j d,
        termResponse_placed hm.le, c]
    · have hlast : d.val + 1 = m := by have := d.isLt; omega
      have hs : (offset d 1).val = 0 := by simp [offset, hlast]
      rw [rowAt_zero _ _ _ _ (ends _ (Or.inr hlast)) (ends _ (Or.inl hs))]
      apply Eq.symm
      apply rowAt_zero
      · rw [placed_at j _ hm.le]; exact ends _ (Or.inr hlast)
      · apply zero_next
        simp [relative_offset, Nat.mod_eq_of_lt (d.isLt.trans hm), hlast]
  · intro i _ hi
    have hr : m ≤ (i - j).val := by
      by_contra! hlt
      exact hi (Finset.mem_image.mpr ⟨⟨_, hlt⟩, Finset.mem_univ _, offset_relative j i⟩)
    exact rowAt_zero _ _ _ _ (zero_out i hr) (zero_next i (by omega))

/-! ### Open-chain Proposition A, endpoint relations, and two-sided sliding -/

private lemma exposed_left_bond {m k : ℕ} (p : AxisParameters) (c : PauliWord m → ℂ)
    (hc : ∀ u, ¬ OpenWithin u k → c u = 0) (w : PauliWord m)
    (rows : ∑ i, rowAt p c w i = 0) (l r prev : Fin m) (sep : l.val + k ≤ r.val)
    (hl : w l = .Z) (hr : Transverse (w r)) (hprev : offset prev 1 = l)
    (hprev_w : w prev = .I) (distinct : prev ≠ l) (_ : l ≠ r) :
    (p.J : ℂ) * termResponse c w (bondWord l) = 0 := by
  have hlI : w l ≠ .I := by simp [hl]
  have hrI : w r ≠ .I := by rcases hr with h | h <;> simp [h]
  have hfield (i : Fin m) (a : Pauli) : termResponse c w (fieldWord i a) = 0 := by
    by_cases h1 : w l ≠ fieldWord i a l
    · by_cases h2 : w r ≠ fieldWord i a r
      · have hn (q : Fin m) (hq : w q ≠ fieldWord i a q) : (w.combine (fieldWord i a)) q ≠ .I := by
          simpa [PauliWord.combine] using hq
        simp [termResponse, ends_force_zero c hc _ l r sep (hn _ h1) (hn _ h2)]
      · push Not at h2
        have hir : i = r := by by_contra ne; simp only [fieldWord, Ne.symm ne, ↓reduceIte] at h2; exact hrI h2
        subst i
        rw [termResponse, (field_phase w r a).1, (field_phase w r a).2, h2]
        simp [fieldWord]
    · push Not at h1
      have hil : i = l := by by_contra ne; simp only [fieldWord, Ne.symm ne, ↓reduceIte] at h1; exact hlI h1
      subst i
      rw [termResponse, (field_phase w l a).1, (field_phase w l a).2, h1]
      simp [fieldWord]
  simp only [rowAt, hfield, mul_zero, add_zero] at rows
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)] at rows
  · exact rows
  · intro i _ hi
    have hdiff_r : w r ≠ bondWord i r := by
      rcases hr with h | h <;> (rw [h]; unfold bondWord; split <;> decide)
    by_cases hp : i = prev
    · subst i
      rw [termResponse, (bond_phase w prev (by simpa [hprev] using distinct)).1,
        (bond_phase w prev (by simpa [hprev] using distinct)).2, hprev, hprev_w, hl]
      simp [Pauli.phase]
    · have ne : offset i 1 ≠ l := fun h =>
        hp ((offset_start_injective 1 i prev).mp (h.trans hprev.symm))
      have hdiff_l : w l ≠ bondWord i l := by simp [hl, bondWord, Ne.symm hi, Ne.symm ne]
      have hn (q : Fin m) (hq : w q ≠ bondWord i q) : (w.combine (bondWord i)) q ≠ .I := by
        simpa [PauliWord.combine] using hq
      simp [termResponse, ends_force_zero c hc _ l r sep (hn _ hdiff_l) (hn _ hdiff_r)]

private lemma open_transverse_endpoints {N k : ℕ} (hk : 2 ≤ k) (hN : 2 * k + 3 ≤ N)
    (p : AxisParameters) (hJ : p.J ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree k (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + k ≤ N) (v : PauliWord k)
    (hv₀ : Transverse (v ⟨0, by omega⟩)) (hv₁ : Transverse (v ⟨k - 1, by omega⟩)) :
    (placed s v).coeff Q = 0 := by
  have : NeZero N := ⟨by omega⟩
  have hQper : Q ∈ Chain.rangeLE (Fin 2) .periodic N k := rangeOpen_le_periodic hQ.1
  have hcomb_twice (a b : Pauli) : (a.combine b).combine b = a := by cases a <;> cases b <;> rfl
  have hh : (p.J : ℂ) ≠ 0 := by exact_mod_cast hJ
  by_cases hroom : s.val + k + 1 ≤ N
  · -- Use exposed_right_bond on `[s - 1, s, ..., s + k, s + k + 1]`
    let m := k + 3
    let l : Fin m := ⟨1, by dsimp [m]; omega⟩
    let t : Fin m := ⟨k, by dsimp [m]; omega⟩
    let r : Fin m := ⟨k + 1, by dsimp [m]; omega⟩
    let j := s - Fin.ofNat N 1
    let u := placed l v
    let w := u.combine (bondWord t)
    let c (a : PauliWord m) := (placed j a).coeff Q
    have hm : m + k ≤ N := by dsimp [m]; omega
    have lv : l.val = 1 := rfl
    have tv : t.val = k := rfl
    have rv : r.val = k + 1 := rfl
    have hin : l.val + k ≤ m := by change 1 + k ≤ k + 3; omega
    have next : offset t 1 = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
    have rn : (offset r 1).val = k + 2 := Nat.mod_eq_of_lt (by change k + 2 < k + 3; omega)
    have tl : t ≠ l := fun h => by have := congrArg Fin.val h; rw [tv, lv] at this; omega
    have rl : r ≠ l := fun h => by have := congrArg Fin.val h; rw [rv, lv] at this; omega
    have tr : t ≠ r := fun h => by have := congrArg Fin.val h; rw [tv, rv] at this; omega
    have outside (i : Fin m) (h : i.val = 0 ∨ k + 1 ≤ i.val) : u i = .I := by
      rw [show u i = placed l v i from rfl, placed_on_interval l v hin]
      split <;> first | rfl | (rename_i hb; rw [lv] at hb; omega)
    have ul : u l = v ⟨0, by omega⟩ := by
      change placed l v l = _
      rw [placed_on_interval l v hin]; simp [lv, show 1 < 1 + k by omega]
    have ut : u t = v ⟨k - 1, by omega⟩ := by
      rw [show u t = placed l v t from rfl, placed_on_interval l v hin]
      simp [lv, tv, show 1 ≤ k by omega, show k < 1 + k by omega]
    have bt : bondWord t t = .Z := by simp [bondWord, next, tr]
    have br : bondWord t r = .Z := by simp [bondWord, next, Ne.symm tr]
    have bl : bondWord t l = .I := by simp [bondWord, next, Ne.symm tl, Ne.symm rl]
    have ur : u r = .I := outside r (Or.inr (by rfl))
    have wr : w r = .Z := by simp [w, PauliWord.combine, br, ur, Pauli.combine]
    have wl : Transverse (w l) := by
      rcases hv₀ with h | h <;> simp [w, PauliWord.combine, bl, ul, h, Pauli.combine, Transverse]
    have wi (i : Fin m) (h : i.val = 0 ∨ k + 2 ≤ i.val) : w i = .I := by
      have ne : i ≠ t := fun e => by have := congrArg Fin.val e; rw [tv] at this; omega
      have nr : i ≠ r := fun e => by have := congrArg Fin.val e; rw [rv] at this; omega
      simp [w, PauliWord.combine, bondWord, next, ne, nr, outside i (by omega), Pauli.combine]
    have hwin : j.val + m ≤ N ∨
        (j.val = N - 1 ∧ ∃ a : Fin m, 2 ≤ a.val ∧ w a ≠ .I) ∨
        (j.val + m = N + 1 ∧ ∃ a : Fin m, a.val + 2 < m ∧ w a ≠ .I) := by
      by_cases hs0 : s.val = 0
      · right; left
        have hjL : j.val = N - 1 := by
          simp [j, Fin.sub_def, hs0, Nat.mod_eq_of_lt (by omega : 1 < N),
            Nat.mod_eq_of_lt (by omega : N - 1 < N)]
        exact ⟨hjL, r, by dsimp [r]; omega, by simp [wr]⟩
      · have hjv : j.val = s.val - 1 := by
          have hs1 : 1 ≤ s.val := by omega
          simp only [j, Fin.sub_def, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 1 < N)]
          rw [show N - 1 + s.val = N + (s.val - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : s.val - 1 < N)]
        by_cases hlast : s.val + k + 1 = N
        · right; right
          exact ⟨by dsimp [m]; omega, l, by rw [lv]; dsimp [m]; omega, by rcases wl with h | h <;> simp [h]⟩
        · left; dsimp [m]; omega
    have rows := open_window_equation (by omega) (by omega) hm hQ j w (fun d hd => wi d (by dsimp [m] at hd; omega)) hwin
    have hc := exposed_right_bond p c (fun a ha => coeff_placed_zero hQper j a (by dsimp [m]; omega) ha)
      w rows l r t (by rw [lv, rv]; omega) wl wr next (wi _ (Or.inr rn.ge))
      (fun h => by have := congrArg Fin.val h; rw [rn, rv] at this; omega)
    have hterm := (mul_eq_zero.mp hc).resolve_left hh
    have hback : w.combine (bondWord t) = u := by funext i; exact hcomb_twice (u i) (bondWord t i)
    have hph : w.phase (bondWord t) - (bondWord t).phase w ≠ 0 := by
      rw [(bond_phase w t (by simpa [next] using tr)).1,
        (bond_phase w t (by simpa [next] using tr)).2, next, wr]
      have wt : Transverse (w t) := by
        rcases hv₁ with h | h <;> simp [w, PauliWord.combine, bt, ut, h, Pauli.combine, Transverse]
      rcases wt with h | h <;> (rw [h]; intro he; have := congrArg Complex.im he; norm_num [Pauli.phase] at this)
    have hcu : c u = 0 := by
      rw [termResponse, hback] at hterm
      exact (mul_eq_zero.mp hterm).resolve_left hph
    have hnested : placed j u = placed s v := by
      have pos : offset j l.val = s := by simp [offset_eq_add, j, l]
      rw [show u = placed l v from rfl, placed_nested j l v hin (by dsimp [m]; omega), pos]
    simpa [c, hnested] using hcu
  · -- Right boundary `s.val + k = N`: use exposed_left_bond on `[s - 2, s - 1, s, ..., s + k - 1, 0]`!
    have hs_eq : s.val + k = N := by omega
    let m := k + 3
    let prev : Fin m := ⟨0, by dsimp [m]; omega⟩
    let l : Fin m := ⟨1, by dsimp [m]; omega⟩
    let a0 : Fin m := ⟨2, by dsimp [m]; omega⟩
    let r : Fin m := ⟨k + 1, by dsimp [m]; omega⟩
    let j : Fin N := ⟨s.val - 2, by omega⟩
    let u := placed a0 v
    let w := u.combine (bondWord l)
    let c (a : PauliWord m) := (placed j a).coeff Q
    have hm : m + k ≤ N := by dsimp [m]; omega
    have hin : a0.val + k ≤ m := by change 2 + k ≤ k + 3; omega
    have hpl : offset prev 1 = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
    have hla : offset l 1 = a0 := Fin.ext (Nat.mod_eq_of_lt a0.isLt)
    have pv : prev.val = 0 := rfl
    have lv : l.val = 1 := rfl
    have a0v : a0.val = 2 := rfl
    have rv : r.val = k + 1 := rfl
    have la_ne : l ≠ a0 := fun h => by have := congrArg Fin.val h; rw [lv, a0v] at this; omega
    have lr_ne : l ≠ r := fun h => by have := congrArg Fin.val h; rw [lv, rv] at this; omega
    have outside (i : Fin m) (h : i.val ≤ 1 ∨ k + 2 ≤ i.val) : u i = .I := by
      rw [show u i = placed a0 v i from rfl, placed_on_interval a0 v hin]
      split <;> first | rfl | (rename_i hb; rw [a0v] at hb; omega)
    have ua0 : u a0 = v ⟨0, by omega⟩ := by
      change placed a0 v a0 = _
      rw [placed_on_interval a0 v hin]; simp [a0v, show 2 < 2 + k by omega]
    have ur : u r = v ⟨k - 1, by omega⟩ := by
      change placed a0 v r = _
      rw [placed_on_interval a0 v hin]
      have h1 : a0.val ≤ r.val ∧ r.val < a0.val + k := by rw [a0v, rv]; omega
      simp only [h1, and_self, dite_true]
      congr 1
    have ul : u l = .I := outside l (Or.inl (by rw [lv]))
    have bl : bondWord l l = .Z := by simp [bondWord, hla, la_ne]
    have ba0 : bondWord l a0 = .Z := by simp [bondWord, hla, Ne.symm la_ne]
    have br : bondWord l r = .I := by
      have ar_ne : r ≠ a0 := fun h => by have := congrArg Fin.val h; rw [a0v, rv] at this; omega
      simp [bondWord, hla, Ne.symm lr_ne, ar_ne]
    have wl : w l = .Z := by simp [w, PauliWord.combine, bl, ul, Pauli.combine]
    have wr : Transverse (w r) := by
      rcases hv₁ with h | h <;> simp [w, PauliWord.combine, br, ur, h, Pauli.combine, Transverse]
    have wi (i : Fin m) (h : i.val = 0 ∨ i.val + 1 = m) : w i = .I := by
      have ne1 : i ≠ l := fun e => by have := congrArg Fin.val e; rw [lv] at this; dsimp [m] at h; omega
      have ne2 : i ≠ a0 := fun e => by have := congrArg Fin.val e; rw [a0v] at this; dsimp [m] at h; omega
      simp [w, PauliWord.combine, bondWord, hla, ne1, ne2, outside i (by dsimp [m] at h; omega), Pauli.combine]
    have hwin : j.val + m ≤ N ∨
        (j.val = N - 1 ∧ ∃ a : Fin m, 2 ≤ a.val ∧ w a ≠ .I) ∨
        (j.val + m = N + 1 ∧ ∃ a : Fin m, a.val + 2 < m ∧ w a ≠ .I) := by
      right; right
      exact ⟨by dsimp [j, m]; omega, l, by rw [lv]; dsimp [m]; omega, by simp [wl]⟩
    have rows := open_window_equation (by omega) (by omega) hm hQ j w wi hwin
    have hc := exposed_left_bond p c (fun a ha => coeff_placed_zero hQper j a (by dsimp [m]; omega) ha)
      w rows l r prev (by rw [lv, rv]; omega) wl wr hpl (wi prev (Or.inl rfl))
      (fun h => by have := congrArg Fin.val h; rw [pv, lv] at this; omega) lr_ne
    have hterm := (mul_eq_zero.mp hc).resolve_left hh
    have hback : w.combine (bondWord l) = u := by funext i; exact hcomb_twice (u i) (bondWord l i)
    have hph : w.phase (bondWord l) - (bondWord l).phase w ≠ 0 := by
      rw [(bond_phase w l (by simpa [hla] using la_ne)).1,
        (bond_phase w l (by simpa [hla] using la_ne)).2, hla, wl]
      have wa0 : Transverse (w a0) := by
        rcases hv₀ with h | h <;> simp [w, PauliWord.combine, ba0, ua0, h, Pauli.combine, Transverse]
      rcases wa0 with h | h <;> (rw [h]; intro he; have := congrArg Complex.im he; norm_num [Pauli.phase] at this)
    have hcu : c u = 0 := by
      rw [termResponse, hback] at hterm
      exact (mul_eq_zero.mp hterm).resolve_left hph
    have hnested : placed j u = placed s v := by
      have pos : offset j a0.val = s := by
        ext; simp [Chain.offset, j, a0, Nat.mod_eq_of_lt (by omega : s.val - 2 + 2 < N)]; omega
      rw [show u = placed a0 v from rfl, placed_nested j a0 v hin (by dsimp [m]; omega), pos]
    simpa [c, hnested] using hcu

private lemma open_lift_endpoint_zero {N m k : ℕ} (hk : 0 < k) (hm : m + k ≤ N)
    {Q : Op (Fin 2) (Fin N)} (hQ : Q ∈ Chain.rangeLE (Fin 2) .openFree N k)
    (P : Pauli → Pauli → Prop)
    (hP : ∀ (s : Fin N), s.val + k ≤ N → ∀ (v : PauliWord k),
      P (v ⟨0, hk⟩) (v ⟨k - 1, by omega⟩) → (placed s v).coeff Q = 0)
    (j : Fin N) (l r : Fin m) (span : l.val + k = r.val + 1) (w : PauliWord m)
    (hl : w l ≠ .I) (hr : w r ≠ .I) (hend : P (w l) (w r)) :
    (placed j w).coeff Q = 0 := by
  by_cases hspan : OpenSpan (placed j w) k
  · rcases hspan with hid | ⟨s, hsN, inside⟩
    · exfalso
      have := hid (offset j l.val)
      rw [placed_at j w (by omega) l] at this
      exact hl this
    · have hl_ne : placed j w (offset j l.val) ≠ .I := by rwa [placed_at j w (by omega) l]
      have hr_ne : placed j w (offset j r.val) ≠ .I := by rwa [placed_at j w (by omega) r]
      obtain ⟨dl, hdl, el⟩ := inside (offset j l.val) hl_ne
      obtain ⟨dr, hdr, er⟩ := inside (offset j r.val) hr_ne
      -- Distance between offset j l and offset j r along the open interval [s, s+k-1] is at most k - 1,
      -- while cyclic distance is r - l = k - 1; hence dl = 0, dr = k - 1, and s = offset j l!
      have hdist : (offset j r.val - offset j l.val).val = k - 1 := by
        have : offset j r.val = offset (offset j l.val) (k - 1) := by
          rw [offset_add, show l.val + (k - 1) = r.val by omega]
        rw [this, relative_offset, Nat.mod_eq_of_lt (by omega)]
      have hdist2 : (offset j r.val - offset j l.val).val = (dr + N - dl) % N := by
        rw [el, er]
        have hvl : (offset s dl).val = s.val + dl := by simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + dl < N)]
        have hvr : (offset s dr).val = s.val + dr := by simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + dr < N)]
        simp only [Fin.sub_def, hvl, hvr]
        congr 1; omega
      have hdl0 : dl = 0 := by
        by_cases hle : dl ≤ dr
        · rw [show dr + N - dl = N + (dr - dl) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega : dr - dl < N)] at hdist2
          omega
        · rw [Nat.mod_eq_of_lt (by omega : dr + N - dl < N)] at hdist2
          omega
      have hdrk : dr = k - 1 := by
        rw [hdl0, show dr + N - 0 = N + dr by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : dr < N)] at hdist2
        omega
      have hs_eq : s = offset j l.val := by rw [el, hdl0, Chain.offset_zero]
      let v : PauliWord k := fun d => placed j w (offset s d.val)
      have hv_eq : placed j w = placed s v := by
        funext i
        by_cases hmem : (i - s).val < k
        · have he : i = offset s (i - s).val := (offset_relative s i).symm
          conv_rhs => rw [he]
          rw [placed_at s v (by omega) ⟨(i - s).val, hmem⟩]
          exact congrArg (placed j w) he
        · rw [placed_outside s v i (by omega)]
          by_contra hne
          obtain ⟨d, hd, ed⟩ := inside i hne
          have hrel : (i - s).val = d := by rw [ed, relative_offset, Nat.mod_eq_of_lt (by omega)]
          omega
      have hv0 : v ⟨0, hk⟩ = w l := by
        simp [v, hs_eq, Chain.offset_zero, placed_at j w (by omega) l]
      have hvl : v ⟨k - 1, by omega⟩ = w r := by
        have : offset s (k - 1) = offset j r.val := by rw [← hdrk, ← er]
        simp [v, this, placed_at j w (by omega) r]
      rw [hv_eq]
      exact hP s hsN v (by rwa [hv0, hvl])
  · exact coeff_eq_zero_of_not_openSpan (by omega) hQ (placed j w) hspan

private lemma open_maximal_field_relation {N k : ℕ} (hk : 2 ≤ k) (hN : 2 * k + 3 ≤ N)
    (p : AxisParameters) (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree k (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + k ≤ N) (v : PauliWord k)
    (vl : Transverse (v ⟨0, by omega⟩)) (vr : Transverse (v ⟨k - 1, by omega⟩)) :
    let c (a : PauliWord k) := (placed s a).coeff Q
    termResponse c v (fieldWord ⟨0, by omega⟩ .X) + termResponse c v (fieldWord ⟨k - 1, by omega⟩ .X) = 0 := by
  have : NeZero N := ⟨by omega⟩
  let m := k + 2
  let l : Fin m := ⟨1, by dsimp [m]; omega⟩
  let r : Fin m := ⟨k, by dsimp [m]; omega⟩
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨k - 1, by omega⟩
  let j := s - Fin.ofNat N 1
  let w := placed l v
  have fit : l.val + k ≤ m := by change 1 + k ≤ k + 2; omega
  have le : k ≤ m := by dsimp [m]; omega
  have la : offset l a.val = l := by simp [a]
  have rb : offset l b.val = r := by
    apply Fin.ext
    change (1 + (k - 1)) % (k + 2) = k
    rw [show 1 + (k - 1) = k by omega, Nat.mod_eq_of_lt (by omega)]
  have ends (i : Fin m) (hi : i.val = 0 ∨ i.val + 1 = m) : w i = .I := by
    change placed l v i = _
    rw [placed_on_interval l v fit]
    split <;> first | rfl | (rename_i h; change 1 ≤ i.val ∧ i.val < 1 + k at h; dsimp [m] at hi; omega)
  have hl : w l = v a := by simpa [la, w] using placed_at l v le a
  have hr : w r = v b := by simpa [rb, w] using placed_at l v le b
  have hlT : Transverse (w l) := hl ▸ vl
  have hrT : Transverse (w r) := hr ▸ vr
  have tneI {x : Pauli} (hx : Transverse x) : x ≠ .I := by rcases hx with h | h <;> simp [h]
  have hwin : j.val + m ≤ N ∨
      (j.val = N - 1 ∧ ∃ d : Fin m, 2 ≤ d.val ∧ w d ≠ .I) ∨
      (j.val + m = N + 1 ∧ ∃ d : Fin m, d.val + 2 < m ∧ w d ≠ .I) := by
    by_cases hs0 : s.val = 0
    · right; left
      have hjL : j.val = N - 1 := by
        simp [j, Fin.sub_def, hs0, Nat.mod_eq_of_lt (by omega : 1 < N),
          Nat.mod_eq_of_lt (by omega : N - 1 < N)]
      exact ⟨hjL, r, by dsimp [r]; omega, tneI hrT⟩
    · have hjv : j.val = s.val - 1 := by
        simp only [j, Fin.sub_def, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 1 < N)]
        rw [show N - 1 + s.val = N + (s.val - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : s.val - 1 < N)]
      by_cases hlast : s.val + k = N
      · right; right
        exact ⟨by dsimp [m]; omega, l, by change 1 + 2 < k + 2; omega, tneI hlT⟩
      · left; dsimp [m]; omega
  let cw (u : PauliWord m) := (placed j u).coeff Q
  have tcomb {x y : Pauli} (hx : Transverse x) (hy : y = .I ∨ y = .Z) : Transverse (x.combine y) := by
    rcases hx with h | h <;> rcases hy with g | g <;> simp [h, g, Transverse, Pauli.combine]
  have vanish (u : PauliWord m) (ul : u l = .I ∨ u l = .Z) (ur : u r = .I ∨ u r = .Z) :
      termResponse cw w u = 0 := by
    have z := open_lift_endpoint_zero (by omega : 0 < k) (by dsimp [m]; omega) hQ.1
      (fun x y => Transverse x ∧ Transverse y)
      (fun s' hs' v' h' => open_transverse_endpoints hk hN p hJ hQ s' hs' v' h'.1 h'.2)
      j l r (by change 1 + k = k + 1; omega) (w.combine u)
      (tneI (tcomb hlT ul)) (tneI (tcomb hrT ur)) ⟨tcomb hlT ul, tcomb hrT ur⟩
    rw [termResponse]; change _ * (placed j (w.combine u)).coeff Q = 0; rw [z, mul_zero]
  have bv (i d : Fin m) : bondWord i d = .I ∨ bondWord i d = .Z := by unfold bondWord; split <;> simp
  have fv (i d : Fin m) : fieldWord i .Z d = .I ∨ fieldWord i .Z d = .Z := by unfold fieldWord; split <;> simp
  have zero (i : Fin m) (hil : i ≠ l) (hir : i ≠ r) :
      (p.g : ℂ) * termResponse cw w (fieldWord i .X) = 0 := by
    rw [vanish _ (Or.inl (by simp [fieldWord, Ne.symm hil])) (Or.inl (by simp [fieldWord, Ne.symm hir])), mul_zero]
  have eq := open_window_equation (by omega) (by omega) (by dsimp [m]; omega) hQ j w ends hwin
  change ∑ i, rowAt p cw w i = 0 at eq
  simp only [rowAt, fun i => vanish _ (bv i l) (bv i r),
    fun i => vanish _ (fv i l) (fv i r), mul_zero, zero_add, add_zero] at eq
  have ne : l ≠ r := fun e => by have := congrArg Fin.val e; change 1 = k at this; omega
  rw [← Finset.sum_subset (Finset.subset_univ {l, r})] at eq
  · simp only [Finset.sum_pair ne] at eq
    have field (i : Fin k) : termResponse cw w (fieldWord (offset l i.val) .X) =
        termResponse (fun u => (placed s u).coeff Q) v (fieldWord i .X) := by
      have pos : offset j l.val = s := by simp [offset_eq_add, j, l]
      rw [← placed_field le, show w = placed l v from rfl, termResponse_placed le]
      simp only [cw, placed_nested j l _ fit (by dsimp [m]; omega : m ≤ N), pos]
    have fa := field a; rw [la] at fa
    have fb := field b; rw [rb] at fb
    rw [fa, fb, ← mul_add] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by exact_mod_cast hg)
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact zero i hi.1 hi.2

private lemma open_zx_endpoints {N k : ℕ} (hk : 2 ≤ k) (hN : 2 * k + 3 ≤ N)
    (p : AxisParameters) (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree k (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + k ≤ N) (v : PauliWord k)
    (ends : (v ⟨0, by omega⟩ = .Z ∧ v ⟨k - 1, by omega⟩ = .X) ∨
            (v ⟨0, by omega⟩ = .X ∧ v ⟨k - 1, by omega⟩ = .Z)) :
    (placed s v).coeff Q = 0 := by
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨k - 1, by omega⟩
  have ne : a ≠ b := fun he => by have := congrArg Fin.val he; change 0 = k - 1 at this; omega
  let c (u : PauliWord k) := (placed s u).coeff Q
  have go (x y : Fin k) (xy : x ≠ y) (hx : v x = .Z) (hy : v y = .X)
      (rel : ∀ w : PauliWord k, Transverse (w x) → Transverse (w y) →
        termResponse c w (fieldWord x .X) + termResponse c w (fieldWord y .X) = 0) :
      c v = 0 := by
    let w := v.combine (fieldWord x .X)
    have wx : w x = .Y := by simp [w, PauliWord.combine, fieldWord, hx, Pauli.combine]
    have wy : w y = .X := by simp [w, PauliWord.combine, fieldWord, Ne.symm xy, hy, Pauli.combine]
    have inv : w.combine (fieldWord x .X) = v := by
      funext i; change ((v i).combine _).combine _ = _
      cases v i <;> cases fieldWord x .X i <;> rfl
    have h := rel w (Or.inr wx) (Or.inl wy)
    simp only [termResponse, (field_phase w x .X).1, (field_phase w x .X).2,
      (field_phase w y .X).1, (field_phase w y .X).2, wx, wy, inv, sub_self, zero_mul, add_zero] at h
    apply (mul_eq_zero.mp h).resolve_left
    intro he; have := congrArg Complex.im he; norm_num [Pauli.phase] at this
  rcases ends with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · exact go a b ne hl hr (fun w h₁ h₂ => open_maximal_field_relation hk hN p hJ hg hQ s hs w h₁ h₂)
  · apply go b a (Ne.symm ne) hr hl
    intro w h₁ h₂; rw [add_comm]
    exact open_maximal_field_relation hk hN p hJ hg hQ s hs w h₂ h₁

private lemma open_yz_antisymmetry {N k : ℕ} (hk : 2 ≤ k) (hN : 2 * k + 3 ≤ N)
    (p : AxisParameters) (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree k (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + k ≤ N) (v : PauliWord k)
    (hl : v ⟨0, by omega⟩ = .Y) (hr : v ⟨k - 1, by omega⟩ = .Y) :
    (placed s (v.combine (fieldWord ⟨0, by omega⟩ .X))).coeff Q =
    -(placed s (v.combine (fieldWord ⟨k - 1, by omega⟩ .X))).coeff Q := by
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨k - 1, by omega⟩
  let c (u : PauliWord k) := (placed s u).coeff Q
  have eq := open_maximal_field_relation hk hN p hJ hg hQ s hs v (Or.inr hl) (Or.inr hr)
  change termResponse c v (fieldWord a .X) + termResponse c v (fieldWord b .X) = 0 at eq
  change v a = .Y at hl
  change v b = .Y at hr
  rw [termResponse, termResponse, (field_phase v a .X).1, (field_phase v a .X).2,
    (field_phase v b .X).1, (field_phase v b .X).2, hl, hr, ← mul_add] at eq
  have ne : Pauli.Y.phase .X - Pauli.X.phase .Y ≠ 0 := by
    intro he; have := congrArg Complex.im he; norm_num [Pauli.phase] at this
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp eq).resolve_left ne)

private lemma open_frame_antisymmetry {N n : ℕ} (hN : 2 * (n + 2) + 3 ≤ N) (p : AxisParameters)
    (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 2) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 2) ≤ N) (middle : PauliWord n) :
    (placed s (frame .Z middle .Y)).coeff Q = -(placed s (frame .Y middle .Z)).coeff Q := by
  let w := frame .Y middle .Y
  have eq := open_yz_antisymmetry (by omega) hN p hJ hg hQ s hs w (frame_first ..) (frame_last ..)
  have lh : PauliWord.combine w (fieldWord 0 .X) = frame .Z middle .Y := combine_field_head .X .Y _
  have rh : PauliWord.combine w (fieldWord (Fin.last (n + 1)) .X) = frame .Y middle .Z := by
    simp only [w, frame_as_snoc, combine_field_last, Pauli.combine]
  change (placed s (PauliWord.combine w (fieldWord 0 .X))).coeff Q =
    -(placed s (PauliWord.combine w (fieldWord (Fin.last (n + 1)) .X))).coeff Q at eq
  rwa [lh, rh] at eq

private lemma open_maximal_bond_relation {N k : ℕ} (hk : 2 ≤ k) (hN : 2 * k + 3 ≤ N)
    (p : AxisParameters) (hJ : p.J ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree k (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (k + 1) ≤ N) (v : PauliWord (k + 1))
    (vl : v 0 = .Z) (vr : v (Fin.last k) = .Z) :
    let c (a : PauliWord (k + 1)) := (placed s a).coeff Q
    termResponse c v (bondWord 0) + termResponse c v (bondWord ⟨k - 1, by omega⟩) = 0 := by
  have : NeZero N := ⟨by omega⟩
  have hQper : Q ∈ Chain.rangeLE (Fin 2) .periodic N k := rangeOpen_le_periodic hQ.1
  let m := k + 3
  let l : Fin m := ⟨1, by dsimp [m]; omega⟩
  let r : Fin m := ⟨k + 1, by dsimp [m]; omega⟩
  let u : Fin m := ⟨0, by dsimp [m]; omega⟩
  let t : Fin m := ⟨k, by dsimp [m]; omega⟩
  let a : Fin (k + 1) := 0
  let b : Fin (k + 1) := ⟨k - 1, by omega⟩
  let j := s - Fin.ofNat N 1
  let w := placed l v
  have fit : l.val + (k + 1) ≤ m := by change 1 + (k + 1) ≤ k + 3; omega
  have le : k + 1 ≤ m := by dsimp [m]; omega
  have la : offset l a.val = l := by simp [a]
  have lt' : offset l b.val = t := by
    apply Fin.ext
    change (1 + (k - 1)) % (k + 3) = k
    rw [show 1 + (k - 1) = k by omega, Nat.mod_eq_of_lt (by omega)]
  have lr : offset l (Fin.last k).val = r := by
    apply Fin.ext
    change (1 + k) % (k + 3) = k + 1
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have ul : offset u 1 = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
  have tr : offset t 1 = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
  have rn : (offset r 1).val = k + 2 := Nat.mod_eq_of_lt (by change k + 2 < k + 3; omega)
  have inside (i : Fin m) (hi : i.val = 0 ∨ i.val + 1 = m) : w i = .I := by
    change placed l v i = _
    rw [placed_on_interval l v fit]
    split <;> first | rfl | (rename_i h; change 1 ≤ i.val ∧ i.val < 1 + (k + 1) at h; dsimp [m] at hi; omega)
  have hl : w l = .Z := (by simpa [la, w] using placed_at l v le a : w l = v a).trans vl
  have hr : w r = .Z := (by rw [← lr]; exact placed_at l v le (Fin.last k) : w r = v (Fin.last k)).trans vr
  have hwin : j.val + m ≤ N ∨
      (j.val = N - 1 ∧ ∃ d : Fin m, 2 ≤ d.val ∧ w d ≠ .I) ∨
      (j.val + m = N + 1 ∧ ∃ d : Fin m, d.val + 2 < m ∧ w d ≠ .I) := by
    by_cases hs0 : s.val = 0
    · right; left
      have hjL : j.val = N - 1 := by
        simp [j, Fin.sub_def, hs0, Nat.mod_eq_of_lt (by omega : 1 < N),
          Nat.mod_eq_of_lt (by omega : N - 1 < N)]
      exact ⟨hjL, r, by dsimp [r]; omega, by simp [hr]⟩
    · have hjv : j.val = s.val - 1 := by
        simp only [j, Fin.sub_def, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 1 < N)]
        rw [show N - 1 + s.val = N + (s.val - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : s.val - 1 < N)]
      by_cases hlast : s.val + (k + 1) = N
      · right; right
        exact ⟨by dsimp [m]; omega, l, by change 1 + 2 < k + 3; omega, by simp [hl]⟩
      · left; dsimp [m]; omega
  have rows := open_window_equation (by omega) (by omega) (by dsimp [m]; omega) hQ j w inside hwin
  let cw (x : PauliWord m) := (placed j x).coeff Q
  have eq := inside_bond_relation p hJ cw (fun x hx => coeff_placed_zero hQper j x (by dsimp [m]; omega) hx)
    w rows l r u t (by change 1 + k ≤ k + 1; omega) hl hr ul tr (inside u (Or.inl rfl))
    (inside _ (Or.inr (by rw [rn])))
    (fun e => by have := congrArg Fin.val e; change 1 = k at this; omega)
    (fun e => by have := congrArg Fin.val e; change 0 = 1 at this; omega)
    (fun e => by have := congrArg Fin.val e; rw [rn] at this; change k + 1 = k + 2 at this; omega)
  have bond (i : Fin (k + 1)) (hi : i.val + 1 < k + 1) :
      termResponse cw w (bondWord (offset l i.val)) =
      termResponse (fun x => (placed s x).coeff Q) v (bondWord i) := by
    have pos : offset j l.val = s := by simp [offset_eq_add, j, l]
    rw [← placed_bond le l i hi, show w = placed l v from rfl, termResponse_placed le]
    simp only [cw, placed_nested j l _ fit (by dsimp [m]; omega : m ≤ N), pos]
  have e₁ := bond a (by change 0 + 1 < k + 1; omega)
  have e₂ := bond b (by change k - 1 + 1 < k + 1; omega)
  rw [la] at e₁; rw [lt'] at e₂; rw [e₁, e₂] at eq
  exact eq

private lemma open_zy_requires_x {N k : ℕ} (hk : 3 ≤ k) (hN : 2 * k + 3 ≤ N)
    (p : AxisParameters) (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree k (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (k + 1) ≤ N) (v : PauliWord k)
    (first : v ⟨0, by omega⟩ = .Z) (second : v ⟨1, by omega⟩ ≠ .X)
    (last : v ⟨k - 1, by omega⟩ = .Y) : (placed s v).coeff Q = 0 := by
  let l : Fin (k + 1) := 0
  let a : Fin (k + 1) := ⟨1, by omega⟩
  let t : Fin (k + 1) := ⟨k - 1, by omega⟩
  let r := Fin.last k
  let u := placed l v
  let w := u.combine (bondWord t)
  let c (x : PauliWord (k + 1)) := (placed s x).coeff Q
  have fit : l.val + k ≤ k + 1 := by change 0 + k ≤ k + 1; omega
  have la : offset l 1 = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  have tr : offset t 1 = r := by
    apply Fin.ext; change (k - 1 + 1) % (k + 1) = k
    rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt (by omega)]
  have lt' : l ≠ t := fun e => by have := congrArg Fin.val e; change 0 = k - 1 at this; omega
  have at' : a ≠ t := fun e => by have := congrArg Fin.val e; change 1 = k - 1 at this; omega
  have lr : l ≠ r := fun e => by have := congrArg Fin.val e; change 0 = k at this; omega
  have ar : a ≠ r := fun e => by have := congrArg Fin.val e; change 1 = k at this; omega
  have la' : l ≠ a := fun e => by have := congrArg Fin.val e; change 0 = 1 at this; omega
  have tr' : t ≠ r := fun e => by have := congrArg Fin.val e; change k - 1 = k at this; omega
  have value (i : Fin (k + 1)) (h : i.val < k) : u i = v ⟨i.val, h⟩ := by
    change placed l v i = _; rw [placed_on_interval l v fit]; simp [l, h]
  have ul : u l = .Z := (value l (by change 0 < k; omega)).trans first
  have ua : u a = v ⟨1, by omega⟩ := value a (by change 1 < k; omega)
  have ut : u t = .Y := (value t (by change k - 1 < k; omega)).trans last
  have ur : u r = .I := by change placed l v r = _; rw [placed_on_interval l v fit]; simp [r, l]
  have wl : w l = .Z := by simp [w, PauliWord.combine, ul, bondWord, tr, lt', lr, Pauli.combine]
  have wr : w r = .Z := by simp [w, PauliWord.combine, ur, bondWord, tr, tr'.symm, Pauli.combine]
  have wt : w t = .X := by simp [w, PauliWord.combine, ut, bondWord, tr, tr', Pauli.combine]
  have wa : w a = v ⟨1, by omega⟩ := by
    have ident (x : Pauli) : x.combine .I = x := by cases x <;> rfl
    simp [w, PauliWord.combine, ua, bondWord, tr, at', ar, ident]
  have eq := open_maximal_bond_relation (by omega : 2 ≤ k) hN p hJ hQ s hs w wl wr
  change termResponse c w (bondWord l) + termResponse c w (bondWord t) = 0 at eq
  have left : termResponse c w (bondWord l) = 0 := by
    have ne : l ≠ offset l 1 := by simpa [la] using la'
    have h := bond_phase w l ne
    rw [termResponse, h.1, h.2, la, wl, wa]
    cases h₁ : v ⟨1, by omega⟩ with
    | I => simp [Pauli.phase]
    | Z => simp [Pauli.phase]
    | X => exact (second h₁).elim
    | Y =>
      let z := w.combine (bondWord l)
      have za : z a = .X := by simp [z, PauliWord.combine, bondWord, la, la'.symm, wa, h₁, Pauli.combine]
      have zr : z r = .Z := by simp [z, PauliWord.combine, bondWord, la, lr.symm, ar.symm, wr, Pauli.combine]
      have hz := open_lift_endpoint_zero (by omega : 0 < k) (by omega : (k + 1) + k ≤ N) hQ.1
        (fun x y => (x = .Z ∧ y = .X) ∨ (x = .X ∧ y = .Z))
        (fun site hsite word he => open_zx_endpoints (by omega) hN p hJ hg hQ site hsite word he)
        s a r (by change 1 + k = k + 1; omega) z (by simp [za]) (by simp [zr]) (Or.inr ⟨za, zr⟩)
      change _ * (placed s z).coeff Q = 0
      rw [hz, mul_zero]
  rw [left, zero_add] at eq
  have ne : t ≠ offset t 1 := by simpa [tr] using tr'
  have h := bond_phase w t ne
  have back : w.combine (bondWord t) = u := by
    funext i; change ((u i).combine _).combine _ = _; cases u i <;> cases bondWord t i <;> rfl
  rw [termResponse, h.1, h.2, tr, wt, wr, back] at eq
  have hph : Pauli.X.phase .Z * Pauli.Z.phase .Z - Pauli.Z.phase .X * Pauli.Z.phase .Z ≠ 0 := by
    intro he; have := congrArg Complex.im he; norm_num [Pauli.phase] at this
  have hcu : c u = 0 := (mul_eq_zero.mp eq).resolve_left hph
  have hnested : placed s u = placed s v := by
    rw [show u = placed l v from rfl, placed_nested s l v fit (by omega)]; simp [l]
  simpa [c, hnested] using hcu

private lemma open_yz_requires_x {N k : ℕ} (hk : 3 ≤ k) (hN : 2 * k + 3 ≤ N)
    (p : AxisParameters) (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree k (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs1 : 1 ≤ s.val) (hs2 : s.val + k ≤ N) (v : PauliWord k)
    (first : v ⟨0, by omega⟩ = .Y) (prev : v ⟨k - 2, by omega⟩ ≠ .X)
    (last : v ⟨k - 1, by omega⟩ = .Z) : (placed s v).coeff Q = 0 := by
  let sp : Fin N := ⟨s.val - 1, by omega⟩
  have hsp : offset sp 1 = s := by
    ext; simp [sp, Chain.offset, Nat.mod_eq_of_lt (by omega : s.val - 1 + 1 < N)]; omega
  let l : Fin (k + 1) := 0
  let a : Fin (k + 1) := ⟨1, by omega⟩
  let b : Fin (k + 1) := ⟨k - 1, by omega⟩
  let r := Fin.last k
  let u := placed a v
  let w := u.combine (bondWord l)
  let c (x : PauliWord (k + 1)) := (placed sp x).coeff Q
  have fit : a.val + k ≤ k + 1 := by change 1 + k ≤ k + 1; omega
  have la : offset l 1 = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  have br : offset b 1 = r := by
    apply Fin.ext; change (k - 1 + 1) % (k + 1) = k
    rw [show k - 1 + 1 = k by omega, Nat.mod_eq_of_lt (by omega)]
  have la' : l ≠ a := fun e => by have := congrArg Fin.val e; change 0 = 1 at this; omega
  have lb' : l ≠ b := fun e => by have := congrArg Fin.val e; change 0 = k - 1 at this; omega
  have ab' : a ≠ b := fun e => by have := congrArg Fin.val e; change 1 = k - 1 at this; omega
  have lr' : l ≠ r := fun e => by have := congrArg Fin.val e; change 0 = k at this; omega
  have ar' : a ≠ r := fun e => by have := congrArg Fin.val e; change 1 = k at this; omega
  have br' : b ≠ r := fun e => by have := congrArg Fin.val e; change k - 1 = k at this; omega
  have value (i : Fin (k + 1)) (h : 1 ≤ i.val) : u i = v ⟨i.val - 1, by omega⟩ := by
    change placed a v i = _
    rw [placed_on_interval a v fit]
    have h1 : a.val ≤ i.val ∧ i.val < a.val + k := by dsimp [a]; omega
    simp only [h1, and_self, dite_true]; congr 1
  have ul : u l = .I := by change placed a v l = _; rw [placed_on_interval a v fit]; simp [a, l]
  have ua : u a = .Y := (value a (by dsimp [a]; omega)).trans first
  have ub : u b = v ⟨k - 2, by omega⟩ := value b (by dsimp [b]; omega)
  have ur : u r = .Z := (value r (by dsimp [r]; omega)).trans last
  have wl : w l = .Z := by simp [w, PauliWord.combine, ul, bondWord, la, la', Pauli.combine]
  have wa : w a = .X := by simp [w, PauliWord.combine, ua, bondWord, la, la'.symm, Pauli.combine]
  have wb : w b = v ⟨k - 2, by omega⟩ := by
    have ident (x : Pauli) : x.combine .I = x := by cases x <;> rfl
    simp [w, PauliWord.combine, ub, bondWord, la, lb'.symm, ab'.symm, ident]
  have wr : w r = .Z := by simp [w, PauliWord.combine, ur, bondWord, la, lr'.symm, ar'.symm, Pauli.combine]
  have eq := open_maximal_bond_relation (by omega : 2 ≤ k) hN p hJ hQ sp (by dsimp [sp]; omega) w wl wr
  change termResponse c w (bondWord l) + termResponse c w (bondWord b) = 0 at eq
  have right : termResponse c w (bondWord b) = 0 := by
    have ne : b ≠ offset b 1 := by simpa [br] using br'
    have h := bond_phase w b ne
    rw [termResponse, h.1, h.2, br, wb, wr]
    cases h₁ : v ⟨k - 2, by omega⟩ with
    | I => simp [Pauli.phase]
    | Z => simp [Pauli.phase]
    | X => exact (prev h₁).elim
    | Y =>
      let z := w.combine (bondWord b)
      have zl : z l = .Z := by simp [z, PauliWord.combine, bondWord, br, lb', lr', wl, Pauli.combine]
      have zb : z b = .X := by simp [z, PauliWord.combine, bondWord, br, br', wb, h₁, Pauli.combine]
      have hz := open_lift_endpoint_zero (by omega : 0 < k) (by omega : (k + 1) + k ≤ N) hQ.1
        (fun x y => (x = .Z ∧ y = .X) ∨ (x = .X ∧ y = .Z))
        (fun site hsite word he => open_zx_endpoints (by omega) hN p hJ hg hQ site hsite word he)
        sp l b (by change 0 + k = k - 1 + 1; omega) z (by simp [zl]) (by simp [zb]) (Or.inl ⟨zl, zb⟩)
      change _ * (placed sp z).coeff Q = 0
      rw [hz, mul_zero]
  rw [right, add_zero] at eq
  have ne : l ≠ offset l 1 := by simpa [la] using la'
  have h := bond_phase w l ne
  have back : w.combine (bondWord l) = u := by
    funext i; change ((u i).combine _).combine _ = _; cases u i <;> cases bondWord l i <;> rfl
  rw [termResponse, h.1, h.2, la, wl, wa, back] at eq
  have hph : Pauli.Z.phase .Z * Pauli.X.phase .Z - Pauli.Z.phase .Z * Pauli.Z.phase .X ≠ 0 := by
    intro he; have := congrArg Complex.im he; norm_num [Pauli.phase] at this
  have hcu : c u = 0 := (mul_eq_zero.mp eq).resolve_left hph
  have hnested : placed sp u = placed s v := by
    rw [show u = placed a v from rfl, placed_nested sp a v fit (by omega), show a.val = 1 from rfl, hsp]
  simpa [c, hnested] using hcu

private lemma open_rotation_nonX {N n : ℕ} (hN : 2 * (n + 3) + 3 ≤ N)
    (F : Fin N → PauliWord (n + 1) → ℂ)
    (head_zero : ∀ s : Fin N, s.val + (n + 4) ≤ N → ∀ xs, xs 0 ≠ .X → F s xs = 0)
    (tail_zero : ∀ s : Fin N, 1 ≤ s.val → s.val + (n + 3) ≤ N → ∀ xs, xs (Fin.last n) ≠ .X → F s xs = 0)
    (step : ∀ s : Fin N, s.val + (n + 4) ≤ N → ∀ xs : PauliWord n,
      F s (Fin.cons .X xs) = F (offset s 1) (Fin.snoc xs .X))
    (s : Fin N) (hs : s.val + (n + 3) ≤ N) (middle : PauliWord (n + 1)) (i : Fin (n + 1))
    (diff : middle i ≠ .X) : F s middle = 0 := by
  have descend_right (d : ℕ) (hd : d < n + 1) (j : Fin N) (hj : j.val + d + (n + 4) ≤ N)
      (xs : PauliWord (n + 1)) (h : xs ⟨d, hd⟩ ≠ .X) : F j xs = 0 := by
    induction d generalizing j xs with
    | zero => exact head_zero j (by omega) xs h
    | succ d ih =>
      by_cases hx : xs 0 = .X
      · have shape : xs = Fin.cons .X (Fin.tail xs) := by simpa [hx] using (Fin.cons_self_tail xs).symm
        have move := step j (by omega) (Fin.tail xs)
        rw [← shape] at move
        have hoff : (offset j 1).val = j.val + 1 := by
          simp [Chain.offset, Nat.mod_eq_of_lt (by omega : j.val + 1 < N)]
        refine move.trans (ih (by omega) (offset j 1) (by omega) (Fin.snoc (Fin.tail xs) .X) ?_)
        have hit : d < n := by omega
        change (Fin.snoc (Fin.tail xs) Pauli.X : PauliWord (n + 1)) (⟨d, hit⟩ : Fin n).castSucc ≠ Pauli.X
        rw [Fin.snoc_castSucc]; exact h
      · exact head_zero j (by omega) xs hx
  have descend_left (d : ℕ) (hd : d < n + 1) (j : Fin N) (hj1 : d + 1 ≤ j.val)
      (hj2 : j.val + (n + 3) ≤ N) (xs : PauliWord (n + 1)) (h : xs ⟨n - d, by omega⟩ ≠ .X) :
      F j xs = 0 := by
    induction d generalizing j xs with
    | zero =>
      exact tail_zero j (by omega) hj2 xs (by convert h using 2; ext; simp)
    | succ d ih =>
      by_cases hx : xs (Fin.last n) = .X
      · have shape : xs = Fin.snoc (Fin.init xs) .X := by
          simpa [hx] using (Fin.snoc_init_self xs).symm
        let jp : Fin N := ⟨j.val - 1, by omega⟩
        have hjp : offset jp 1 = j := by
          ext; simp [jp, Chain.offset, Nat.mod_eq_of_lt (by omega : j.val - 1 + 1 < N)]; omega
        have move := (step jp (by dsimp [jp]; omega) (Fin.init xs)).symm
        rw [hjp, ← shape] at move
        refine move.trans (ih (by omega) jp (by dsimp [jp]; omega) (by dsimp [jp]; omega)
          (Fin.cons .X (Fin.init xs)) ?_)
        have hidx : (⟨n - d, by omega⟩ : Fin (n + 1)) = (⟨n - (d + 1), by omega⟩ : Fin n).succ := by
          ext; dsimp; omega
        rw [hidx, Fin.cons_succ]
        exact h
      · exact tail_zero j (by omega) hj2 xs hx
  by_cases hright : s.val + i.val + (n + 4) ≤ N
  · exact descend_right i.val i.isLt s hright middle diff
  · have hleft : (n - i.val) + 1 ≤ s.val := by have := i.isLt; omega
    exact descend_left (n - i.val) (by omega) s hleft hs middle (by
      convert diff using 2; ext; dsimp; have := i.isLt; omega)

private lemma open_rotation_constant {N n : ℕ}
    (F : Fin N → PauliWord (n + 1) → ℂ)
    (step : ∀ s : Fin N, s.val + (n + 4) ≤ N → ∀ xs : PauliWord n,
      F s (Fin.cons .X xs) = F (offset s 1) (Fin.snoc xs .X))
    (s t : Fin N) (hs : s.val + (n + 3) ≤ N) (ht : t.val + (n + 3) ≤ N) :
    F s (fun _ => .X) = F t (fun _ => .X) := by
  let xs : PauliWord n := fun _ => .X
  have left : Fin.cons .X xs = fun _ : Fin (n + 1) => Pauli.X := by
    funext d; refine Fin.cases ?_ (fun _ => ?_) d <;> simp [xs]
  have right : Fin.snoc xs .X = fun _ : Fin (n + 1) => Pauli.X := by
    funext d; refine Fin.lastCases ?_ (fun _ => ?_) d <;> simp [xs]
  have move (k : ℕ) (hk : k + (n + 4) ≤ N) :
      F ⟨k, by omega⟩ (fun _ => .X) = F ⟨k + 1, by omega⟩ (fun _ => .X) := by
    have h := step ⟨k, by omega⟩ (by dsimp; omega) xs
    have hoff : offset (⟨k, by omega⟩ : Fin N) 1 = ⟨k + 1, by omega⟩ := by
      ext; simp [Chain.offset, Nat.mod_eq_of_lt (by omega : k + 1 < N)]
    simpa only [left, right, hoff] using h
  have eq0 : ∀ k (hk : k + (n + 3) ≤ N),
      F ⟨k, by omega⟩ (fun _ => .X) = F ⟨0, by omega⟩ (fun _ => .X) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; exact (move k (by omega)).symm.trans (ih (by omega))
  have hs0 := eq0 s.val hs
  have ht0 := eq0 t.val ht
  exact hs0.trans ht0.symm

private lemma open_oneZ_transfer {N n : ℕ} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 4) ≤ N) (middle : PauliWord n) :
    (placed s (frame .Z (Fin.cons .X middle) .Y)).coeff Q =
      (placed (offset s 1) (frame .Z (Fin.snoc middle .X) .Y)).coeff Q := by
  let l : Fin (n + 4) := 0
  let a := (0 : Fin (n + 3)).succ
  let b := (Fin.last (n + 2)).castSucc
  let r := Fin.last (n + 3)
  let w : PauliWord (n + 4) := Fin.cons .Z (Fin.cons .X (Fin.snoc (Fin.snoc middle .X) .Z))
  have ws : w = Fin.snoc (Fin.snoc (Fin.cons .Z (Fin.cons .X middle)) .X) .Z := by
    simp only [w, Fin.cons_snoc_eq_snoc_cons]
  have la : offset l 1 = a := Fin.ext (Nat.mod_eq_of_lt (by change 1 < n + 4; omega))
  have br : offset b 1 = r := Fin.ext (Nat.mod_eq_of_lt (by change n + 3 < n + 4; omega))
  have dla : l ≠ a := fun e => by have := congrArg Fin.val e; change 0 = 1 at this; omega
  have dbr : b ≠ r := fun e => by have := congrArg Fin.val e; change n + 2 = n + 3 at this; omega
  have wl : w l = .Z := by simp [w, l]
  have wa : w a = .X := by simp [w, a]
  have wb : w b = .X := by rw [ws]; simp [b]
  have wr : w r = .Z := by rw [ws]; simp [r]
  have eq := open_maximal_bond_relation (by omega) hN p hJ hQ s hs w wl wr
  let c (v : PauliWord (n + 4)) := (placed s v).coeff Q
  change termResponse c w (bondWord l) + termResponse c w (bondWord b) = 0 at eq
  have le : PauliWord.combine w (bondWord l) = Fin.cons .I (frame .Y (Fin.snoc middle .X) .Z) :=
    combine_bond_head .Z .X _
  have re : PauliWord.combine w (bondWord b) = Fin.snoc (frame .Z (Fin.cons .X middle) .Y) .I := by
    rw [ws, show b = (Fin.last (n + 2)).castSucc from rfl, combine_bond_last]
    simp only [frame_as_snoc, Pauli.combine]
  have phl := bond_phase w l (by simpa [la] using dla)
  have phr := bond_phase w b (by simpa [br] using dbr)
  rw [termResponse, termResponse, phl.1, phl.2, phr.1, phr.2, la, br, wl, wa, wb, wr, le, re] at eq
  change _ * (placed s (Fin.cons .I (frame .Y (Fin.snoc middle .X) .Z))).coeff Q +
    _ * (placed s (Fin.snoc (frame .Z (Fin.cons .X middle) .Y) .I)).coeff Q = 0 at eq
  rw [placed_cons_I s _ (by omega) (by omega), placed_snoc_I s _ (by omega)] at eq
  have ne : Pauli.X.phase .Z - Pauli.Z.phase .X ≠ 0 := by
    intro he; have := congrArg Complex.im he; norm_num [Pauli.phase] at this
  simp only [show Pauli.Z.phase .Z = 1 from rfl, one_mul, mul_one, ← mul_add] at eq
  have sumzero := (mul_eq_zero.mp eq).resolve_left ne
  have hs1 : (offset s 1).val + (n + 3) ≤ N := by
    simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + 1 < N)]; omega
  rw [open_frame_antisymmetry (n := n + 1) (by omega) p hJ hg hQ (offset s 1) hs1]
  apply eq_neg_of_add_eq_zero_left
  rwa [add_comm] at sumzero

private lemma open_oneZ_nonX_zero {N n : ℕ} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 3) ≤ N) (middle : PauliWord (n + 1)) (i : Fin (n + 1))
    (diff : middle i ≠ .X) : (placed s (frame .Z middle .Y)).coeff Q = 0 := by
  apply open_rotation_nonX hN (fun s xs => (placed s (frame .Z xs .Y)).coeff Q) _ _
    (open_oneZ_transfer hN p hJ hg hQ) s hs middle i diff
  · intro j hj xs hxs
    apply open_zy_requires_x (by omega) hN p hJ hg hQ j hj _ (frame_first ..) _ (frame_last ..)
    change frame .Z xs .Y (0 : Fin (n + 2)).succ ≠ .X
    simpa [frame] using hxs
  · intro j hj1 hj2 xs hxs
    rw [open_frame_antisymmetry (n := n + 1) (by omega) p hJ hg hQ j hj2]
    have h0 := open_yz_requires_x (by omega) hN p hJ hg hQ j hj1 hj2 (frame .Y xs .Z)
      (frame_first ..) (by
        have hidx : (⟨n + 3 - 2, by omega⟩ : Fin (n + 3)) = (Fin.last n).castSucc.succ := by
          ext; dsimp; omega
        rw [hidx]; simpa [frame] using hxs) (frame_last ..)
    simp [h0]

private lemma open_oneZ_site_independent {N n : ℕ} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s t : Fin N) (hs : s.val + (n + 3) ≤ N) (ht : t.val + (n + 3) ≤ N) :
    (placed s (pureWord n .Z .Y)).coeff Q = (placed t (pureWord n .Z .Y)).coeff Q :=
  open_rotation_constant (fun s xs => (placed s (frame .Z xs .Y)).coeff Q)
    (open_oneZ_transfer hN p hJ hg hQ) s t hs ht

private lemma open_oneZ_other_zero {N n : ℕ} (hN : 2 * (n + 3) + 3 ≤ N) (p : AxisParameters)
    (hJ : p.J ≠ 0) (hg : p.g ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 3) ≤ N) (v : PauliWord (n + 3))
    (h : (v 0 = .Z ∧ Transverse (v (Fin.last (n + 2))) ∧ v ≠ pureWord n .Z .Y) ∨
         (Transverse (v 0) ∧ v (Fin.last (n + 2)) = .Z ∧ v ≠ pureWord n .Y .Z)) :
    (placed s v).coeff Q = 0 := by
  let xs : PauliWord (n + 1) := Fin.init (Fin.tail v)
  have eq : frame (v 0) xs (v (Fin.last (n + 2))) = v := split_frame v
  rcases h with ⟨hl, hr, hne⟩ | ⟨hl, hr, hne⟩
  · rcases hr with hx | hy
    · exact open_zx_endpoints (by omega) hN p hJ hg hQ s hs v (Or.inl ⟨hl, hx⟩)
    · rw [hl, hy] at eq
      have diff : ∃ i, xs i ≠ .X := by
        by_contra! hall
        exact hne (eq.symm.trans (congrArg (fun q : PauliWord (n + 1) => frame .Z q .Y) (funext hall)))
      obtain ⟨i, hi⟩ := diff
      rw [← eq]; exact open_oneZ_nonX_zero hN p hJ hg hQ s hs xs i hi
  · rcases hl with hx | hy
    · exact open_zx_endpoints (by omega) hN p hJ hg hQ s hs v (Or.inr ⟨hx, hr⟩)
    · rw [hy, hr] at eq
      have diff : ∃ i, xs i ≠ .X := by
        by_contra! hall
        exact hne (eq.symm.trans (congrArg (fun q : PauliWord (n + 1) => frame .Y q .Z) (funext hall)))
      obtain ⟨i, hi⟩ := diff
      rw [← eq]
      have h0 := open_oneZ_nonX_zero hN p hJ hg hQ s hs xs i hi
      rw [open_frame_antisymmetry (n := n + 1) (by omega) p hJ hg hQ s hs xs] at h0
      exact neg_eq_zero.mp h0

/-! ### Open-chain `open_row`, `maximal_row`, and finite-horizon Chiba IV B (`B = 0`) -/

private lemma open_open_row {N m k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k) (hmk : (m + 4) + k ≤ N)
    (p : AxisParameters) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree k (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs1 : 1 ≤ s.val) (hs2 : s.val + (m + 3) ≤ N) (v : PauliWord (m + 2))
    (outside : ∀ (j : Fin N) (u : PauliWord (m + 4)) (a b : Fin (m + 4)), a.val + (m + 2) = b.val →
      ((u a = .Z ∧ u b = v (Fin.last (m + 1))) ∨ (u a = v 0 ∧ u b = .Z)) →
      (placed j u).coeff Q = 0) :
    let c (u : PauliWord (m + 2)) := (placed s u).coeff Q
    (∑ i : Fin (m + 1), (p.J : ℂ) * termResponse c v (bondWord i.castSucc)) +
    (∑ i : Fin (m + 2), ((p.g : ℂ) * termResponse c v (fieldWord i .X) +
      (p.h : ℂ) * termResponse c v (fieldWord i .Z))) = 0 := by
  have : NeZero N := ⟨by omega⟩
  let wlen := m + 4
  let l : Fin wlen := ⟨1, by dsimp [wlen]; omega⟩
  let r : Fin wlen := ⟨m + 2, by dsimp [wlen]; omega⟩
  let edge : Fin wlen := Fin.last (m + 3)
  let j : Fin N := ⟨s.val - 1, by omega⟩
  let w := placed l v
  let c (u : PauliWord (m + 2)) := (placed s u).coeff Q
  let cc (u : PauliWord wlen) := (placed j u).coeff Q
  have fit : l.val + (m + 2) ≤ wlen := by change 1 + (m + 2) ≤ m + 4; omega
  have le : m + 2 ≤ wlen := by dsimp [wlen]; omega
  have pos : offset j l.val = s := by
    ext; simp [j, l, Chain.offset, Nat.mod_eq_of_lt (by omega : s.val - 1 + 1 < N)]; omega
  have atRight : offset l (Fin.last (m + 1)).val = r := by
    apply Fin.ext; change (1 + (m + 1)) % (m + 4) = m + 2
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have re : offset r 1 = edge := Fin.ext (Nat.mod_eq_of_lt edge.isLt)
  have ol : offset (0 : Fin wlen) 1 = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
  have zero_w : w 0 = .I := by change placed l v 0 = _; rw [placed_on_interval l v fit]; simp [l]
  have edge_w : w edge = .I := by
    change placed l v edge = _; rw [placed_on_interval l v fit]
    exact dite_eq_right (by change ¬ (1 ≤ m + 3 ∧ m + 3 < 1 + (m + 2)); omega)
  have wl : w l = v 0 := by simpa [w] using placed_at l v le 0
  have wr : w r = v (Fin.last (m + 1)) := by rw [← atRight]; exact placed_at l v le _
  have row := open_window_equation hN (by omega) (m := wlen) (by dsimp [wlen]; omega) hQ j w (by
    intro i hi
    rcases hi with h | h
    · exact (Fin.ext h : i = 0) ▸ zero_w
    · have eq : i = edge := Fin.ext (by change i.val = m + 3; dsimp [wlen] at h; omega)
      exact eq ▸ edge_w) (Or.inl (by dsimp [j, wlen]; omega))
  change ∑ i, rowAt p cc w i = 0 at row
  have liftTerm (u : PauliWord (m + 2)) : termResponse cc w (placed l u) = termResponse c v u := by
    rw [show w = placed l v from rfl, termResponse_placed le]
    simp only [cc, c, placed_nested j l _ fit (by dsimp [wlen]; omega : wlen ≤ N), pos]
  have field (i : Fin (m + 2)) (a : Pauli) :
      termResponse cc w (fieldWord (offset l i.val) a) = termResponse c v (fieldWord i a) := by
    rw [← placed_field le]; exact liftTerm _
  have bond (i : Fin (m + 1)) : termResponse cc w (bondWord (offset l i.val)) =
      termResponse c v (bondWord i.castSucc) := by
    have rhs := liftTerm (bondWord i.castSucc)
    rwa [placed_bond le l i.castSucc (by change i.val + 1 < m + 2; have := i.isLt; omega)] at rhs
  have ghost : offset edge 1 = 0 := by apply Fin.ext; simp [edge, offset, wlen]
  have final : rowAt p cc w edge = 0 := rowAt_zero p cc w edge edge_w (ghost ▸ zero_w)
  have zero_fields (a : Pauli) : termResponse cc w (fieldWord 0 a) = 0 := by
    rw [termResponse, (field_phase w 0 a).1, (field_phase w 0 a).2, zero_w]
    cases a <;> simp [Pauli.phase]
  have leftBond : termResponse cc w (bondWord 0) = 0 := by
    have rl : r ≠ l := fun e => by have := congrArg Fin.val e; change m + 2 = 1 at this; omega
    have ro : r ≠ 0 := fun e => by have := congrArg Fin.val e; change m + 2 = 0 at this; omega
    have lo : l ≠ 0 := fun e => by have := congrArg Fin.val e; change 1 = 0 at this; omega
    have z := outside j (w.combine (bondWord 0)) 0 r (by change 0 + (m + 2) = m + 2; omega) (Or.inl ⟨
      by simp [PauliWord.combine, zero_w, bondWord, ol, lo.symm, Pauli.combine],
      by simp only [PauliWord.combine, bondWord, ol, ro, rl, decide_false, Bool.xor_self, wr]
         cases v (Fin.last (m + 1)) <;> rfl⟩)
    change cc (w.combine (bondWord 0)) = 0 at z
    simp [termResponse, z]
  have rightBond : termResponse cc w (bondWord r) = 0 := by
    have lr : l ≠ r := fun e => by have := congrArg Fin.val e; change 1 = m + 2 at this; omega
    have er : edge ≠ r := fun e => by have := congrArg Fin.val e; change m + 3 = m + 2 at this; omega
    have el : l ≠ edge := fun e => by have := congrArg Fin.val e; change 1 = m + 3 at this; omega
    have z := outside j (w.combine (bondWord r)) l edge (by change 1 + (m + 2) = m + 3; omega) (Or.inr ⟨
      by simp only [PauliWord.combine, bondWord, re, lr, el, decide_false, Bool.xor_self, wl]
         cases v 0 <;> rfl,
      by simp [PauliWord.combine, edge_w, bondWord, re, er, Pauli.combine]⟩)
    change cc (w.combine (bondWord r)) = 0 at z
    simp [termResponse, z]
  have start : rowAt p cc w 0 = 0 := by simp [rowAt, leftBond, zero_fields]
  let f (i : Fin (m + 2)) := (p.g : ℂ) * termResponse c v (fieldWord i .X) +
    (p.h : ℂ) * termResponse c v (fieldWord i .Z)
  let d (i : Fin (m + 1)) := (p.J : ℂ) * termResponse c v (bondWord i.castSucc)
  have last : rowAt p cc w r = f (Fin.last (m + 1)) := by
    have h := field (Fin.last (m + 1))
    rw [atRight] at h
    simp only [rowAt, rightBond, mul_zero, zero_add, h, f]
  have mid (i : Fin (m + 1)) : rowAt p cc w (offset l i.val) = d i + f i.castSucc := by
    have fg := field i.castSucc
    change ∀ a, termResponse cc w (fieldWord (offset l i.val) a) = _ at fg
    simp [rowAt, bond, fg, d, f, add_assoc]
  have place (i : Fin (m + 2)) : offset l i.val = i.castSucc.succ := by
    apply Fin.ext; change (1 + i.val) % (m + 4) = i.val + 1
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]; omega
  rw [Fin.sum_univ_succ] at row
  change rowAt p cc w 0 + (∑ i : Fin (m + 3), rowAt p cc w i.succ) = 0 at row
  rw [Fin.sum_univ_castSucc, start, zero_add] at row
  change (∑ i : Fin (m + 2), rowAt p cc w i.castSucc.succ) + rowAt p cc w edge = 0 at row
  simp only [← place, final, add_zero] at row
  rw [Fin.sum_univ_castSucc, atRight, last] at row
  change (∑ i : Fin (m + 1), rowAt p cc w (offset l i.val)) + f (Fin.last (m + 1)) = 0 at row
  simp only [mid, Finset.sum_add_distrib, add_assoc, ← Fin.sum_univ_castSucc] at row
  exact row

/-- `open_maximal_row` holds at EVERY open site `s` (`s.val + (n + 2) ≤ N`), including both
boundaries `s = 0` and `s = N - (n + 2)`! -/
private lemma open_maximal_row {N n : ℕ} (hN : 2 * (n + 2) + 3 ≤ N) (p : AxisParameters)
    {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 2) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 2) ≤ N) (v : PauliWord (n + 2))
    (hl : v 0 ≠ .I) (hr : v (Fin.last (n + 1)) ≠ .I) :
    let c (u : PauliWord (n + 2)) := (placed s u).coeff Q
    (∑ i : Fin (n + 1), (p.J : ℂ) * termResponse c v (bondWord i.castSucc)) +
    (∑ i : Fin (n + 2), ((p.g : ℂ) * termResponse c v (fieldWord i .X) +
      (p.h : ℂ) * termResponse c v (fieldWord i .Z))) = 0 := by
  have : NeZero N := ⟨by omega⟩
  have hQper : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2) := rangeOpen_le_periodic hQ.1
  let wlen := n + 4
  let l : Fin wlen := ⟨1, by dsimp [wlen]; omega⟩
  let r : Fin wlen := ⟨n + 2, by dsimp [wlen]; omega⟩
  let edge : Fin wlen := Fin.last (n + 3)
  let j := s - Fin.ofNat N 1
  let w := placed l v
  let c (u : PauliWord (n + 2)) := (placed s u).coeff Q
  let cc (u : PauliWord wlen) := (placed j u).coeff Q
  have fit : l.val + (n + 2) ≤ wlen := by change 1 + (n + 2) ≤ n + 4; omega
  have le : n + 2 ≤ wlen := by dsimp [wlen]; omega
  have pos : offset j l.val = s := by simp [offset_eq_add, j, l]
  have atRight : offset l (Fin.last (n + 1)).val = r := by
    apply Fin.ext; change (1 + (n + 1)) % (n + 4) = n + 2
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have re : offset r 1 = edge := Fin.ext (Nat.mod_eq_of_lt edge.isLt)
  have ol : offset (0 : Fin wlen) 1 = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
  have zero_w : w 0 = .I := by change placed l v 0 = _; rw [placed_on_interval l v fit]; simp [l]
  have edge_w : w edge = .I := by
    change placed l v edge = _; rw [placed_on_interval l v fit]
    exact dite_eq_right (by change ¬ (1 ≤ n + 3 ∧ n + 3 < 1 + (n + 2)); omega)
  have wl : w l = v 0 := by simpa [w] using placed_at l v le 0
  have wr : w r = v (Fin.last (n + 1)) := by rw [← atRight]; exact placed_at l v le _
  have hwin : j.val + wlen ≤ N ∨
      (j.val = N - 1 ∧ ∃ d : Fin wlen, 2 ≤ d.val ∧ w d ≠ .I) ∨
      (j.val + wlen = N + 1 ∧ ∃ d : Fin wlen, d.val + 2 < wlen ∧ w d ≠ .I) := by
    by_cases hs0 : s.val = 0
    · right; left
      have hjL : j.val = N - 1 := by
        simp [j, Fin.sub_def, hs0, Nat.mod_eq_of_lt (by omega : 1 < N),
          Nat.mod_eq_of_lt (by omega : N - 1 < N)]
      exact ⟨hjL, r, by dsimp [r]; omega, by rwa [wr]⟩
    · have hjv : j.val = s.val - 1 := by
        simp only [j, Fin.sub_def, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : 1 < N)]
        rw [show N - 1 + s.val = N + (s.val - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega : s.val - 1 < N)]
      by_cases hlast : s.val + (n + 2) = N
      · right; right
        exact ⟨by dsimp [wlen]; omega, l, by change 1 + 2 < n + 4; omega, by rwa [wl]⟩
      · left; dsimp [wlen]; omega
  have row := open_window_equation (by omega) (by omega) (m := wlen) (by dsimp [wlen]; omega) hQ j w (by
    intro i hi
    rcases hi with h | h
    · exact (Fin.ext h : i = 0) ▸ zero_w
    · have eq : i = edge := Fin.ext (by change i.val = n + 3; dsimp [wlen] at h; omega)
      exact eq ▸ edge_w) hwin
  change ∑ i, rowAt p cc w i = 0 at row
  have liftTerm (u : PauliWord (n + 2)) : termResponse cc w (placed l u) = termResponse c v u := by
    rw [show w = placed l v from rfl, termResponse_placed le]
    simp only [cc, c, placed_nested j l _ fit (by dsimp [wlen]; omega : wlen ≤ N), pos]
  have field (i : Fin (n + 2)) (a : Pauli) :
      termResponse cc w (fieldWord (offset l i.val) a) = termResponse c v (fieldWord i a) := by
    rw [← placed_field le]; exact liftTerm _
  have bond (i : Fin (n + 1)) : termResponse cc w (bondWord (offset l i.val)) =
      termResponse c v (bondWord i.castSucc) := by
    have rhs := liftTerm (bondWord i.castSucc)
    rwa [placed_bond le l i.castSucc (by change i.val + 1 < n + 2; have := i.isLt; omega)] at rhs
  have ghost : offset edge 1 = 0 := by apply Fin.ext; simp [edge, offset, wlen]
  have final : rowAt p cc w edge = 0 := rowAt_zero p cc w edge edge_w (ghost ▸ zero_w)
  have zero_fields (a : Pauli) : termResponse cc w (fieldWord 0 a) = 0 := by
    rw [termResponse, (field_phase w 0 a).1, (field_phase w 0 a).2, zero_w]
    cases a <;> simp [Pauli.phase]
  have leftBond : termResponse cc w (bondWord 0) = 0 := by
    have rl : r ≠ l := fun e => by have := congrArg Fin.val e; change n + 2 = 1 at this; omega
    have ro : r ≠ 0 := fun e => by have := congrArg Fin.val e; change n + 2 = 0 at this; omega
    have lo : l ≠ 0 := fun e => by have := congrArg Fin.val e; change 1 = 0 at this; omega
    have z : cc (w.combine (bondWord 0)) = 0 :=
      ends_force_zero cc (fun x hx => coeff_placed_zero hQper j x (by dsimp [wlen]; omega) hx)
        (w.combine (bondWord 0)) 0 r (by change 0 + (n + 2) ≤ n + 2; omega)
        (by simp [PauliWord.combine, zero_w, bondWord, ol, lo.symm, Pauli.combine])
        (by simp only [PauliWord.combine, bondWord, ol, ro, rl, decide_false, Bool.xor_self, wr]
            cases h : v (Fin.last (n + 1)) <;> simp_all [Pauli.combine])
    simp [termResponse, z]
  have rightBond : termResponse cc w (bondWord r) = 0 := by
    have lr : l ≠ r := fun e => by have := congrArg Fin.val e; change 1 = n + 2 at this; omega
    have er : edge ≠ r := fun e => by have := congrArg Fin.val e; change n + 3 = n + 2 at this; omega
    have el : l ≠ edge := fun e => by have := congrArg Fin.val e; change 1 = n + 3 at this; omega
    have z : cc (w.combine (bondWord r)) = 0 :=
      ends_force_zero cc (fun x hx => coeff_placed_zero hQper j x (by dsimp [wlen]; omega) hx)
        (w.combine (bondWord r)) l edge (by change 1 + (n + 2) ≤ n + 3; omega)
        (by simp only [PauliWord.combine, bondWord, re, lr, el, decide_false, Bool.xor_self, wl]
            cases h : v 0 <;> simp_all [Pauli.combine])
        (by simp [PauliWord.combine, edge_w, bondWord, re, er, Pauli.combine])
    simp [termResponse, z]
  have start : rowAt p cc w 0 = 0 := by simp [rowAt, leftBond, zero_fields]
  let f (i : Fin (n + 2)) := (p.g : ℂ) * termResponse c v (fieldWord i .X) +
    (p.h : ℂ) * termResponse c v (fieldWord i .Z)
  let d (i : Fin (n + 1)) := (p.J : ℂ) * termResponse c v (bondWord i.castSucc)
  have last : rowAt p cc w r = f (Fin.last (n + 1)) := by
    have h := field (Fin.last (n + 1))
    rw [atRight] at h
    simp only [rowAt, rightBond, mul_zero, zero_add, h, f]
  have mid (i : Fin (n + 1)) : rowAt p cc w (offset l i.val) = d i + f i.castSucc := by
    have fg := field i.castSucc
    change ∀ a, termResponse cc w (fieldWord (offset l i.val) a) = _ at fg
    simp [rowAt, bond, fg, d, f, add_assoc]
  have place (i : Fin (n + 2)) : offset l i.val = i.castSucc.succ := by
    apply Fin.ext; change (1 + i.val) % (n + 4) = i.val + 1
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]; omega
  rw [Fin.sum_univ_succ] at row
  change rowAt p cc w 0 + (∑ i : Fin (n + 3), rowAt p cc w i.succ) = 0 at row
  rw [Fin.sum_univ_castSucc, start, zero_add] at row
  change (∑ i : Fin (n + 2), rowAt p cc w i.castSucc.succ) + rowAt p cc w edge = 0 at row
  simp only [← place, final, add_zero] at row
  rw [Fin.sum_univ_castSucc, atRight, last] at row
  change (∑ i : Fin (n + 1), rowAt p cc w (offset l i.val)) + f (Fin.last (n + 1)) = 0 at row
  simp only [mid, Finset.sum_add_distrib, add_assoc, ← Fin.sum_univ_castSucc] at row
  exact row

/-! ### Helper word constructors for the finite-horizon cascades -/

private def oneY {m : ℕ} (j : Fin m) : PauliWord m :=
  Function.update (fun _ => .X) j .Y

private lemma oneY_self {m : ℕ} (j : Fin m) : oneY j j = .Y := by simp [oneY]
private lemma oneY_ne {m : ℕ} {j i : Fin m} (h : i ≠ j) : oneY j i = .X := by simp [oneY, h]

private lemma combine_Z_zero_of_transverse {m : ℕ} (c : PauliWord m → ℂ)
    (v : PauliWord m) (i : Fin m) (hi : i ≠ offset i 1)
    (h1 : Transverse (v i)) (h2 : Transverse (v (offset i 1))) :
    termResponse c v (bondWord i) = 0 := by
  rw [termResponse, (bond_phase v i hi).1, (bond_phase v i hi).2]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp [h1, h2, Pauli.phase]

private lemma termResponse_field_X_eq_zero_of_X {m : ℕ} (c : PauliWord m → ℂ)
    (v : PauliWord m) (i : Fin m) (h : v i = .X) :
    termResponse c v (fieldWord i .X) = 0 := by
  rw [termResponse, (field_phase v i .X).1, (field_phase v i .X).2, h]; simp [Pauli.phase]

private lemma termResponse_field_Z_eq_zero_of_Z {m : ℕ} (c : PauliWord m → ℂ)
    (v : PauliWord m) (i : Fin m) (h : v i = .Z) :
    termResponse c v (fieldWord i .Z) = 0 := by
  rw [termResponse, (field_phase v i .Z).1, (field_phase v i .Z).2, h]; simp [Pauli.phase]

private lemma frame_combine_field_interior {m : ℕ} (a b : Pauli) (mid : PauliWord m)
    (i : Fin m) (q : Pauli) :
    (frame a mid b).combine (fieldWord i.castSucc.succ q) =
      frame a (Function.update mid i ((mid i).combine q)) b := by
  have ident (x : Pauli) : x.combine .I = x := by cases x <;> rfl
  funext k
  refine Fin.cases ?_ (fun k' => ?_) k
  · have hne : (0 : Fin (m + 2)) ≠ i.castSucc.succ := Ne.symm (Fin.succ_ne_zero _)
    simp [frame, PauliWord.combine, fieldWord, hne, ident]
  · refine Fin.lastCases ?_ (fun k'' => ?_) k'
    · have hne : (Fin.last m).succ ≠ i.castSucc.succ :=
        fun h => Fin.castSucc_ne_last i (Fin.succ_injective _ h).symm
      change (frame a mid b (Fin.last m).succ).combine (fieldWord i.castSucc.succ q (Fin.last m).succ) =
        frame a (Function.update mid i ((mid i).combine q)) b (Fin.last m).succ
      simp only [frame, Fin.cons_succ, Fin.snoc_last, fieldWord, hne, ↓reduceIte, ident]
    · by_cases hk : k'' = i
      · subst hk; simp [frame, PauliWord.combine, fieldWord]
      · have hne : k''.castSucc.succ ≠ i.castSucc.succ := fun h =>
          hk (Fin.castSucc_injective _ (Fin.succ_injective _ h))
        simp [frame, PauliWord.combine, fieldWord, hne, hk, ident]

private lemma oneY_tail_zero {m : ℕ} : Fin.tail (oneY (0 : Fin (m + 1))) = fun _ => .X := by
  funext t; simp [Fin.tail, oneY]

private lemma oneY_tail_succ {m : ℕ} (k : Fin m) : Fin.tail (oneY k.succ) = oneY k := by
  funext t; by_cases ht : t = k <;> simp [Fin.tail, oneY, ht]

private lemma oneY_init_castSucc {m : ℕ} (k : Fin m) : Fin.init (oneY k.castSucc) = oneY k := by
  funext t; by_cases ht : t = k <;> simp [Fin.init, oneY, ht]

private lemma oneY_init_last {m : ℕ} : Fin.init (oneY (Fin.last m)) = fun _ => .X := by
  funext t; simp [Fin.init, oneY, Fin.castSucc_ne_last]

private lemma oneY_combine_Z_self {m : ℕ} (j : Fin m) :
    Function.update (oneY j) j ((oneY j j).combine .Z) = fun _ => .X := by
  funext i; by_cases h : i = j <;> simp [oneY, h, Pauli.combine]

private lemma frame_eq_cons_cons {m : ℕ} (a b : Pauli) (mid : PauliWord (m + 1)) :
    frame a mid b = Fin.cons a (Fin.cons (mid 0) (Fin.snoc (Fin.tail mid) b)) := by
  funext i
  refine Fin.cases (by simp [frame]) (fun i' => ?_) i
  refine Fin.cases (by simp [frame]) (fun i'' => ?_) i'
  refine Fin.lastCases (by simp [frame]) (fun t => ?_) i''
  simp only [frame, Fin.cons_succ]
  have h1 : (Fin.snoc mid b : PauliWord (m + 2)) t.succ.castSucc = mid t.succ := by rw [Fin.snoc_castSucc]
  have h2 : (Fin.snoc (Fin.tail mid) b : PauliWord (m + 1)) t.castSucc = Fin.tail mid t := by rw [Fin.snoc_castSucc]
  rw [show t.castSucc.succ = t.succ.castSucc by ext; rfl, h1, h2]
  rfl

private lemma frame_eq_snoc_snoc {m : ℕ} (a b : Pauli) (mid : PauliWord (m + 1)) :
    frame a mid b = Fin.snoc (Fin.snoc (Fin.cons a (Fin.init mid)) (mid (Fin.last m))) b := by
  funext i
  refine Fin.lastCases (by simp [frame]) (fun i' => ?_) i
  refine Fin.lastCases ?_ (fun i'' => ?_) i'
  · have h1 : (Fin.snoc (Fin.snoc (Fin.cons a (Fin.init mid)) (mid (Fin.last m))) b : PauliWord (m + 3))
        (Fin.last (m + 1)).castSucc = mid (Fin.last m) := by
      rw [Fin.snoc_castSucc, Fin.snoc_last]
    rw [h1, show (Fin.last (m + 1)).castSucc = (Fin.last m).castSucc.succ by ext; rfl]
    simp [frame]
  · refine Fin.cases (by simp [frame]) (fun t => ?_) i''
    have h1 : (Fin.snoc (Fin.snoc (Fin.cons a (Fin.init mid)) (mid (Fin.last m))) b : PauliWord (m + 3))
        t.succ.castSucc.castSucc = Fin.init mid t := by
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.cons_succ]
    rw [h1, show t.succ.castSucc.castSucc = t.castSucc.castSucc.succ by ext; rfl]
    simp [frame, Fin.init]

private lemma frame_X_ne_pure {n : ℕ} (a b : Pauli) (mid : PauliWord (n + 1)) (i : Fin (n + 1))
    (hi : mid i ≠ .X) : frame a mid b ≠ pureWord n a b := by
  intro heq
  have := congrFun heq i.castSucc.succ
  simp only [frame, pureWord, Fin.cons_succ, Fin.snoc_castSucc] at this
  exact hi this

/-- Finite-horizon Chiba IV B: `(2n + 4) h B = 0` on open chains with `N ≥ 3 * (n + 3) + 4`. -/
private lemma open_B_zero {N n : ℕ} (hN : 3 * (n + 3) + 4 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s0 : Fin N) (hs0 : s0.val + (n + 3) ≤ N) :
    (placed s0 (pureWord n .Z .Y)).coeff Q = 0 := by
  let B : ℂ := (placed s0 (pureWord n .Z .Y)).coeff Q
  have hB_at (r : Fin N) (hr : r.val + (n + 3) ≤ N) :
      (placed r (pureWord n .Z .Y)).coeff Q = B :=
    open_oneZ_site_independent (by omega) p hp.1 hp.2.1 hQ r s0 hr hs0
  have hB_neg (r : Fin N) (hr : r.val + (n + 3) ≤ N) :
      (placed r (pureWord n .Y .Z)).coeff Q = -B := by
    have h1 := open_frame_antisymmetry (n := n + 1) (by omega) p hp.1 hp.2.1 hQ r hr (fun _ => .X)
    change (placed r (pureWord n .Z .Y)).coeff Q = -(placed r (pureWord n .Y .Z)).coeff Q at h1
    rw [hB_at r hr] at h1
    exact neg_eq_iff_eq_neg.mp h1.symm
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  -- Step 1: Probe `Z X^{n+2}` at `r` -> `J * coeff(r + 1, Y X^{n+1}) = - h * B`
  have hYX (r : Fin N) (hr : r.val + (n + 3) ≤ N) :
      (p.J : ℂ) * (placed (offset r 1) (frame .Y (fun _ : Fin n => .X) .X)).coeff Q = -(p.h : ℂ) * B := by
    let v : PauliWord (n + 3) := frame .Z (fun _ : Fin (n + 1) => .X) .X
    let c (u : PauliWord (n + 3)) := (placed r u).coeff Q
    have row := open_maximal_row (n := n + 1) (by omega) p hQ r hr v (by simp [v]) (by simp [v])
    have hb (i : Fin (n + 2)) (hi : i ≠ 0) : termResponse c v (bondWord i.castSucc) = 0 := by
      have hne : i.castSucc ≠ offset i.castSucc 1 := by
        intro h; have := congrArg Fin.val h
        simp [Chain.offset, Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 3)] at this
      have hoff : offset i.castSucc 1 = i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
      apply combine_Z_zero_of_transverse c v i.castSucc hne
      · have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
        have heq : i.castSucc = (⟨i.val - 1, by omega⟩ : Fin (n + 1)).castSucc.succ := by
          ext; dsimp; omega
        rw [heq]; left; simp only [v, frame, Fin.cons_succ, Fin.snoc_castSucc]
      · rw [hoff]; refine Fin.lastCases (Or.inl (by simp [v])) (fun t => Or.inl (by simp [v, frame])) i
    have hX (i : Fin (n + 3)) : termResponse c v (fieldWord i .X) = 0 := by
      refine Fin.cases ?_ (fun i' => ?_) i
      · have hcomb : v.combine (fieldWord 0 .X) = frame .Y (fun _ => .X) .X := by
          change (frame .Z (fun _ : Fin (n + 1) => .X) .X).combine (fieldWord 0 .X) = _
          exact combine_field_head .X .Z _
        have hz : c (v.combine (fieldWord 0 .X)) = 0 := by
          rw [hcomb]
          exact open_transverse_endpoints (by omega) (by omega) p hp.1 hQ r hr _
            (Or.inr (frame_first ..)) (Or.inl (frame_last ..))
        rw [termResponse]; exact mul_eq_zero_of_right _ hz
      · apply termResponse_field_X_eq_zero_of_X
        refine Fin.lastCases (by simp [v]) (fun _ => by simp [v, frame]) i'
    have hZ (i : Fin (n + 3)) (hi : i ≠ Fin.last (n + 2)) : termResponse c v (fieldWord i .Z) = 0 := by
      refine Fin.cases (fun _ => termResponse_field_Z_eq_zero_of_Z c v 0 (frame_first ..)) (fun i' hi' => ?_) i hi
      refine Fin.lastCases (fun h => (h rfl).elim) (fun t _ => ?_) i' hi' 
      have hcomb : v.combine (fieldWord t.castSucc.succ .Z) = frame .Z (oneY t) .X := by
        simpa [v, oneY, Pauli.combine] using frame_combine_field_interior .Z .X (fun _ : Fin (n + 1) => .X) t .Z
      have hz : c (v.combine (fieldWord t.castSucc.succ .Z)) = 0 := by
        rw [hcomb]
        exact open_zx_endpoints (by omega) (by omega) p hp.1 hp.2.1 hQ r hr _
          (Or.inl ⟨frame_first .., frame_last ..⟩)
      rw [termResponse]; exact mul_eq_zero_of_right _ hz
    change (∑ i : Fin (n + 2), (p.J : ℂ) * termResponse c v (bondWord i.castSucc)) +
      (∑ i : Fin (n + 3), ((p.g : ℂ) * termResponse c v (fieldWord i .X) +
        (p.h : ℂ) * termResponse c v (fieldWord i .Z))) = 0 at row
    simp only [hX, mul_zero, zero_add] at row
    rw [Finset.sum_eq_single_of_mem (0 : Fin (n + 2)) (Finset.mem_univ _) (fun i _ hi => by rw [hb i hi, mul_zero]),
      Finset.sum_eq_single_of_mem (Fin.last (n + 2)) (Finset.mem_univ _) (fun i _ hi => by rw [hZ i hi, mul_zero])] at row
    have hb0 : termResponse c v (bondWord 0) =
        -(2 * Complex.I) * (placed (offset r 1) (frame .Y (fun _ : Fin n => .X) .X)).coeff Q := by
      have hoff : offset (0 : Fin (n + 3)) 1 = (0 : Fin (n + 2)).succ := Fin.ext (Nat.mod_eq_of_lt (by change 0 + 1 < n + 3; omega))
      have hne : (0 : Fin (n + 3)) ≠ offset 0 1 := by rw [hoff]; exact Ne.symm (Fin.succ_ne_zero _)
      have hbp := bond_phase v 0 hne
      have hv0 : v 0 = .Z := frame_first ..
      have hv1 : v (offset 0 1) = .X := by rw [hoff]; simp [v, frame]
      have hcomb : v.combine (bondWord 0) = Fin.cons .I (frame .Y (fun _ : Fin n => .X) .X) := by
        have hvs : v = Fin.cons .Z (Fin.cons .X (Fin.snoc (fun _ : Fin n => .X) .X)) := by
          rw [show v = frame .Z (fun _ : Fin (n + 1) => .X) .X from rfl, frame_eq_cons_cons]; rfl
        rw [hvs, combine_bond_head]; rfl
      rw [termResponse, hbp.1, hbp.2, hv0, hv1, hcomb]
      change _ * (placed r (Fin.cons .I (frame .Y (fun _ : Fin n => .X) .X))).coeff Q = _
      rw [placed_cons_I r _ (by omega) (by omega)]
      simp only [Pauli.phase]; ring
    have hZl : termResponse c v (fieldWord (Fin.last (n + 2)) .Z) = -(2 * Complex.I) * B := by
      have hfp := field_phase v (Fin.last (n + 2)) .Z
      have hvl : v (Fin.last (n + 2)) = .X := frame_last ..
      have hcomb : v.combine (fieldWord (Fin.last (n + 2)) .Z) = pureWord n .Z .Y := by
        simp only [v, pureWord, frame_as_snoc, combine_field_last, Pauli.combine]
      rw [termResponse, hfp.1, hfp.2, hvl, hcomb]
      change _ * (placed r (pureWord n .Z .Y)).coeff Q = _
      rw [hB_at r hr]; simp only [Pauli.phase]; ring
    simp only [Fin.castSucc_zero, hb0, hZl] at row
    have hlin : (2 * Complex.I) * ((p.J : ℂ) * (placed (offset r 1) (frame .Y (fun _ : Fin n => .X) .X)).coeff Q +
        (p.h : ℂ) * B) = 0 := by linear_combination -row
    have h0 := (mul_eq_zero.mp hlin).resolve_left h2i
    linear_combination h0
  -- Step 2: Probe `X^{n+2} Z` at `r` -> `J * coeff(r, X^{n+1} Y) = + h * B`
  have hXY (r : Fin N) (hr : r.val + (n + 3) ≤ N) :
      (p.J : ℂ) * (placed r (frame .X (fun _ : Fin n => .X) .Y)).coeff Q = (p.h : ℂ) * B := by
    let v : PauliWord (n + 3) := frame .X (fun _ : Fin (n + 1) => .X) .Z
    let c (u : PauliWord (n + 3)) := (placed r u).coeff Q
    have row := open_maximal_row (n := n + 1) (by omega) p hQ r hr v (by simp [v]) (by simp [v])
    have hb (i : Fin (n + 2)) (hi : i ≠ Fin.last (n + 1)) : termResponse c v (bondWord i.castSucc) = 0 := by
      have hne : i.castSucc ≠ offset i.castSucc 1 := by
        intro h; have := congrArg Fin.val h
        simp [Chain.offset, Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 3)] at this
      have hoff : offset i.castSucc 1 = i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
      apply combine_Z_zero_of_transverse c v i.castSucc hne
      · refine Fin.cases (Or.inl (frame_first ..)) (fun t => Or.inl (by
          rw [show t.succ.castSucc = t.castSucc.succ by ext; rfl]
          simp [v, frame])) i
      · rw [hoff]
        have hilt : i.val < n + 1 := by
          have := i.isLt; have : i.val ≠ n + 1 := fun h => hi (Fin.ext h); omega
        have heq : i = (⟨i.val, hilt⟩ : Fin (n + 1)).castSucc := by ext; rfl
        rw [heq]; left; simp only [v, frame, Fin.cons_succ, Fin.snoc_castSucc]
    have hX (i : Fin (n + 3)) : termResponse c v (fieldWord i .X) = 0 := by
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · have hcomb : v.combine (fieldWord (Fin.last (n + 2)) .X) = frame .X (fun _ => .X) .Y := by
          simp only [v, frame_as_snoc, combine_field_last, Pauli.combine]
        have hz : c (v.combine (fieldWord (Fin.last (n + 2)) .X)) = 0 := by
          rw [hcomb]
          exact open_transverse_endpoints (by omega) (by omega) p hp.1 hQ r hr _
            (Or.inl (frame_first ..)) (Or.inr (frame_last ..))
        rw [termResponse]; exact mul_eq_zero_of_right _ hz
      · apply termResponse_field_X_eq_zero_of_X
        refine Fin.cases (by simp [v]) (fun _ => by simp [v, frame, Fin.snoc_castSucc]) i'
    have hZ (i : Fin (n + 3)) (hi : i ≠ 0) : termResponse c v (fieldWord i .Z) = 0 := by
      refine Fin.lastCases (fun _ => termResponse_field_Z_eq_zero_of_Z c v _ (frame_last ..)) (fun i' hi' => ?_) i hi
      refine Fin.cases (fun h => (h rfl).elim) (fun t _ => ?_) i' hi' 
      have hcomb : v.combine (fieldWord t.castSucc.succ .Z) = frame .X (oneY t) .Z := by
        simpa [v, oneY, Pauli.combine] using frame_combine_field_interior .X .Z (fun _ : Fin (n + 1) => .X) t .Z
      have hz : c (v.combine (fieldWord t.castSucc.succ .Z)) = 0 := by
        rw [hcomb]
        exact open_zx_endpoints (by omega) (by omega) p hp.1 hp.2.1 hQ r hr _
          (Or.inr ⟨frame_first .., frame_last ..⟩)
      rw [termResponse]; exact mul_eq_zero_of_right _ (by convert hz using 4; ext; rfl)
    change (∑ i : Fin (n + 2), (p.J : ℂ) * termResponse c v (bondWord i.castSucc)) +
      (∑ i : Fin (n + 3), ((p.g : ℂ) * termResponse c v (fieldWord i .X) +
        (p.h : ℂ) * termResponse c v (fieldWord i .Z))) = 0 at row
    simp only [hX, mul_zero, zero_add] at row
    rw [Finset.sum_eq_single_of_mem (Fin.last (n + 1)) (Finset.mem_univ _) (fun i _ hi => by rw [hb i hi, mul_zero]),
      Finset.sum_eq_single_of_mem (0 : Fin (n + 3)) (Finset.mem_univ _) (fun i _ hi => by rw [hZ i hi, mul_zero])] at row
    have hbl : termResponse c v (bondWord (Fin.last (n + 1)).castSucc) =
        -(2 * Complex.I) * (placed r (frame .X (fun _ : Fin n => .X) .Y)).coeff Q := by
      let d := Fin.last (n + 1)
      have hoff : offset d.castSucc 1 = Fin.last (n + 2) := Fin.ext (Nat.mod_eq_of_lt (by change (n + 1) + 1 < n + 3; omega))
      have hne : d.castSucc ≠ offset d.castSucc 1 := by rw [hoff]; exact Fin.castSucc_ne_last _
      have hbp := bond_phase v d.castSucc hne
      have hvl : v (Fin.last (n + 2)) = .Z := frame_last ..
      have hvd : v d.castSucc = .X := by
        have : d.castSucc = (Fin.last n).castSucc.succ := by ext; rfl
        rw [this]; simp [v, frame]
      have hcomb : v.combine (bondWord d.castSucc) = Fin.snoc (frame .X (fun _ : Fin n => .X) .Y) .I := by
        have hvs : v = Fin.snoc (Fin.snoc (Fin.cons .X (fun _ : Fin n => .X)) .X) .Z := by
          rw [show v = frame .X (fun _ : Fin (n + 1) => .X) .Z from rfl, frame_eq_snoc_snoc]; rfl
        rw [hvs, combine_bond_last, frame_as_snoc]; rfl
      rw [termResponse, hbp.1, hbp.2, hoff, hvd, hvl, hcomb]
      change _ * (placed r (Fin.snoc (frame .X (fun _ : Fin n => .X) .Y) .I)).coeff Q = _
      rw [placed_snoc_I r _ (by omega)]
      simp only [Pauli.phase]; ring
    have hZ0 : termResponse c v (fieldWord 0 .Z) = (2 * Complex.I) * B := by
      have hfp := field_phase v 0 .Z
      have hv0 : v 0 = .X := frame_first ..
      have hcomb : v.combine (fieldWord 0 .Z) = pureWord n .Y .Z := by
        change (frame .X (fun _ : Fin (n + 1) => .X) .Z).combine (fieldWord 0 .Z) = frame .Y (fun _ : Fin (n + 1) => .X) .Z
        exact combine_field_head .Z .X (Fin.snoc (fun _ : Fin (n + 1) => .X) .Z)
      rw [termResponse, hfp.1, hfp.2, hv0, hcomb]
      change _ * (placed r (pureWord n .Y .Z)).coeff Q = _
      rw [hB_neg r hr]; simp only [Pauli.phase]; ring
    rw [hbl, hZ0] at row
    have hlin : (2 * Complex.I) * (-(p.J : ℂ) * (placed r (frame .X (fun _ : Fin n => .X) .Y)).coeff Q +
        (p.h : ℂ) * B) = 0 := by linear_combination row
    have h0 := (mul_eq_zero.mp hlin).resolve_left h2i
    linear_combination -h0
  -- Step 3: For each `j : Fin (n + 1)`, evaluate `Probe (Z, oneY j, Y)` and `Probe (Y, oneY j, Z)` at `r`!
  -- Their difference eliminates `g * coeff(r, frame .Z (oneY j) .Z)` identically!
  have hdiff (r : Fin N) (hr : r.val + (n + 3) ≤ N) (j : Fin (n + 1)) :
      (p.J : ℂ) * (termResponse (fun u => (placed r u).coeff Q) (frame .Z (oneY j) .Y) (bondWord 0) -
        termResponse (fun u => (placed r u).coeff Q) (frame .Y (oneY j) .Z) (bondWord (Fin.last (n + 1)).castSucc)) +
      (4 * Complex.I) * (p.h : ℂ) * B = 0 := by
    let c (u : PauliWord (n + 3)) := (placed r u).coeff Q
    -- Left probe `vL = frame .Z (oneY j) .Y`
    have hL : (p.J : ℂ) * termResponse c (frame .Z (oneY j) .Y) (bondWord 0) -
        (2 * Complex.I) * (p.g : ℂ) * (placed r (frame .Z (oneY j) .Z)).coeff Q +
        (2 * Complex.I) * (p.h : ℂ) * B = 0 := by
      let v := frame .Z (oneY j) .Y
      have row := open_maximal_row (n := n + 1) (by omega) p hQ r hr v (by simp [v]) (by simp [v])
      have hb (i : Fin (n + 2)) (hi : i ≠ 0) : termResponse c v (bondWord i.castSucc) = 0 := by
        have hne : i.castSucc ≠ offset i.castSucc 1 := by
          intro h; have := congrArg Fin.val h
          simp [Chain.offset, Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 3)] at this
        have hoff : offset i.castSucc 1 = i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
        apply combine_Z_zero_of_transverse c v i.castSucc hne
        · let t : Fin (n + 1) := ⟨i.val - 1, by omega⟩
          rw [show i.castSucc = t.castSucc.succ by ext; dsimp [t]; have : i.val ≠ 0 := fun h => hi (Fin.ext h); omega]
          by_cases ht : t = j <;> simp [v, frame, oneY, ht, Transverse]
        · rw [hoff]
          refine Fin.lastCases (Or.inr (by simp [v])) (fun t => by by_cases ht : t = j <;> simp [v, frame, oneY, ht, Transverse]) i
      have hX (i : Fin (n + 3)) (hi : i ≠ Fin.last (n + 2)) : termResponse c v (fieldWord i .X) = 0 := by
        refine Fin.cases (fun _ => ?_) (fun i' hi' => ?_) i hi
        · have hcomb : v.combine (fieldWord 0 .X) = frame .Y (oneY j) .Y := combine_field_head .X .Z _
          have hz : c (v.combine (fieldWord 0 .X)) = 0 := by
            rw [hcomb]; exact open_transverse_endpoints (by omega) (by omega) p hp.1 hQ r hr _ (Or.inr (frame_first ..)) (Or.inr (frame_last ..))
          rw [termResponse]; exact mul_eq_zero_of_right _ hz
        · refine Fin.lastCases (fun h => (h rfl).elim) (fun t _ => ?_) i' hi' 
          by_cases ht : t = j
          · subst ht
            have hcomb : v.combine (fieldWord t.castSucc.succ .X) = frame .Z (Function.update (oneY t) t .Z) .Y := by
              simpa [v, oneY, Pauli.combine] using frame_combine_field_interior .Z .Y (oneY t) t .X
            have hz : c (v.combine (fieldWord t.castSucc.succ .X)) = 0 := by
              rw [hcomb]
              exact open_oneZ_nonX_zero (by omega) p hp.1 hp.2.1 hQ r hr _ t (by simp)
            rw [termResponse]; exact mul_eq_zero_of_right _ hz
          · apply termResponse_field_X_eq_zero_of_X; simp [v, frame, oneY, ht]
      have hZ (i : Fin (n + 3)) (hi : i ≠ j.castSucc.succ) : termResponse c v (fieldWord i .Z) = 0 := by
        refine Fin.cases (fun _ => termResponse_field_Z_eq_zero_of_Z c v 0 (frame_first ..)) (fun i' hi' => ?_) i hi
        refine Fin.lastCases (fun _ => ?_) (fun t ht' => ?_) i' hi'
        · have hcomb : v.combine (fieldWord (Fin.last (n + 2)) .Z) = frame .Z (oneY j) .X := by
            simp only [v, frame_as_snoc, combine_field_last, Pauli.combine]
          have hz : c (v.combine (fieldWord (Fin.last (n + 2)) .Z)) = 0 := by
            rw [hcomb]
            exact open_zx_endpoints (by omega) (by omega) p hp.1 hp.2.1 hQ r hr _ (Or.inl ⟨frame_first .., frame_last ..⟩)
          rw [termResponse]; exact mul_eq_zero_of_right _ (by convert hz using 4; ext; rfl)
        · have hne : t ≠ j := fun h => ht' (by rw [h])
          have hcomb : v.combine (fieldWord t.castSucc.succ .Z) = frame .Z (Function.update (oneY j) t .Y) .Y := by
            simpa [v, oneY, hne, Pauli.combine] using frame_combine_field_interior .Z .Y (oneY j) t .Z
          have hz : c (v.combine (fieldWord t.castSucc.succ .Z)) = 0 := by
            rw [hcomb]
            exact open_oneZ_nonX_zero (by omega) p hp.1 hp.2.1 hQ r hr _ j (by simp [hne.symm, oneY])
          rw [termResponse]; exact mul_eq_zero_of_right _ hz
      change (∑ i : Fin (n + 2), (p.J : ℂ) * termResponse c v (bondWord i.castSucc)) +
        (∑ i : Fin (n + 3), ((p.g : ℂ) * termResponse c v (fieldWord i .X) +
          (p.h : ℂ) * termResponse c v (fieldWord i .Z))) = 0 at row
      rw [Finset.sum_add_distrib,
        Finset.sum_eq_single_of_mem (0 : Fin (n + 2)) (Finset.mem_univ _) (fun i _ hi => by rw [hb i hi, mul_zero]),
        Finset.sum_eq_single_of_mem (Fin.last (n + 2)) (Finset.mem_univ _) (fun i _ hi => by rw [hX i hi, mul_zero]),
        Finset.sum_eq_single_of_mem j.castSucc.succ (Finset.mem_univ _) (fun i _ hi => by rw [hZ i hi, mul_zero])] at row
      have hXl : termResponse c v (fieldWord (Fin.last (n + 2)) .X) =
          -(2 * Complex.I) * (placed r (frame .Z (oneY j) .Z)).coeff Q := by
        have hfp := field_phase v (Fin.last (n + 2)) .X
        have hcomb : v.combine (fieldWord (Fin.last (n + 2)) .X) = frame .Z (oneY j) .Z := by
          simp only [v, frame_as_snoc, combine_field_last, Pauli.combine]
        rw [termResponse, hfp.1, hfp.2, show v (Fin.last _) = _ from frame_last .., hcomb]; simp only [c, Pauli.phase]; ring
      have hZj : termResponse c v (fieldWord j.castSucc.succ .Z) = (2 * Complex.I) * B := by
        have hfp := field_phase v j.castSucc.succ .Z
        have hvj : v j.castSucc.succ = .Y := by simp [v, frame, oneY]
        have hcomb : v.combine (fieldWord j.castSucc.succ .Z) = pureWord n .Z .Y := by
          rw [frame_combine_field_interior, oneY_combine_Z_self]; rfl
        rw [termResponse, hfp.1, hfp.2, hvj, hcomb]
        change _ * (placed r (pureWord n .Z .Y)).coeff Q = _
        rw [hB_at r hr]; simp only [Pauli.phase]; ring
      simp only [Fin.castSucc_zero, hXl, hZj] at row
      linear_combination row
    -- Right probe `vR = frame .Y (oneY j) .Z`
    have hR : (p.J : ℂ) * termResponse c (frame .Y (oneY j) .Z) (bondWord (Fin.last (n + 1)).castSucc) -
        (2 * Complex.I) * (p.g : ℂ) * (placed r (frame .Z (oneY j) .Z)).coeff Q -
        (2 * Complex.I) * (p.h : ℂ) * B = 0 := by
      let v := frame .Y (oneY j) .Z
      have row := open_maximal_row (n := n + 1) (by omega) p hQ r hr v (by simp [v]) (by simp [v])
      have hb (i : Fin (n + 2)) (hi : i ≠ Fin.last (n + 1)) : termResponse c v (bondWord i.castSucc) = 0 := by
        have hne : i.castSucc ≠ offset i.castSucc 1 := by
          intro h; have := congrArg Fin.val h
          simp [Chain.offset, Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 3)] at this
        have hoff : offset i.castSucc 1 = i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
        apply combine_Z_zero_of_transverse c v i.castSucc hne
        · refine Fin.cases (Or.inr (frame_first ..)) (fun t => by
            change Transverse (v t.succ.castSucc)
            rw [show t.succ.castSucc = t.castSucc.succ by ext; rfl]
            by_cases ht : t = j <;> simp [v, frame, oneY, ht, Transverse]) i
        · rw [hoff]
          have hilt : i.val < n + 1 := by
            have := i.isLt; have : i.val ≠ n + 1 := fun h => hi (Fin.ext h); omega
          let t : Fin (n + 1) := ⟨i.val, hilt⟩
          rw [show i.succ = t.castSucc.succ by ext; rfl]
          by_cases ht : t = j <;> simp [v, frame, oneY, ht, Transverse]
      have hX (i : Fin (n + 3)) (hi : i ≠ 0) : termResponse c v (fieldWord i .X) = 0 := by
        refine Fin.lastCases (fun _ => ?_) (fun i' hi' => ?_) i hi
        · have hcomb : v.combine (fieldWord (Fin.last (n + 2)) .X) = frame .Y (oneY j) .Y := by
            simp only [v, frame_as_snoc, combine_field_last, Pauli.combine]
          have hz : c (v.combine (fieldWord (Fin.last (n + 2)) .X)) = 0 := by
            rw [hcomb]; exact open_transverse_endpoints (by omega) (by omega) p hp.1 hQ r hr _ (Or.inr (frame_first ..)) (Or.inr (frame_last ..))
          rw [termResponse]; exact mul_eq_zero_of_right _ hz
        · refine Fin.cases (fun h => (h rfl).elim) (fun t _ => ?_) i' hi' 
          by_cases ht : t = j
          · subst ht
            have hcomb : v.combine (fieldWord t.castSucc.succ .X) = frame .Y (Function.update (oneY t) t .Z) .Z := by
              simpa [v, oneY, Pauli.combine] using frame_combine_field_interior .Y .Z (oneY t) t .X
            have hz : c (v.combine (fieldWord t.castSucc.succ .X)) = 0 := by
              rw [hcomb]
              have h0 := open_oneZ_nonX_zero (by omega) p hp.1 hp.2.1 hQ r hr (Function.update (oneY t) t .Z) t (by simp)
              rw [open_frame_antisymmetry (n := n + 1) (by omega) p hp.1 hp.2.1 hQ r hr] at h0
              exact neg_eq_zero.mp h0
            rw [termResponse]; exact mul_eq_zero_of_right _ (by convert hz using 4; ext; rfl)
          · apply termResponse_field_X_eq_zero_of_X; simp [v, frame, oneY, ht]
      have hZ (i : Fin (n + 3)) (hi : i ≠ j.castSucc.succ) : termResponse c v (fieldWord i .Z) = 0 := by
        refine Fin.lastCases (fun _ => termResponse_field_Z_eq_zero_of_Z c v _ (frame_last ..)) (fun i' hi' => ?_) i hi
        refine Fin.cases (fun _ => ?_) (fun t ht' => ?_) i' hi'
        · have hcomb : v.combine (fieldWord 0 .Z) = frame .X (oneY j) .Z := combine_field_head .Z .Y _
          have hz : c (v.combine (fieldWord 0 .Z)) = 0 := by
            rw [hcomb]
            exact open_zx_endpoints (by omega) (by omega) p hp.1 hp.2.1 hQ r hr _ (Or.inr ⟨frame_first .., frame_last ..⟩)
          rw [termResponse]; exact mul_eq_zero_of_right _ (by convert hz using 4; ext; rfl)
        · have hne : t ≠ j := fun h => ht' (by rw [h]; rfl)
          have hcomb : v.combine (fieldWord t.castSucc.succ .Z) = frame .Y (Function.update (oneY j) t .Y) .Z := by
            simpa [v, oneY, hne, Pauli.combine] using frame_combine_field_interior .Y .Z (oneY j) t .Z
          have hz : c (v.combine (fieldWord t.castSucc.succ .Z)) = 0 := by
            rw [hcomb]
            have h0 := open_oneZ_nonX_zero (by omega) p hp.1 hp.2.1 hQ r hr (Function.update (oneY j) t .Y) j (by simp [hne.symm, oneY])
            rw [open_frame_antisymmetry (n := n + 1) (by omega) p hp.1 hp.2.1 hQ r hr] at h0
            exact neg_eq_zero.mp h0
          rw [termResponse]; exact mul_eq_zero_of_right _ (by convert hz using 4; ext; rfl)
      change (∑ i : Fin (n + 2), (p.J : ℂ) * termResponse c v (bondWord i.castSucc)) +
        (∑ i : Fin (n + 3), ((p.g : ℂ) * termResponse c v (fieldWord i .X) +
          (p.h : ℂ) * termResponse c v (fieldWord i .Z))) = 0 at row
      rw [Finset.sum_add_distrib,
        Finset.sum_eq_single_of_mem (Fin.last (n + 1)) (Finset.mem_univ _) (fun i _ hi => by rw [hb i hi, mul_zero]),
        Finset.sum_eq_single_of_mem (0 : Fin (n + 3)) (Finset.mem_univ _) (fun i _ hi => by rw [hX i hi, mul_zero]),
        Finset.sum_eq_single_of_mem j.castSucc.succ (Finset.mem_univ _) (fun i _ hi => by rw [hZ i hi, mul_zero])] at row
      have hX0 : termResponse c v (fieldWord 0 .X) =
          -(2 * Complex.I) * (placed r (frame .Z (oneY j) .Z)).coeff Q := by
        have hfp := field_phase v 0 .X
        have hcomb : v.combine (fieldWord 0 .X) = frame .Z (oneY j) .Z := combine_field_head .X .Y _
        rw [termResponse, hfp.1, hfp.2, show v 0 = _ from frame_first .., hcomb]; simp only [c, Pauli.phase]; ring
      have hZj : termResponse c v (fieldWord j.castSucc.succ .Z) = -(2 * Complex.I) * B := by
        have hfp := field_phase v j.castSucc.succ .Z
        have hvj : v j.castSucc.succ = .Y := by simp [v, frame, oneY]
        have hcomb : v.combine (fieldWord j.castSucc.succ .Z) = pureWord n .Y .Z := by
          rw [frame_combine_field_interior, oneY_combine_Z_self]; rfl
        rw [termResponse, hfp.1, hfp.2, hvj, hcomb]
        change _ * (placed r (pureWord n .Y .Z)).coeff Q = _
        rw [hB_neg r hr]; simp only [Pauli.phase]; ring
      rw [hX0, hZj] at row
      linear_combination row
    linear_combination hL - hR
  -- Step 4: Evaluate the boundary bonds in `hdiff` and run the finite-horizon induction!
  cases n with
  | zero =>
    let r : Fin N := ⟨1, by omega⟩
    have hr : r.val + 3 ≤ N := by dsimp [r]; omega
    have hd := hdiff r hr 0
    have hL0 : termResponse (fun u => (placed r u).coeff Q) (frame .Z (oneY (0 : Fin 1)) .Y) (bondWord 0) =
        (2 * Complex.I) * (placed (offset r 1) (frame .X (fun _ : Fin 0 => .X) .Y)).coeff Q := by
      have hne : (0 : Fin 3) ≠ offset 0 1 := by decide
      have hbp := bond_phase (frame .Z (oneY (0 : Fin 1)) .Y) 0 hne
      have hv0 : frame .Z (oneY (0 : Fin 1)) .Y 0 = .Z := rfl
      have hv1 : frame .Z (oneY (0 : Fin 1)) .Y (offset 0 1) = .Y := rfl
      have hcomb : (frame .Z (oneY (0 : Fin 1)) .Y).combine (bondWord 0) =
          Fin.cons .I (frame .X (fun _ : Fin 0 => .X) .Y) := by
        funext i; fin_cases i <;> rfl
      rw [termResponse, hbp.1, hbp.2, hv0, hv1, hcomb, placed_cons_I r _ (by omega) (by omega)]
      simp only [Pauli.phase]; ring
    have hR0 : termResponse (fun u => (placed r u).coeff Q) (frame .Y (oneY (0 : Fin 1)) .Z)
        (bondWord (Fin.last 1).castSucc) =
        (2 * Complex.I) * (placed r (frame .Y (fun _ : Fin 0 => .X) .X)).coeff Q := by
      have hne : (Fin.last 1 : Fin 2).castSucc ≠ offset (Fin.last 1 : Fin 2).castSucc 1 := by decide
      have hbp := bond_phase (frame .Y (oneY (0 : Fin 1)) .Z) (Fin.last 1).castSucc hne
      have hv1 : frame .Y (oneY (0 : Fin 1)) .Z (Fin.last 1).castSucc = .Y := rfl
      have hv2 : frame .Y (oneY (0 : Fin 1)) .Z (offset (Fin.last 1).castSucc 1) = .Z := rfl
      have hcomb : (frame .Y (oneY (0 : Fin 1)) .Z).combine (bondWord (Fin.last 1).castSucc) =
          Fin.snoc (frame .Y (fun _ : Fin 0 => .X) .X) .I := by
        funext i; fin_cases i <;> rfl
      rw [termResponse, hbp.1, hbp.2, hv1, hv2, hcomb, placed_snoc_I r _ (by omega)]
      simp only [Pauli.phase]; ring
    rw [hL0, hR0] at hd
    have hxy := hXY (offset r 1) (by simp [r, Chain.offset, Nat.mod_eq_of_lt (by omega : 2 < N)]; omega)
    have hyx := hYX ⟨0, by omega⟩ (by dsimp; omega)
    have hoff0 : offset (⟨0, by omega⟩ : Fin N) 1 = r := by
      ext; simp [r, Chain.offset, Nat.mod_eq_of_lt (by omega : 1 < N)]
    rw [hoff0] at hyx
    have h4 : (2 * Complex.I) * (4 * (p.h : ℂ) * B) = 0 := by
      linear_combination hd - (2 * Complex.I) * hxy + (2 * Complex.I) * hyx
    have hB0 := (mul_eq_zero.mp h4).resolve_left h2i
    have h4h : (4 * (p.h : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hp.2.2)
    exact (mul_eq_zero.mp hB0).resolve_left h4h
  | succ m =>
    -- Now `n = m + 1 ≥ 1`: define `vVal k r = coeff(r, frame .Y (oneY k) .Y)` for `k : Fin (m + 1)`
    let vVal (k : Fin (m + 1)) (r : Fin N) : ℂ := (placed r (frame .Y (oneY k) .Y)).coeff Q
    have hbondL_zero (r : Fin N) :
        termResponse (fun u => (placed r u).coeff Q) (frame .Z (oneY (0 : Fin (m + 2))) .Y) (bondWord 0) =
          (2 * Complex.I) * (placed (offset r 1) (frame .X (fun _ : Fin (m + 1) => .X) .Y)).coeff Q := by
      have hoff : offset (0 : Fin (m + 4)) 1 = (0 : Fin (m + 3)).succ := Fin.ext (Nat.mod_eq_of_lt (by change 0 + 1 < m + 4; omega))
      have hne : (0 : Fin (m + 4)) ≠ offset 0 1 := by rw [hoff]; exact Ne.symm (Fin.succ_ne_zero _)
      have hbp := bond_phase (frame .Z (oneY (0 : Fin (m + 2))) .Y) 0 hne
      have hv0 : frame .Z (oneY (0 : Fin (m + 2))) .Y 0 = .Z := frame_first ..
      have hv1 : frame .Z (oneY (0 : Fin (m + 2))) .Y (offset 0 1) = .Y := by
        rw [hoff, show (0 : Fin (m + 3)).succ = (0 : Fin (m + 2)).castSucc.succ by rfl]; simp [frame, oneY]
      have hcomb : (frame .Z (oneY (0 : Fin (m + 2))) .Y).combine (bondWord 0) =
          Fin.cons .I (frame .X (fun _ : Fin (m + 1) => .X) .Y) := by
        have hvs : frame .Z (oneY (0 : Fin (m + 2))) .Y =
            Fin.cons .Z (Fin.cons .Y (Fin.snoc (fun _ : Fin (m + 1) => .X) .Y)) := by
          rw [frame_eq_cons_cons, oneY_self, oneY_tail_zero]
        rw [hvs, combine_bond_head]; rfl
      rw [termResponse, hbp.1, hbp.2, hv0, hv1, hcomb, placed_cons_I r _ (by omega) (by omega)]
      simp only [Pauli.phase]; ring
    have hbondL_succ (r : Fin N) (k : Fin (m + 1)) :
        termResponse (fun u => (placed r u).coeff Q) (frame .Z (oneY k.succ) .Y) (bondWord 0) =
          -(2 * Complex.I) * vVal k (offset r 1) := by
      have hoff : offset (0 : Fin (m + 4)) 1 = (0 : Fin (m + 3)).succ := Fin.ext (Nat.mod_eq_of_lt (by change 0 + 1 < m + 4; omega))
      have hne : (0 : Fin (m + 4)) ≠ offset 0 1 := by rw [hoff]; exact Ne.symm (Fin.succ_ne_zero _)
      have hbp := bond_phase (frame .Z (oneY k.succ) .Y) 0 hne
      have hv0 : frame .Z (oneY k.succ) .Y 0 = .Z := frame_first ..
      have hv1 : frame .Z (oneY k.succ) .Y (offset 0 1) = .X := by
        rw [hoff, show (0 : Fin (m + 3)).succ = (0 : Fin (m + 2)).castSucc.succ by rfl]
        simp only [frame, Fin.cons_succ, Fin.snoc_castSucc, oneY_ne (Fin.succ_ne_zero k).symm]
      have hcomb : (frame .Z (oneY k.succ) .Y).combine (bondWord 0) =
          Fin.cons .I (frame .Y (oneY k) .Y) := by
        have hvs : frame .Z (oneY k.succ) .Y =
            Fin.cons .Z (Fin.cons .X (Fin.snoc (oneY k) .Y)) := by
          rw [frame_eq_cons_cons, oneY_ne (Fin.succ_ne_zero k).symm, oneY_tail_succ]
        rw [hvs, combine_bond_head]; rfl
      rw [termResponse, hbp.1, hbp.2, hv0, hv1, hcomb, placed_cons_I r _ (by omega) (by omega)]
      simp only [vVal, Pauli.phase]; ring
    have hbondR_castSucc (r : Fin N) (k : Fin (m + 1)) :
        termResponse (fun u => (placed r u).coeff Q) (frame .Y (oneY k.castSucc) .Z)
            (bondWord (Fin.last (m + 2)).castSucc) =
          -(2 * Complex.I) * vVal k r := by
      let d := Fin.last (m + 2)
      have hoff : offset d.castSucc 1 = Fin.last (m + 3) := Fin.ext (Nat.mod_eq_of_lt (by change (m + 2) + 1 < m + 4; omega))
      have hne : d.castSucc ≠ offset d.castSucc 1 := by rw [hoff]; exact Fin.castSucc_ne_last _
      have hbp := bond_phase (frame .Y (oneY k.castSucc) .Z) d.castSucc hne
      have hvl : frame .Y (oneY k.castSucc) .Z (Fin.last (m + 3)) = .Z := frame_last ..
      have hvd : frame .Y (oneY k.castSucc) .Z d.castSucc = .X := by
        have : d.castSucc = (Fin.last (m + 1)).castSucc.succ := by ext; rfl
        rw [this]; simp only [frame, Fin.cons_succ, Fin.snoc_castSucc, oneY_ne (Fin.castSucc_ne_last k).symm]
      have hcomb : (frame .Y (oneY k.castSucc) .Z).combine (bondWord d.castSucc) =
          Fin.snoc (frame .Y (oneY k) .Y) .I := by
        have hvs : frame .Y (oneY k.castSucc) .Z =
            Fin.snoc (Fin.snoc (Fin.cons .Y (oneY k)) .X) .Z := by
          rw [frame_eq_snoc_snoc, oneY_ne (Fin.castSucc_ne_last k).symm, oneY_init_castSucc]
        rw [hvs, combine_bond_last, frame_as_snoc]; rfl
      rw [termResponse, hbp.1, hbp.2, hoff, hvd, hvl, hcomb, placed_snoc_I r _ (by omega)]
      simp only [vVal, Pauli.phase]; ring
    have hbondR_last (r : Fin N) :
        termResponse (fun u => (placed r u).coeff Q) (frame .Y (oneY (Fin.last (m + 1))) .Z)
            (bondWord (Fin.last (m + 2)).castSucc) =
          (2 * Complex.I) * (placed r (frame .Y (fun _ : Fin (m + 1) => .X) .X)).coeff Q := by
      let d := Fin.last (m + 2)
      have hoff : offset d.castSucc 1 = Fin.last (m + 3) := Fin.ext (Nat.mod_eq_of_lt (by change (m + 2) + 1 < m + 4; omega))
      have hne : d.castSucc ≠ offset d.castSucc 1 := by rw [hoff]; exact Fin.castSucc_ne_last _
      have hbp := bond_phase (frame .Y (oneY (Fin.last (m + 1))) .Z) d.castSucc hne
      have hvl : frame .Y (oneY (Fin.last (m + 1))) .Z (Fin.last (m + 3)) = .Z := frame_last ..
      have hvd : frame .Y (oneY (Fin.last (m + 1))) .Z d.castSucc = .Y := by
        have : d.castSucc = (Fin.last (m + 1)).castSucc.succ := by ext; rfl
        rw [this]; simp [frame, oneY]
      have hcomb : (frame .Y (oneY (Fin.last (m + 1))) .Z).combine (bondWord d.castSucc) =
          Fin.snoc (frame .Y (fun _ : Fin (m + 1) => .X) .X) .I := by
        have hvs : frame .Y (oneY (Fin.last (m + 1))) .Z =
            Fin.snoc (Fin.snoc (Fin.cons .Y (fun _ : Fin (m + 1) => .X)) .Y) .Z := by
          rw [frame_eq_snoc_snoc, oneY_self, oneY_init_last]
        rw [hvs, combine_bond_last, frame_as_snoc]; rfl
      rw [termResponse, hbp.1, hbp.2, hoff, hvd, hvl, hcomb, placed_snoc_I r _ (by omega)]
      simp only [Pauli.phase]; ring
    have hind : ∀ k (hk : k < m + 1) (r : Fin N), r.val + k + (m + 5) ≤ N →
        (p.J : ℂ) * vVal ⟨k, hk⟩ r = -((2 * (k : ℂ) + 3) * (p.h : ℂ) * B) := by
      intro k
      induction k with
      | zero =>
        intro hk r hr
        have hd := hdiff r (by omega) 0
        rw [hbondL_zero, show (0 : Fin (m + 2)) = (⟨0, hk⟩ : Fin (m + 1)).castSucc from rfl,
          hbondR_castSucc] at hd
        have hxy := hXY (offset r 1) (by simp [Chain.offset, Nat.mod_eq_of_lt (by omega : r.val + 1 < N)]; omega)
        have hlin : (2 * Complex.I) * ((p.J : ℂ) * vVal ⟨0, hk⟩ r + 3 * (p.h : ℂ) * B) = 0 := by
          linear_combination hd - (2 * Complex.I) * hxy
        have h0 := (mul_eq_zero.mp hlin).resolve_left h2i
        simp only [Nat.cast_zero, mul_zero, zero_add]
        linear_combination h0
      | succ k ih =>
        intro hk r hr
        have hd := hdiff r (by omega) (⟨k + 1, by omega⟩ : Fin (m + 2))
        have hsuc : (⟨k + 1, by omega⟩ : Fin (m + 2)) = (⟨k, by omega⟩ : Fin (m + 1)).succ := rfl
        have hcs : (⟨k + 1, by omega⟩ : Fin (m + 2)) = (⟨k + 1, hk⟩ : Fin (m + 1)).castSucc := rfl
        rw [hsuc, hbondL_succ, ← hsuc, hcs, hbondR_castSucc] at hd
        have hprev := ih (by omega) (offset r 1) (by
          simp [Chain.offset, Nat.mod_eq_of_lt (by omega : r.val + 1 < N)]; omega)
        have hlin : (2 * Complex.I) * ((p.J : ℂ) * vVal ⟨k + 1, hk⟩ r - (p.J : ℂ) * vVal ⟨k, by omega⟩ (offset r 1) +
            2 * (p.h : ℂ) * B) = 0 := by linear_combination hd
        have h0 := (mul_eq_zero.mp hlin).resolve_left h2i
        push_cast
        linear_combination h0 + hprev
    -- Final step `j = Fin.last (m + 1)` at `r = 1`!
    let r1 : Fin N := ⟨1, by omega⟩
    have hd := hdiff r1 (by dsimp [r1]; omega) (Fin.last (m + 1))
    have hfl : Fin.last (m + 1) = (Fin.last m).succ := rfl
    rw [hfl, hbondL_succ, ← hfl, hbondR_last] at hd
    have hprev := hind m (by omega) (offset r1 1) (by
      simp [r1, Chain.offset, Nat.mod_eq_of_lt (by omega : 2 < N)]; omega)
    change (p.J : ℂ) * vVal (Fin.last m) (offset r1 1) = _ at hprev
    have hyx := hYX ⟨0, by omega⟩ (by dsimp; omega)
    have hoff0 : offset (⟨0, by omega⟩ : Fin N) 1 = r1 := by
      ext; simp [r1, Chain.offset, Nat.mod_eq_of_lt (by omega : 1 < N)]
    rw [hoff0] at hyx
    have hlin : (2 * Complex.I) * ((2 * (m : ℂ) + 6) * (p.h : ℂ) * B) = 0 := by
      linear_combination hd + (2 * Complex.I) * hprev + (2 * Complex.I) * hyx
    have h0 := (mul_eq_zero.mp hlin).resolve_left h2i
    have hcnt : (2 * (m : ℂ) + 6) ≠ 0 := by exact_mod_cast (show 2 * m + 6 ≠ 0 by omega)
    have hh : (p.h : ℂ) ≠ 0 := by exact_mod_cast hp.2.2
    rw [mul_assoc] at h0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hcnt)).resolve_left hh

private lemma open_singleZ_zero {N n : ℕ} (hN : 3 * (n + 3) + 4 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 3) ≤ N) (v : PauliWord (n + 3))
    (ends : (v 0 = .Z ∧ Transverse (v (Fin.last (n + 2)))) ∨
      (Transverse (v 0) ∧ v (Fin.last (n + 2)) = .Z)) : (placed s v).coeff Q = 0 := by
  rcases ends with ⟨l, r⟩ | ⟨l, r⟩
  · by_cases eq : v = pureWord n .Z .Y
    · rw [eq]; exact open_B_zero hN p hp hQ s hs
    · exact open_oneZ_other_zero (by omega) p hp.1 hp.2.1 hQ s hs v (Or.inl ⟨l, r, eq⟩)
  · by_cases eq : v = pureWord n .Y .Z
    · rw [eq]
      have z := open_B_zero hN p hp hQ s hs
      change (placed s (frame .Z (fun _ : Fin (n + 1) => .X) .Y)).coeff Q = 0 at z
      rw [open_frame_antisymmetry (n := n + 1) (by omega) p hp.1 hp.2.1 hQ s hs] at z
      exact neg_eq_zero.mp z
    · exact open_oneZ_other_zero (by omega) p hp.1 hp.2.1 hQ s hs v (Or.inr ⟨l, r, eq⟩)

/-! ### Open-chain Double-Z shape, lower-range shape, and finite-horizon Chiba IV C (`D = 0`) -/

private lemma open_transverse_top_zero {N n : ℕ} (hN : 3 * (n + 3) + 4 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 3) ≤ N) (v : PauliWord (n + 3)) (e f : Fin (n + 3))
    (ends : EndPair e f) (he : v e ≠ .I) (hf : Transverse (v f)) : (placed s v).coeff Q = 0 := by
  by_cases z : v e = .Z
  · apply open_singleZ_zero hN p hp hQ s hs
    rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨z, hf⟩
    · exact Or.inr ⟨hf, z⟩
  · have tr : Transverse (v e) := by cases h : v e <;> simp_all [Transverse]
    rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact open_transverse_endpoints (by omega) (by omega) p hp.1 hQ s hs v tr hf
    · exact open_transverse_endpoints (by omega) (by omega) p hp.1 hQ s hs v hf tr

private lemma open_oneZ_boundary_row {N n : ℕ} (hN : 3 * (n + 3) + 4 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 3) ≤ N) (v : PauliWord (n + 3)) (e f : Fin (n + 3))
    (ends : EndPair e f) (he : v e = .Z) (hf : Transverse (v f))
    (b : Fin (n + 2)) (touch : ∀ i : Fin (n + 2), i.castSucc = e ∨ i.succ = e → i = b) :
    let c (u : PauliWord (n + 3)) := (placed s u).coeff Q
    (p.J : ℂ) * termResponse c v (bondWord b.castSucc) +
      (p.g : ℂ) * termResponse c v (fieldWord f .X) = 0 := by
  let c (u : PauliWord (n + 3)) := (placed s u).coeff Q
  have ident (a : Pauli) : a.combine .I = a := by cases a <;> rfl
  have preserveT {a q : Pauli} (h : Transverse a) (hq : q = .I ∨ q = .Z) :
      Transverse (a.combine q) := by rcases h with h | h <;> rcases hq with g | g <;> simp [h, g, Transverse, Pauli.combine]
  have nonI : v 0 ≠ .I ∧ v (Fin.last (n + 2)) ≠ .I := by
    have nf : v f ≠ .I := by rcases hf with h | h <;> simp [h]
    rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  have eq := open_maximal_row (n := n + 1) (by omega) p hQ s hs v nonI.1 nonI.2
  have kill (u : PauliWord (n + 3)) (x : (v e).combine (u e) ≠ .I)
      (y : Transverse ((v f).combine (u f))) : termResponse c v u = 0 := by
    have z := open_transverse_top_zero hN p hp hQ s hs (v.combine u) e f ends x y
    simp [termResponse, c, z]
  have zfield (i : Fin (n + 3)) : termResponse c v (fieldWord i .Z) = 0 := by
    by_cases h : i = e
    · subst i; simp [termResponse, (field_phase v e .Z).1, (field_phase v e .Z).2, he]
    · apply kill
      · simp [fieldWord, he, Ne.symm h, Pauli.combine]
      · apply preserveT hf; unfold fieldWord; split <;> simp
  have xfield (i : Fin (n + 3)) (h : i ≠ f) : termResponse c v (fieldWord i .X) = 0 := by
    apply kill
    · by_cases g : i = e
      · subst i; simp [fieldWord, he, Pauli.combine]
      · simp [fieldWord, he, Ne.symm g, Pauli.combine]
    · simpa [fieldWord, Ne.symm h, ident] using hf
  have bond (i : Fin (n + 2)) (ne : i ≠ b) : termResponse c v (bondWord i.castSucc) = 0 := by
    have a : e ≠ i.castSucc := fun h => ne (touch i (Or.inl h.symm))
    have d : e ≠ i.succ := fun h => ne (touch i (Or.inr h.symm))
    have nx : offset i.castSucc 1 = i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
    apply kill
    · simp [bondWord, nx, a, d, he, Pauli.combine]
    · apply preserveT hf; unfold bondWord; split <;> simp
  change (∑ i : Fin (n + 2), (p.J : ℂ) * termResponse c v (bondWord i.castSucc)) +
    (∑ i : Fin (n + 3), ((p.g : ℂ) * termResponse c v (fieldWord i .X) +
      (p.h : ℂ) * termResponse c v (fieldWord i .Z))) = 0 at eq
  simp only [zfield, mul_zero, add_zero] at eq
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _) (fun i _ h => by rw [bond i h, mul_zero]),
    Finset.sum_eq_single_of_mem f (Finset.mem_univ _) (fun i _ h => by rw [xfield i h, mul_zero])] at eq
  exact eq

private lemma open_boundary_left {N n : ℕ} (hN : 3 * (n + 3) + 4 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 3) ≤ N) (a b : Pauli) (mid : PauliWord n) (hb : Transverse b) :
    (p.J : ℂ) * (zPhase a * (placed (offset s 1) (frame (a.combine .Z) mid b)).coeff Q) +
      (p.g : ℂ) * (xPhase b * (placed s (frame .Z (Fin.cons a mid) (b.combine .X))).coeff Q) = 0 := by
  let v := frame .Z (Fin.cons a mid) b
  let r := Fin.last (n + 2)
  have vs : v = Fin.cons .Z (Fin.cons a (Fin.snoc mid b)) := by
    simp only [v, frame, Fin.cons_snoc_eq_snoc_cons]
  have first : v 0 = .Z := frame_first ..
  have last : v r = b := frame_last ..
  have next : offset (0 : Fin (n + 3)) 1 = (0 : Fin (n + 2)).succ := Fin.ext (Nat.mod_eq_of_lt (by change 1 < n + 3; omega))
  have second : v (offset 0 1) = a := by rw [next, vs]; simp
  have eq := open_oneZ_boundary_row hN p hp hQ s hs v 0 r (Or.inl ⟨rfl, rfl⟩) first (last ▸ hb) 0 (by intro i hi; simpa using hi)
  have ne : (0 : Fin (n + 3)) ≠ offset 0 1 := by rw [next]; exact Ne.symm (Fin.succ_ne_zero _)
  have factor := bond_phase v 0 ne
  have bond : v.combine (bondWord 0) = Fin.cons .I (frame (a.combine .Z) mid b) := by
    rw [vs, combine_bond_head]; rfl
  have field : v.combine (fieldWord r .X) = frame .Z (Fin.cons a mid) (b.combine .X) := by
    simp only [v, r, frame_as_snoc, combine_field_last]
  dsimp only at eq
  simp only [Fin.castSucc_zero] at eq
  rw [termResponse, termResponse, factor.1, factor.2, (field_phase v r .X).1, (field_phase v r .X).2,
    first, second, last, bond, field, placed_cons_I s _ (by omega) (by omega)] at eq
  simpa only [show Pauli.Z.phase .Z = 1 from rfl, one_mul, zPhase, xPhase] using eq

private lemma open_boundary_right {N n : ℕ} (hN : 3 * (n + 3) + 4 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 3) ≤ N) (a b : Pauli) (mid : PauliWord n) (hb : Transverse b) :
    (p.J : ℂ) * (zPhase a * (placed s (frame b mid (a.combine .Z))).coeff Q) +
      (p.g : ℂ) * (xPhase b * (placed s (frame (b.combine .X) (Fin.snoc mid a) .Z)).coeff Q) = 0 := by
  let v := frame b (Fin.snoc mid a) .Z
  let r := Fin.last (n + 2)
  let d := Fin.last (n + 1)
  have vs : v = Fin.snoc (Fin.snoc (Fin.cons b mid) a) .Z := by
    simp only [v, frame_as_snoc, Fin.cons_snoc_eq_snoc_cons]
  have first : v 0 = b := frame_first ..
  have last : v r = .Z := frame_last ..
  have next : offset d.castSucc 1 = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
  have prev : v d.castSucc = a := by rw [vs]; simp [d]
  have eq := open_oneZ_boundary_row hN p hp hQ s hs v r 0 (Or.inr ⟨rfl, rfl⟩) last (first ▸ hb) d (by intro i hi; simpa [r, d] using hi)
  have ne : d.castSucc ≠ offset d.castSucc 1 := by rw [next]; exact Fin.castSucc_ne_last _
  have factor := bond_phase v d.castSucc ne
  have bond : v.combine (bondWord d.castSucc) = Fin.snoc (frame b mid (a.combine .Z)) .I := by
    rw [vs, show d = Fin.last (n + 1) from rfl, combine_bond_last, frame_as_snoc]; rfl
  have field : v.combine (fieldWord 0 .X) = frame (b.combine .X) (Fin.snoc mid a) .Z :=
    combine_field_head _ _ _
  dsimp only at eq
  rw [termResponse, termResponse, factor.1, factor.2, next, (field_phase v 0 .X).1, (field_phase v 0 .X).2,
    first, last, prev, bond, field, placed_snoc_I s _ (by omega)] at eq
  simpa only [show Pauli.Z.phase .Z = 1 from rfl, mul_one, zPhase, xPhase] using eq

private lemma zPhase_X_ne : zPhase .X ≠ 0 := by
  intro he; have := congrArg Complex.im he; norm_num [zPhase, Pauli.phase] at this

private lemma zPhase_Y_ne : zPhase .Y ≠ 0 := by
  intro he; have := congrArg Complex.im he; norm_num [zPhase, Pauli.phase] at this

private lemma open_lower_Xleft {N n : ℕ} (hN : 3 * (n + 3) + 4 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 3) ≤ N) (mid : PauliWord n) (b : Pauli) (hb : Transverse b) :
    (placed s (frame .X mid b)).coeff Q = 0 := by
  have nJ : (p.J : ℂ) ≠ 0 := by exact_mod_cast hp.1
  have z (a : Pauli) (ne : zPhase a ≠ 0) : (placed s (frame .X mid (a.combine .Z))).coeff Q = 0 := by
    have eq := open_boundary_right hN p hp hQ s hs a .X mid (Or.inl rfl)
    rw [show xPhase .X = 0 from sub_self _, zero_mul, mul_zero, add_zero] at eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nJ)).resolve_left ne
  rcases hb with rfl | rfl
  · exact z .Y zPhase_Y_ne
  · exact z .X zPhase_X_ne

private lemma open_lower_Xright {N n : ℕ} (hN : 3 * (n + 3) + 4 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs1 : 1 ≤ s.val) (hs2 : s.val + (n + 2) ≤ N) (mid : PauliWord n)
    (b : Pauli) (hb : Transverse b) :
    (placed s (frame b mid .X)).coeff Q = 0 := by
  let j : Fin N := ⟨s.val - 1, by omega⟩
  have prev : offset j 1 = s := by
    ext; simp [j, Chain.offset, Nat.mod_eq_of_lt (by omega : s.val - 1 + 1 < N)]; omega
  have nJ : (p.J : ℂ) ≠ 0 := by exact_mod_cast hp.1
  have z (a : Pauli) (ne : zPhase a ≠ 0) : (placed s (frame (a.combine .Z) mid .X)).coeff Q = 0 := by
    have eq := open_boundary_left hN p hp hQ j (by dsimp [j]; omega) a .X mid (Or.inl rfl)
    rw [show xPhase .X = 0 from sub_self _, zero_mul, mul_zero, add_zero, prev] at eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nJ)).resolve_left ne
  rcases hb with rfl | rfl
  · exact z .Y zPhase_Y_ne
  · exact z .X zPhase_X_ne

private lemma open_YY_from_right {N n : ℕ} (hN : 3 * (n + 3) + 4 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 3) ≤ N) (mid : PauliWord n) :
    (p.J : ℂ) * (placed s (frame .Y mid .Y)).coeff Q +
      (p.g : ℂ) * (placed s (frame .Z (Fin.snoc mid .X) .Z)).coeff Q = 0 := by
  have e := open_boundary_right hN p hp hQ s hs .X .Y mid (Or.inr rfl)
  simp only [Pauli.combine] at e
  rw [show xPhase .Y = zPhase .X from rfl] at e
  have hz : zPhase .X * ((p.J : ℂ) * (placed s (frame .Y mid .Y)).coeff Q +
      (p.g : ℂ) * (placed s (frame .Z (Fin.snoc mid .X) .Z)).coeff Q) = 0 := by linear_combination e
  exact (mul_eq_zero.mp hz).resolve_left zPhase_X_ne

private lemma open_doubleZ_transfer {N n : ℕ} (hN : 3 * (n + 3) + 4 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 4) ≤ N) (mid : PauliWord n) :
    (placed s (frame .Z (Fin.cons .X mid) .Z)).coeff Q =
      (placed (offset s 1) (frame .Z (Fin.snoc mid .X) .Z)).coeff Q := by
  have l := open_boundary_left hN p hp hQ s (by omega) .X .Y mid (Or.inr rfl)
  simp only [Pauli.combine] at l
  rw [show xPhase .Y = zPhase .X from rfl] at l
  have e : (p.J : ℂ) * (placed (offset s 1) (frame .Y mid .Y)).coeff Q +
      (p.g : ℂ) * (placed s (frame .Z (Fin.cons .X mid) .Z)).coeff Q = 0 := by
    have hz : zPhase .X * ((p.J : ℂ) * (placed (offset s 1) (frame .Y mid .Y)).coeff Q +
        (p.g : ℂ) * (placed s (frame .Z (Fin.cons .X mid) .Z)).coeff Q) = 0 := by linear_combination l
    exact (mul_eq_zero.mp hz).resolve_left zPhase_X_ne
  have hs1 : (offset s 1).val + (n + 3) ≤ N := by
    simp [Chain.offset, Nat.mod_eq_of_lt (by omega : s.val + 1 < N)]; omega
  have r := open_YY_from_right hN p hp hQ (offset s 1) hs1 mid
  have diff : (p.g : ℂ) * ((placed s (frame .Z (Fin.cons .X mid) .Z)).coeff Q -
      (placed (offset s 1) (frame .Z (Fin.snoc mid .X) .Z)).coeff Q) = 0 := by
    linear_combination e - r
  exact sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left (by exact_mod_cast hp.2.1))

private lemma open_doubleZ_nonX_zero {N n : ℕ} (hN : 3 * (n + 3) + 4 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 3) ≤ N) (xs : PauliWord (n + 1)) (i : Fin (n + 1))
    (hi : xs i ≠ .X) : (placed s (frame .Z xs .Z)).coeff Q = 0 := by
  apply open_rotation_nonX (by omega) (fun s xs => (placed s (frame .Z xs .Z)).coeff Q) _ _
    (open_doubleZ_transfer hN p hp hQ) s hs xs i hi
  · intro j hj u hu
    have e := open_boundary_left hN p hp hQ j (by omega) (u 0) .Y (Fin.tail u) (Or.inr rfl)
    have hj1 : (offset j 1).val + (n + 3) ≤ N := by
      simp [Chain.offset, Nat.mod_eq_of_lt (by omega : j.val + 1 < N)]; omega
    have z : zPhase (u 0) * (placed (offset j 1) (frame ((u 0).combine .Z) (Fin.tail u) .Y)).coeff Q = 0 := by
      cases h0 : u 0 with
      | X => exact (hu h0).elim
      | I => simp [zPhase, Pauli.phase]
      | Z => simp [zPhase, Pauli.phase]
      | Y => rw [show Pauli.Y.combine .Z = .X from rfl, open_lower_Xleft hN p hp hQ _ hj1 _ _ (Or.inr rfl), mul_zero]
    rw [z, mul_zero, zero_add, show xPhase .Y = zPhase .X from rfl, Fin.cons_self_tail] at e
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by exact_mod_cast hp.2.1))).resolve_left zPhase_X_ne
  · intro j hj1 hj2 u hu
    have e := open_boundary_right hN p hp hQ j hj2 (u (Fin.last n)) .Y (Fin.init u) (Or.inr rfl)
    have z : zPhase (u (Fin.last n)) * (placed j (frame .Y (Fin.init u) ((u (Fin.last n)).combine .Z))).coeff Q = 0 := by
      cases hl : u (Fin.last n) with
      | X => exact (hu hl).elim
      | I => simp [zPhase, Pauli.phase]
      | Z => simp [zPhase, Pauli.phase]
      | Y => rw [show Pauli.Y.combine .Z = .X from rfl,
                 open_lower_Xright hN p hp hQ j hj1 (by omega) _ _ (Or.inr rfl), mul_zero]
    rw [z, mul_zero, zero_add, show xPhase .Y = zPhase .X from rfl, Fin.snoc_init_self] at e
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by exact_mod_cast hp.2.1))).resolve_left zPhase_X_ne

private lemma open_doubleZ_site_independent {N n : ℕ} (hN : 3 * (n + 3) + 4 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s t : Fin N) (hs : s.val + (n + 3) ≤ N) (ht : t.val + (n + 3) ≤ N) :
    (placed s (pureWord n .Z .Z)).coeff Q = (placed t (pureWord n .Z .Z)).coeff Q :=
  open_rotation_constant (fun s xs => (placed s (frame .Z xs .Z)).coeff Q)
    (open_doubleZ_transfer hN p hp hQ) s t hs ht

private lemma open_top_other_zero {N n : ℕ} (hN : 3 * (n + 3) + 4 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs : s.val + (n + 3) ≤ N) (v : PauliWord (n + 3))
    (l : v 0 ≠ .I) (r : v (Fin.last (n + 2)) ≠ .I) (ne : v ≠ pureWord n .Z .Z) :
    (placed s v).coeff Q = 0 := by
  by_cases a : v 0 = .Z
  · by_cases b : v (Fin.last (n + 2)) = .Z
    · let xs : PauliWord (n + 1) := Fin.init (Fin.tail v)
      have eq : frame (v 0) xs (v (Fin.last (n + 2))) = v := split_frame v
      rw [a, b] at eq
      have diff : ∃ i, xs i ≠ .X := by
        by_contra! h
        exact ne (eq.symm.trans (congrArg (fun q : PauliWord (n + 1) => frame .Z q .Z) (funext h)))
      obtain ⟨i, hi⟩ := diff
      rw [← eq]; exact open_doubleZ_nonX_zero hN p hp hQ s hs xs i hi
    · have tr : Transverse (v (Fin.last (n + 2))) := by cases h : v (Fin.last (n + 2)) <;> simp_all [Transverse]
      exact open_transverse_top_zero hN p hp hQ s hs v _ _ (Or.inl ⟨rfl, rfl⟩) l tr
  · have tr : Transverse (v 0) := by cases h : v 0 <;> simp_all [Transverse]
    exact open_transverse_top_zero hN p hp hQ s hs v _ _ (Or.inr ⟨rfl, rfl⟩) r tr

private lemma open_lower_other_zero {N n : ℕ} (hN : 3 * (n + 3) + 4 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs1 : 1 ≤ s.val) (hs2 : s.val + (n + 3) ≤ N) (v : PauliWord (n + 2))
    (l : Transverse (v 0)) (r : Transverse (v (Fin.last (n + 1))))
    (ne : v ≠ frame .Y (fun _ : Fin n => .X) .Y) : (placed s v).coeff Q = 0 := by
  let xs : PauliWord n := Fin.init (Fin.tail v)
  have eq : frame (v 0) xs (v (Fin.last (n + 1))) = v := split_frame v
  rcases l with x | y
  · rw [x] at eq; rw [← eq]; exact open_lower_Xleft hN p hp hQ s hs2 xs _ r
  rcases r with x | z
  · rw [x, y] at eq; rw [← eq]; exact open_lower_Xright hN p hp hQ s hs1 (by omega) xs .Y (Or.inr rfl)
  rw [y, z] at eq
  have diff : ∃ i, xs i ≠ .X := by
    by_contra! h
    exact ne (eq.symm.trans (congrArg (fun q : PauliWord n => frame .Y q .Y) (funext h)))
  obtain ⟨i, hi⟩ := diff
  have dz := open_doubleZ_nonX_zero hN p hp hQ s hs2 (Fin.snoc xs .X) i.castSucc (by simpa using hi)
  have e := open_YY_from_right hN p hp hQ s hs2 xs
  rw [dz, mul_zero, add_zero, eq] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast hp.1)

private lemma open_shorter_open_row {N n : ℕ} (hN : 3 * (n + 3) + 4 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s : Fin N) (hs1 : 1 ≤ s.val) (hs2 : s.val + (n + 3) ≤ N) (v : PauliWord (n + 2))
    (l : Transverse (v 0)) (r : Transverse (v (Fin.last (n + 1)))) :
    let c (u : PauliWord (n + 2)) := (placed s u).coeff Q
    (∑ i : Fin (n + 1), (p.J : ℂ) * termResponse c v (bondWord i.castSucc)) +
    (∑ i : Fin (n + 2), ((p.g : ℂ) * termResponse c v (fieldWord i .X) +
      (p.h : ℂ) * termResponse c v (fieldWord i .Z))) = 0 := by
  apply open_open_row (by omega) (by omega) (by omega) p hQ s hs1 hs2 v
  intro j u a b wide ends
  have h : (u a = .Z ∧ Transverse (u b)) ∨ (Transverse (u a) ∧ u b = .Z) := by
    rcases ends with ⟨x, y⟩ | ⟨x, y⟩
    · exact Or.inl ⟨x, y ▸ r⟩
    · exact Or.inr ⟨x ▸ l, y⟩
  have nonI (x : Pauli) (tr : Transverse x) : x ≠ .I := by rcases tr with h | h <;> simp [h]
  apply open_lift_endpoint_zero (by omega : 0 < n + 3) (by omega : (n + 4) + (n + 3) ≤ N) hQ.1
    (fun x y => (x = .Z ∧ Transverse y) ∨ (Transverse x ∧ y = .Z))
    (fun site hsite word hw => open_singleZ_zero hN p hp hQ site hsite word hw) j a b (by omega) u _ _ h
  · rcases h with ⟨z, _⟩ | ⟨t, _⟩
    · simp [z]
    · exact nonI _ t
  · rcases h with ⟨_, t⟩ | ⟨_, z⟩
    · exact nonI _ t
    · simp [z]

/-- Finite-horizon Chiba IV C: `(2n + 3) h D = 0` on open chains with `N ≥ 3 * (n + 3) + 4`. -/
private lemma open_D_zero {N n : ℕ} (hN : 3 * (n + 3) + 4 ≤ N) (p : AxisParameters)
    (hp : nonzeroCouplings p) {Q : Op (Fin 2) (Fin N)}
    (hQ : Chain.IsLocalCharge .openFree (n + 3) (axisHamiltonian .openFree p N) Q)
    (s0 : Fin N) (hs0 : s0.val + (n + 3) ≤ N) :
    (placed s0 (pureWord n .Z .Z)).coeff Q = 0 := by
  let D : ℂ := (placed s0 (pureWord n .Z .Z)).coeff Q
  have hD_at (r : Fin N) (hr : r.val + (n + 3) ≤ N) :
      (placed r (pureWord n .Z .Z)).coeff Q = D :=
    open_doubleZ_site_independent hN p hp hQ r s0 hr hs0
  have hYY (r : Fin N) (hr : r.val + (n + 3) ≤ N) :
      (p.J : ℂ) * (placed r (frame .Y (fun _ : Fin n => .X) .Y)).coeff Q = -(p.g : ℂ) * D := by
    have e := open_YY_from_right hN p hp hQ r hr (fun _ : Fin n => .X)
    have hpure : frame .Z (Fin.snoc (fun _ : Fin n => .X) .X) .Z = pureWord n .Z .Z := by
      congr 1; funext i; refine Fin.lastCases (by simp) (fun _ => by simp) i
    rw [hpure, hD_at r hr] at e
    linear_combination e
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have ng : (p.g : ℂ) ≠ 0 := by exact_mod_cast hp.2.1
  -- Step 1: Shorter probe `X^{n+1} Y` at `r` -> `J * coeff(r, X^{n+1} Z) = + h * D`
  have hXZ (r : Fin N) (hr1 : 1 ≤ r.val) (hr2 : r.val + (n + 3) ≤ N) :
      (p.J : ℂ) * (placed r (frame .X (fun _ : Fin n => .X) .Z)).coeff Q = (p.h : ℂ) * D := by
    let v : PauliWord (n + 2) := frame .X (fun _ : Fin n => .X) .Y
    let c (u : PauliWord (n + 2)) := (placed r u).coeff Q
    have row := open_shorter_open_row hN p hp hQ r hr1 hr2 v (Or.inl (frame_first ..)) (Or.inr (frame_last ..))
    have hb (i : Fin (n + 1)) : termResponse c v (bondWord i.castSucc) = 0 := by
      have hne : i.castSucc ≠ offset i.castSucc 1 := by
        intro h; have := congrArg Fin.val h
        simp [Chain.offset, Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 2)] at this
      have hoff : offset i.castSucc 1 = i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
      apply combine_Z_zero_of_transverse c v i.castSucc hne
      · refine Fin.cases (Or.inl (frame_first ..)) (fun t => Or.inl (by
          rw [show t.succ.castSucc = t.castSucc.succ by ext; rfl]
          simp [v, frame])) i
      · rw [hoff]; refine Fin.lastCases (Or.inr (frame_last ..)) (fun _ => Or.inl (by simp [v, frame])) i
    have hX (i : Fin (n + 2)) (hi : i ≠ Fin.last (n + 1)) : termResponse c v (fieldWord i .X) = 0 := by
      apply termResponse_field_X_eq_zero_of_X
      refine Fin.lastCases (fun h => (h rfl).elim) (fun i' _ => ?_) i hi
      refine Fin.cases (frame_first ..) (fun _ => by simp [v, frame, Fin.snoc_castSucc]) i'
    have hZ (i : Fin (n + 2)) (hi : i ≠ 0) : termResponse c v (fieldWord i .Z) = 0 := by
      refine Fin.cases (fun h => (h rfl).elim) (fun i' _ => ?_) i hi
      refine Fin.lastCases ?_ (fun t => ?_) i'
      · have hcomb : v.combine (fieldWord (Fin.last (n + 1)) .Z) = frame .X (fun _ => .X) .X := by
          simp only [v, frame_as_snoc, combine_field_last, Pauli.combine]
        have hz : c (v.combine (fieldWord (Fin.last (n + 1)) .Z)) = 0 := by
          rw [hcomb]; exact open_lower_Xleft hN p hp hQ r hr2 _ _ (Or.inl rfl)
        rw [termResponse]; exact mul_eq_zero_of_right _ (by convert hz using 4; ext; rfl)
      · have hcomb : v.combine (fieldWord t.castSucc.succ .Z) = frame .X (oneY t) .Y := by
          simpa [v, oneY, Pauli.combine] using frame_combine_field_interior .X .Y (fun _ : Fin n => .X) t .Z
        have hz : c (v.combine (fieldWord t.castSucc.succ .Z)) = 0 := by
          rw [hcomb]; exact open_lower_Xleft hN p hp hQ r hr2 _ _ (Or.inr rfl)
        rw [termResponse]; exact mul_eq_zero_of_right _ hz
    change (∑ i : Fin (n + 1), (p.J : ℂ) * termResponse c v (bondWord i.castSucc)) +
      (∑ i : Fin (n + 2), ((p.g : ℂ) * termResponse c v (fieldWord i .X) +
        (p.h : ℂ) * termResponse c v (fieldWord i .Z))) = 0 at row
    simp only [hb, mul_zero, Finset.sum_const_zero, zero_add] at row
    rw [Finset.sum_add_distrib,
      Finset.sum_eq_single_of_mem (Fin.last (n + 1)) (Finset.mem_univ _) (fun i _ hi => by rw [hX i hi, mul_zero]),
      Finset.sum_eq_single_of_mem (0 : Fin (n + 2)) (Finset.mem_univ _) (fun i _ hi => by rw [hZ i hi, mul_zero])] at row
    have hXl : termResponse c v (fieldWord (Fin.last (n + 1)) .X) =
        -(2 * Complex.I) * (placed r (frame .X (fun _ : Fin n => .X) .Z)).coeff Q := by
      have hfp := field_phase v (Fin.last (n + 1)) .X
      have hcomb : v.combine (fieldWord (Fin.last (n + 1)) .X) = frame .X (fun _ : Fin n => .X) .Z := by
        simp only [v, frame_as_snoc, combine_field_last, Pauli.combine]
      rw [termResponse, hfp.1, hfp.2, show v (Fin.last _) = _ from frame_last .., hcomb]; simp only [c, Pauli.phase]; ring
    have hZ0 : termResponse c v (fieldWord 0 .Z) =
        -(2 * Complex.I) * (placed r (frame .Y (fun _ : Fin n => .X) .Y)).coeff Q := by
      have hfp := field_phase v 0 .Z
      have hcomb : v.combine (fieldWord 0 .Z) = frame .Y (fun _ : Fin n => .X) .Y := combine_field_head .Z .X _
      rw [termResponse, hfp.1, hfp.2, show v 0 = _ from frame_first .., hcomb]; simp only [c, Pauli.phase]; ring
    rw [hXl, hZ0] at row
    have hlin : (2 * Complex.I) * (p.g : ℂ) *
        ((p.J : ℂ) * (placed r (frame .X (fun _ : Fin n => .X) .Z)).coeff Q - (p.h : ℂ) * D) = 0 := by
      linear_combination -(p.J : ℂ) * row - (2 * Complex.I) * (p.h : ℂ) * hYY r hr2
    have h0 := (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero h2i ng)
    linear_combination h0
  -- Step 2: Shorter probe `Y X^{n+1}` at `r` -> `J * coeff(r, Z X^{n+1}) = + h * D`
  have hZX (r : Fin N) (hr1 : 1 ≤ r.val) (hr2 : r.val + (n + 3) ≤ N) :
      (p.J : ℂ) * (placed r (frame .Z (fun _ : Fin n => .X) .X)).coeff Q = (p.h : ℂ) * D := by
    let v : PauliWord (n + 2) := frame .Y (fun _ : Fin n => .X) .X
    let c (u : PauliWord (n + 2)) := (placed r u).coeff Q
    have row := open_shorter_open_row hN p hp hQ r hr1 hr2 v (Or.inr (frame_first ..)) (Or.inl (frame_last ..))
    have hb (i : Fin (n + 1)) : termResponse c v (bondWord i.castSucc) = 0 := by
      have hne : i.castSucc ≠ offset i.castSucc 1 := by
        intro h; have := congrArg Fin.val h
        simp [Chain.offset, Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 2)] at this
      have hoff : offset i.castSucc 1 = i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
      apply combine_Z_zero_of_transverse c v i.castSucc hne
      · refine Fin.cases (Or.inr (frame_first ..)) (fun t => Or.inl (by
          rw [show t.succ.castSucc = t.castSucc.succ by ext; rfl]
          simp [v, frame])) i
      · rw [hoff]; refine Fin.lastCases (Or.inl (frame_last ..)) (fun _ => Or.inl (by simp [v, frame])) i
    have hX (i : Fin (n + 2)) (hi : i ≠ 0) : termResponse c v (fieldWord i .X) = 0 := by
      apply termResponse_field_X_eq_zero_of_X
      refine Fin.cases (fun h => (h rfl).elim) (fun i' _ => ?_) i hi
      refine Fin.lastCases (frame_last ..) (fun _ => by simp [v, frame]) i'
    have hZ (i : Fin (n + 2)) (hi : i ≠ Fin.last (n + 1)) : termResponse c v (fieldWord i .Z) = 0 := by
      refine Fin.lastCases (fun h => (h rfl).elim) (fun i' _ => ?_) i hi
      refine Fin.cases ?_ (fun t => ?_) i'
      · have hcomb : v.combine (fieldWord 0 .Z) = frame .X (fun _ => .X) .X := combine_field_head .Z .Y _
        have hz : c (v.combine (fieldWord 0 .Z)) = 0 := by
          rw [hcomb]; exact open_lower_Xleft hN p hp hQ r hr2 _ _ (Or.inl rfl)
        rw [termResponse]; exact mul_eq_zero_of_right _ (by convert hz using 4; ext; rfl)
      · have hcomb : v.combine (fieldWord t.castSucc.succ .Z) = frame .Y (oneY t) .X := by
          simpa [v, oneY, Pauli.combine] using frame_combine_field_interior .Y .X (fun _ : Fin n => .X) t .Z
        have hz : c (v.combine (fieldWord t.castSucc.succ .Z)) = 0 := by
          rw [hcomb]; exact open_lower_Xright hN p hp hQ r hr1 (by omega) _ _ (Or.inr rfl)
        rw [termResponse]; exact mul_eq_zero_of_right _ (by convert hz using 4; ext; rfl)
    change (∑ i : Fin (n + 1), (p.J : ℂ) * termResponse c v (bondWord i.castSucc)) +
      (∑ i : Fin (n + 2), ((p.g : ℂ) * termResponse c v (fieldWord i .X) +
        (p.h : ℂ) * termResponse c v (fieldWord i .Z))) = 0 at row
    simp only [hb, mul_zero, Finset.sum_const_zero, zero_add] at row
    rw [Finset.sum_add_distrib,
      Finset.sum_eq_single_of_mem (0 : Fin (n + 2)) (Finset.mem_univ _) (fun i _ hi => by rw [hX i hi, mul_zero]),
      Finset.sum_eq_single_of_mem (Fin.last (n + 1)) (Finset.mem_univ _) (fun i _ hi => by rw [hZ i hi, mul_zero])] at row
    have hX0 : termResponse c v (fieldWord 0 .X) =
        -(2 * Complex.I) * (placed r (frame .Z (fun _ : Fin n => .X) .X)).coeff Q := by
      have hfp := field_phase v 0 .X
      have hcomb : v.combine (fieldWord 0 .X) = frame .Z (fun _ : Fin n => .X) .X := combine_field_head .X .Y _
      rw [termResponse, hfp.1, hfp.2, show v 0 = _ from frame_first .., hcomb]; simp only [c, Pauli.phase]; ring
    have hZl : termResponse c v (fieldWord (Fin.last (n + 1)) .Z) =
        -(2 * Complex.I) * (placed r (frame .Y (fun _ : Fin n => .X) .Y)).coeff Q := by
      have hfp := field_phase v (Fin.last (n + 1)) .Z
      have hcomb : v.combine (fieldWord (Fin.last (n + 1)) .Z) = frame .Y (fun _ : Fin n => .X) .Y := by
        simp only [v, frame_as_snoc, combine_field_last, Pauli.combine]
      rw [termResponse, hfp.1, hfp.2, show v (Fin.last _) = _ from frame_last .., hcomb]; simp only [c, Pauli.phase]; ring
    rw [hX0, hZl] at row
    have hlin : (2 * Complex.I) * (p.g : ℂ) *
        ((p.J : ℂ) * (placed r (frame .Z (fun _ : Fin n => .X) .X)).coeff Q - (p.h : ℂ) * D) = 0 := by
      linear_combination -(p.J : ℂ) * row - (2 * Complex.I) * (p.h : ℂ) * hYY r hr2
    have h0 := (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero h2i ng)
    linear_combination h0
  -- Step 3: Probe `Z (oneY j) Z` at `r` -> bond 0 + bond (n + 1) + 2i h D = 0!
  have hZYZ (r : Fin N) (hr : r.val + (n + 3) ≤ N) (j : Fin (n + 1)) :
      (p.J : ℂ) * (termResponse (fun u => (placed r u).coeff Q) (frame .Z (oneY j) .Z) (bondWord 0) +
        termResponse (fun u => (placed r u).coeff Q) (frame .Z (oneY j) .Z) (bondWord (Fin.last (n + 1)).castSucc)) +
      (2 * Complex.I) * (p.h : ℂ) * D = 0 := by
    let v := frame .Z (oneY j) .Z
    let c (u : PauliWord (n + 3)) := (placed r u).coeff Q
    have row := open_maximal_row (n := n + 1) (by omega) p hQ r hr v (by simp [v]) (by simp [v])
    have hb (i : Fin (n + 2)) (hi0 : i ≠ 0) (hil : i ≠ Fin.last (n + 1)) :
        termResponse c v (bondWord i.castSucc) = 0 := by
      have hne : i.castSucc ≠ offset i.castSucc 1 := by
        intro h; have := congrArg Fin.val h
        simp [Chain.offset, Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 3)] at this
      have hoff : offset i.castSucc 1 = i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
      apply combine_Z_zero_of_transverse c v i.castSucc hne
      · let t : Fin (n + 1) := ⟨i.val - 1, by omega⟩
        rw [show i.castSucc = t.castSucc.succ by ext; dsimp [t]; have : i.val ≠ 0 := fun h => hi0 (Fin.ext h); omega]
        by_cases ht : t = j <;> simp [v, frame, oneY, ht, Transverse]
      · rw [hoff]
        have hilt : i.val < n + 1 := by
          have := i.isLt; have : i.val ≠ n + 1 := fun h => hil (Fin.ext h); omega
        let t : Fin (n + 1) := ⟨i.val, hilt⟩
        rw [show i.succ = t.castSucc.succ by ext; rfl]
        by_cases ht : t = j <;> simp [v, frame, oneY, ht, Transverse]
    have hX (i : Fin (n + 3)) : termResponse c v (fieldWord i .X) = 0 := by
      refine Fin.cases ?_ (fun i' => ?_) i
      · have hcomb : v.combine (fieldWord 0 .X) = frame .Y (oneY j) .Z := combine_field_head .X .Z _
        have hz : c (v.combine (fieldWord 0 .X)) = 0 := by
          rw [hcomb]; exact open_singleZ_zero hN p hp hQ r hr _ (Or.inr ⟨Or.inr (frame_first ..), frame_last ..⟩)
        rw [termResponse]; exact mul_eq_zero_of_right _ hz
      · refine Fin.lastCases ?_ (fun t => ?_) i'
        · have hcomb : v.combine (fieldWord (Fin.last (n + 2)) .X) = frame .Z (oneY j) .Y := by
            simp only [v, frame_as_snoc, combine_field_last, Pauli.combine]
          have hz : c (v.combine (fieldWord (Fin.last (n + 2)) .X)) = 0 := by
            rw [hcomb]; exact open_singleZ_zero hN p hp hQ r hr _ (Or.inl ⟨frame_first .., Or.inr (frame_last ..)⟩)
          rw [termResponse]; exact mul_eq_zero_of_right _ (by convert hz using 4; ext; rfl)
        · by_cases ht : t = j
          · subst ht
            have hcomb : v.combine (fieldWord t.castSucc.succ .X) = frame .Z (Function.update (oneY t) t .Z) .Z := by
              simpa [v, oneY, Pauli.combine] using frame_combine_field_interior .Z .Z (oneY t) t .X
            have hz : c (v.combine (fieldWord t.castSucc.succ .X)) = 0 := by
              rw [hcomb]; exact open_doubleZ_nonX_zero hN p hp hQ r hr _ t (by simp)
            rw [termResponse]; exact mul_eq_zero_of_right _ hz
          · apply termResponse_field_X_eq_zero_of_X; simp [v, frame, oneY, ht]
    have hZ (i : Fin (n + 3)) (hi : i ≠ j.castSucc.succ) : termResponse c v (fieldWord i .Z) = 0 := by
      refine Fin.cases (fun _ => termResponse_field_Z_eq_zero_of_Z c v 0 (frame_first ..)) (fun i' hi' => ?_) i hi
      refine Fin.lastCases (fun _ => termResponse_field_Z_eq_zero_of_Z c v _ (frame_last ..)) (fun t ht' => ?_) i' hi'
      have hne : t ≠ j := fun h => ht' (by rw [h])
      have hcomb : v.combine (fieldWord t.castSucc.succ .Z) = frame .Z (Function.update (oneY j) t .Y) .Z := by
        simpa [v, oneY, hne, Pauli.combine] using frame_combine_field_interior .Z .Z (oneY j) t .Z
      have hz : c (v.combine (fieldWord t.castSucc.succ .Z)) = 0 := by
        rw [hcomb]; exact open_doubleZ_nonX_zero hN p hp hQ r hr _ j (by simp [hne.symm, oneY])
      rw [termResponse]; exact mul_eq_zero_of_right _ hz
    change (∑ i : Fin (n + 2), (p.J : ℂ) * termResponse c v (bondWord i.castSucc)) +
      (∑ i : Fin (n + 3), ((p.g : ℂ) * termResponse c v (fieldWord i .X) +
        (p.h : ℂ) * termResponse c v (fieldWord i .Z))) = 0 at row
    simp only [hX, mul_zero, zero_add] at row
    have h0l : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
    rw [← Finset.sum_subset (Finset.subset_univ ({0, Fin.last (n + 1)} : Finset (Fin (n + 2))))
      (fun i _ hi => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; rw [hb i hi.1 hi.2, mul_zero]),
      Finset.sum_pair h0l,
      Finset.sum_eq_single_of_mem j.castSucc.succ (Finset.mem_univ _) (fun i _ hi => by rw [hZ i hi, mul_zero])] at row
    have hZj : termResponse c v (fieldWord j.castSucc.succ .Z) = (2 * Complex.I) * D := by
      have hfp := field_phase v j.castSucc.succ .Z
      have hvj : v j.castSucc.succ = .Y := by simp [v, frame, oneY]
      have hcomb : v.combine (fieldWord j.castSucc.succ .Z) = pureWord n .Z .Z := by
        rw [frame_combine_field_interior, oneY_combine_Z_self]; rfl
      rw [termResponse, hfp.1, hfp.2, hvj, hcomb]
      change _ * (placed r (pureWord n .Z .Z)).coeff Q = _
      rw [hD_at r hr]; simp only [Pauli.phase]; ring
    simp only [Fin.castSucc_zero, hZj] at row
    linear_combination row
  -- Step 4: Case split `n = 0` vs `n = m + 1`!
  cases n with
  | zero =>
    let r : Fin N := ⟨1, by omega⟩
    have hr : r.val + 3 ≤ N := by dsimp [r]; omega
    have hz := hZYZ r hr 0
    have hL0 : termResponse (fun u => (placed r u).coeff Q) (frame .Z (oneY (0 : Fin 1)) .Z) (bondWord 0) =
        (2 * Complex.I) * (placed (offset r 1) (frame .X (fun _ : Fin 0 => .X) .Z)).coeff Q := by
      have hne : (0 : Fin 3) ≠ offset 0 1 := by decide
      have hbp := bond_phase (frame .Z (oneY (0 : Fin 1)) .Z) 0 hne
      have hv0 : frame .Z (oneY (0 : Fin 1)) .Z 0 = .Z := rfl
      have hv1 : frame .Z (oneY (0 : Fin 1)) .Z (offset 0 1) = .Y := rfl
      have hcomb : (frame .Z (oneY (0 : Fin 1)) .Z).combine (bondWord 0) =
          Fin.cons .I (frame .X (fun _ : Fin 0 => .X) .Z) := by funext i; fin_cases i <;> rfl
      rw [termResponse, hbp.1, hbp.2, hv0, hv1, hcomb, placed_cons_I r _ (by omega) (by omega)]
      simp only [Pauli.phase]; ring
    have hR0 : termResponse (fun u => (placed r u).coeff Q) (frame .Z (oneY (0 : Fin 1)) .Z)
        (bondWord (Fin.last 1).castSucc) =
        (2 * Complex.I) * (placed r (frame .Z (fun _ : Fin 0 => .X) .X)).coeff Q := by
      have hne : (Fin.last 1 : Fin 2).castSucc ≠ offset (Fin.last 1 : Fin 2).castSucc 1 := by decide
      have hbp := bond_phase (frame .Z (oneY (0 : Fin 1)) .Z) (Fin.last 1).castSucc hne
      have hv1 : frame .Z (oneY (0 : Fin 1)) .Z (Fin.last 1).castSucc = .Y := rfl
      have hv2 : frame .Z (oneY (0 : Fin 1)) .Z (offset (Fin.last 1).castSucc 1) = .Z := rfl
      have hcomb : (frame .Z (oneY (0 : Fin 1)) .Z).combine (bondWord (Fin.last 1).castSucc) =
          Fin.snoc (frame .Z (fun _ : Fin 0 => .X) .X) .I := by funext i; fin_cases i <;> rfl
      rw [termResponse, hbp.1, hbp.2, hv1, hv2, hcomb, placed_snoc_I r _ (by omega)]
      simp only [Pauli.phase]; ring
    rw [hL0, hR0] at hz
    have hxz := hXZ (offset r 1) (by simp [r, Chain.offset, Nat.mod_eq_of_lt (by omega : 2 < N)])
      (by simp [r, Chain.offset, Nat.mod_eq_of_lt (by omega : 2 < N)]; omega)
    have hzx := hZX r (by dsimp [r]; omega) hr
    have h3 : (2 * Complex.I) * (3 * (p.h : ℂ) * D) = 0 := by
      linear_combination hz - (2 * Complex.I) * hxz - (2 * Complex.I) * hzx
    have hD0 := (mul_eq_zero.mp h3).resolve_left h2i
    have h3h : (3 * (p.h : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hp.2.2)
    exact (mul_eq_zero.mp hD0).resolve_left h3h
  | succ m =>
    -- Define `aVal k r = coeff(r, frame .Z (oneY k) .Y)` and `bVal k r = coeff(r, frame .Y (oneY k) .Z)`
    let aVal (k : Fin (m + 1)) (r : Fin N) : ℂ := (placed r (frame .Z (oneY k) .Y)).coeff Q
    let bVal (k : Fin (m + 1)) (r : Fin N) : ℂ := (placed r (frame .Y (oneY k) .Z)).coeff Q
    -- Shorter probe `frame .Y (oneY k) .Y` at `r` -> `J * (aVal k r + bVal k r) = - h * D`!
    have hsum_ab (k : Fin (m + 1)) (r : Fin N) (hr1 : 1 ≤ r.val) (hr2 : r.val + (m + 4) ≤ N) :
        (p.J : ℂ) * (aVal k r + bVal k r) = -(p.h : ℂ) * D := by
      let v : PauliWord (m + 3) := frame .Y (oneY k) .Y
      let c (u : PauliWord (m + 3)) := (placed r u).coeff Q
      have row := open_shorter_open_row hN p hp hQ r hr1 hr2 v (Or.inr (frame_first ..)) (Or.inr (frame_last ..))
      have hb (i : Fin (m + 2)) : termResponse c v (bondWord i.castSucc) = 0 := by
        have hne : i.castSucc ≠ offset i.castSucc 1 := by
          intro h; have := congrArg Fin.val h
          simp [Chain.offset, Nat.mod_eq_of_lt (by omega : i.val + 1 < m + 3)] at this
        have hoff : offset i.castSucc 1 = i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
        apply combine_Z_zero_of_transverse c v i.castSucc hne
        · refine Fin.cases (Or.inr (frame_first ..)) (fun t => by
            change Transverse (v t.succ.castSucc)
            rw [show t.succ.castSucc = t.castSucc.succ by ext; rfl]
            by_cases ht : t = k <;> simp [v, frame, oneY, ht, Transverse]) i
        · rw [hoff]
          refine Fin.lastCases (Or.inr (frame_last ..)) (fun t => by by_cases ht : t = k <;> simp [v, frame, oneY, ht, Transverse]) i
      have hX (i : Fin (m + 3)) (hi0 : i ≠ 0) (hil : i ≠ Fin.last (m + 2)) :
          termResponse c v (fieldWord i .X) = 0 := by
        refine Fin.cases (fun h _ => (h rfl).elim) (fun i' _ hi' => ?_) i hi0 hil
        refine Fin.lastCases (fun h => (h rfl).elim) (fun t _ => ?_) i' hi' 
        by_cases ht : t = k
        · subst ht
          have hcomb : v.combine (fieldWord t.castSucc.succ .X) = frame .Y (Function.update (oneY t) t .Z) .Y := by
            simpa [v, oneY, Pauli.combine] using frame_combine_field_interior .Y .Y (oneY t) t .X
          have hz : c (v.combine (fieldWord t.castSucc.succ .X)) = 0 := by
            rw [hcomb]
            apply open_lower_other_zero hN p hp hQ r hr1 hr2 _ (Or.inr (frame_first ..)) (Or.inr (frame_last ..))
            intro heq
            have := congrFun heq t.castSucc.succ
            simp [frame] at this
          rw [termResponse]; exact mul_eq_zero_of_right _ hz
        · apply termResponse_field_X_eq_zero_of_X; simp [v, frame, oneY, ht]
      have hZ (i : Fin (m + 3)) (hi : i ≠ k.castSucc.succ) : termResponse c v (fieldWord i .Z) = 0 := by
        refine Fin.cases (fun _ => ?_) (fun i' hi' => ?_) i hi
        · have hcomb : v.combine (fieldWord 0 .Z) = frame .X (oneY k) .Y := combine_field_head .Z .Y _
          have hz : c (v.combine (fieldWord 0 .Z)) = 0 := by
            rw [hcomb]; exact open_lower_Xleft hN p hp hQ r hr2 _ _ (Or.inr rfl)
          rw [termResponse]; exact mul_eq_zero_of_right _ hz
        · refine Fin.lastCases (fun _ => ?_) (fun t ht' => ?_) i' hi'
          · have hcomb : v.combine (fieldWord (Fin.last (m + 2)) .Z) = frame .Y (oneY k) .X := by
              simp only [v, frame_as_snoc, combine_field_last, Pauli.combine]
            have hz : c (v.combine (fieldWord (Fin.last (m + 2)) .Z)) = 0 := by
              rw [hcomb]; exact open_lower_Xright hN p hp hQ r hr1 (by omega) _ _ (Or.inr rfl)
            rw [termResponse]; exact mul_eq_zero_of_right _ (by convert hz using 4; ext; rfl)
          · have hne : t ≠ k := fun h => ht' (by rw [h])
            have hcomb : v.combine (fieldWord t.castSucc.succ .Z) = frame .Y (Function.update (oneY k) t .Y) .Y := by
              simpa [v, oneY, hne, Pauli.combine] using frame_combine_field_interior .Y .Y (oneY k) t .Z
            have hz : c (v.combine (fieldWord t.castSucc.succ .Z)) = 0 := by
              rw [hcomb]
              apply open_lower_other_zero hN p hp hQ r hr1 hr2 _ (Or.inr (frame_first ..)) (Or.inr (frame_last ..))
              intro heq
              have := congrFun heq k.castSucc.succ
              simp [frame, hne.symm, oneY] at this
            rw [termResponse]; exact mul_eq_zero_of_right _ hz
      change (∑ i : Fin (m + 2), (p.J : ℂ) * termResponse c v (bondWord i.castSucc)) +
        (∑ i : Fin (m + 3), ((p.g : ℂ) * termResponse c v (fieldWord i .X) +
          (p.h : ℂ) * termResponse c v (fieldWord i .Z))) = 0 at row
      simp only [hb, mul_zero, Finset.sum_const_zero, zero_add] at row
      have h0l : (0 : Fin (m + 3)) ≠ Fin.last (m + 2) := by simp [Fin.ext_iff]
      rw [Finset.sum_add_distrib,
        ← Finset.sum_subset (Finset.subset_univ ({0, Fin.last (m + 2)} : Finset (Fin (m + 3))))
          (fun i _ hi => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; rw [hX i hi.1 hi.2, mul_zero]),
        Finset.sum_pair h0l,
        Finset.sum_eq_single_of_mem k.castSucc.succ (Finset.mem_univ _) (fun i _ hi => by rw [hZ i hi, mul_zero])] at row
      have hX0 : termResponse c v (fieldWord 0 .X) = -(2 * Complex.I) * aVal k r := by
        have hfp := field_phase v 0 .X
        have hcomb : v.combine (fieldWord 0 .X) = frame .Z (oneY k) .Y := combine_field_head .X .Y _
        rw [termResponse, hfp.1, hfp.2, show v 0 = _ from frame_first .., hcomb]; simp only [c, aVal, Pauli.phase]; ring
      have hXl : termResponse c v (fieldWord (Fin.last (m + 2)) .X) = -(2 * Complex.I) * bVal k r := by
        have hfp := field_phase v (Fin.last (m + 2)) .X
        have hcomb : v.combine (fieldWord (Fin.last (m + 2)) .X) = frame .Y (oneY k) .Z := by
          simp only [v, frame_as_snoc, combine_field_last, Pauli.combine]
        rw [termResponse, hfp.1, hfp.2, show v (Fin.last _) = _ from frame_last .., hcomb]; simp only [c, bVal, Pauli.phase]; ring
      have hZk : termResponse c v (fieldWord k.castSucc.succ .Z) =
          (2 * Complex.I) * (placed r (frame .Y (fun _ : Fin (m + 1) => .X) .Y)).coeff Q := by
        have hfp := field_phase v k.castSucc.succ .Z
        have hvk : v k.castSucc.succ = .Y := by simp [v, frame, oneY]
        have hcomb : v.combine (fieldWord k.castSucc.succ .Z) = frame .Y (fun _ : Fin (m + 1) => .X) .Y := by
          rw [frame_combine_field_interior, oneY_combine_Z_self]
        rw [termResponse, hfp.1, hfp.2, hvk, hcomb]; simp only [c, Pauli.phase]; ring
      rw [hX0, hXl, hZk] at row
      have hlin : (2 * Complex.I) * (p.g : ℂ) * ((p.J : ℂ) * (aVal k r + bVal k r) + (p.h : ℂ) * D) = 0 := by
        linear_combination -(p.J : ℂ) * row + (2 * Complex.I) * (p.h : ℂ) * hYY r hr2
      have h0 := (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero h2i ng)
      linear_combination h0
    -- Evaluate the 4 boundary bonds of `frame .Z (oneY j) .Z`!
    have hZbondL_zero (r : Fin N) :
        termResponse (fun u => (placed r u).coeff Q) (frame .Z (oneY (0 : Fin (m + 2))) .Z) (bondWord 0) =
          (2 * Complex.I) * (placed (offset r 1) (frame .X (fun _ : Fin (m + 1) => .X) .Z)).coeff Q := by
      have hoff : offset (0 : Fin (m + 4)) 1 = (0 : Fin (m + 3)).succ := Fin.ext (Nat.mod_eq_of_lt (by change 0 + 1 < m + 4; omega))
      have hne : (0 : Fin (m + 4)) ≠ offset 0 1 := by rw [hoff]; exact Ne.symm (Fin.succ_ne_zero _)
      have hbp := bond_phase (frame .Z (oneY (0 : Fin (m + 2))) .Z) 0 hne
      have hv0 : frame .Z (oneY (0 : Fin (m + 2))) .Z 0 = .Z := frame_first ..
      have hv1 : frame .Z (oneY (0 : Fin (m + 2))) .Z (offset 0 1) = .Y := by
        rw [hoff, show (0 : Fin (m + 3)).succ = (0 : Fin (m + 2)).castSucc.succ by rfl]; simp [frame, oneY]
      have hcomb : (frame .Z (oneY (0 : Fin (m + 2))) .Z).combine (bondWord 0) =
          Fin.cons .I (frame .X (fun _ : Fin (m + 1) => .X) .Z) := by
        have hvs : frame .Z (oneY (0 : Fin (m + 2))) .Z =
            Fin.cons .Z (Fin.cons .Y (Fin.snoc (fun _ : Fin (m + 1) => .X) .Z)) := by
          rw [frame_eq_cons_cons, oneY_self, oneY_tail_zero]
        rw [hvs, combine_bond_head]; rfl
      rw [termResponse, hbp.1, hbp.2, hv0, hv1, hcomb, placed_cons_I r _ (by omega) (by omega)]
      simp only [Pauli.phase]; ring
    have hZbondL_succ (r : Fin N) (k : Fin (m + 1)) :
        termResponse (fun u => (placed r u).coeff Q) (frame .Z (oneY k.succ) .Z) (bondWord 0) =
          -(2 * Complex.I) * bVal k (offset r 1) := by
      have hoff : offset (0 : Fin (m + 4)) 1 = (0 : Fin (m + 3)).succ := Fin.ext (Nat.mod_eq_of_lt (by change 0 + 1 < m + 4; omega))
      have hne : (0 : Fin (m + 4)) ≠ offset 0 1 := by rw [hoff]; exact Ne.symm (Fin.succ_ne_zero _)
      have hbp := bond_phase (frame .Z (oneY k.succ) .Z) 0 hne
      have hv0 : frame .Z (oneY k.succ) .Z 0 = .Z := frame_first ..
      have hv1 : frame .Z (oneY k.succ) .Z (offset 0 1) = .X := by
        rw [hoff, show (0 : Fin (m + 3)).succ = (0 : Fin (m + 2)).castSucc.succ by rfl]
        simp only [frame, Fin.cons_succ, Fin.snoc_castSucc, oneY_ne (Fin.succ_ne_zero k).symm]
      have hcomb : (frame .Z (oneY k.succ) .Z).combine (bondWord 0) =
          Fin.cons .I (frame .Y (oneY k) .Z) := by
        have hvs : frame .Z (oneY k.succ) .Z =
            Fin.cons .Z (Fin.cons .X (Fin.snoc (oneY k) .Z)) := by
          rw [frame_eq_cons_cons, oneY_ne (Fin.succ_ne_zero k).symm, oneY_tail_succ]
        rw [hvs, combine_bond_head]; rfl
      rw [termResponse, hbp.1, hbp.2, hv0, hv1, hcomb, placed_cons_I r _ (by omega) (by omega)]
      simp only [bVal, Pauli.phase]; ring
    have hZbondR_castSucc (r : Fin N) (k : Fin (m + 1)) :
        termResponse (fun u => (placed r u).coeff Q) (frame .Z (oneY k.castSucc) .Z)
            (bondWord (Fin.last (m + 2)).castSucc) =
          -(2 * Complex.I) * aVal k r := by
      let d := Fin.last (m + 2)
      have hoff : offset d.castSucc 1 = Fin.last (m + 3) := Fin.ext (Nat.mod_eq_of_lt (by change (m + 2) + 1 < m + 4; omega))
      have hne : d.castSucc ≠ offset d.castSucc 1 := by rw [hoff]; exact Fin.castSucc_ne_last _
      have hbp := bond_phase (frame .Z (oneY k.castSucc) .Z) d.castSucc hne
      have hvl : frame .Z (oneY k.castSucc) .Z (Fin.last (m + 3)) = .Z := frame_last ..
      have hvd : frame .Z (oneY k.castSucc) .Z d.castSucc = .X := by
        have : d.castSucc = (Fin.last (m + 1)).castSucc.succ := by ext; rfl
        rw [this]; simp only [frame, Fin.cons_succ, Fin.snoc_castSucc, oneY_ne (Fin.castSucc_ne_last k).symm]
      have hcomb : (frame .Z (oneY k.castSucc) .Z).combine (bondWord d.castSucc) =
          Fin.snoc (frame .Z (oneY k) .Y) .I := by
        have hvs : frame .Z (oneY k.castSucc) .Z =
            Fin.snoc (Fin.snoc (Fin.cons .Z (oneY k)) .X) .Z := by
          rw [frame_eq_snoc_snoc, oneY_ne (Fin.castSucc_ne_last k).symm, oneY_init_castSucc]
        rw [hvs, combine_bond_last, frame_as_snoc]; rfl
      rw [termResponse, hbp.1, hbp.2, hoff, hvd, hvl, hcomb, placed_snoc_I r _ (by omega)]
      simp only [aVal, Pauli.phase]; ring
    have hZbondR_last (r : Fin N) :
        termResponse (fun u => (placed r u).coeff Q) (frame .Z (oneY (Fin.last (m + 1))) .Z)
            (bondWord (Fin.last (m + 2)).castSucc) =
          (2 * Complex.I) * (placed r (frame .Z (fun _ : Fin (m + 1) => .X) .X)).coeff Q := by
      let d := Fin.last (m + 2)
      have hoff : offset d.castSucc 1 = Fin.last (m + 3) := Fin.ext (Nat.mod_eq_of_lt (by change (m + 2) + 1 < m + 4; omega))
      have hne : d.castSucc ≠ offset d.castSucc 1 := by rw [hoff]; exact Fin.castSucc_ne_last _
      have hbp := bond_phase (frame .Z (oneY (Fin.last (m + 1))) .Z) d.castSucc hne
      have hvl : frame .Z (oneY (Fin.last (m + 1))) .Z (Fin.last (m + 3)) = .Z := frame_last ..
      have hvd : frame .Z (oneY (Fin.last (m + 1))) .Z d.castSucc = .Y := by
        have : d.castSucc = (Fin.last (m + 1)).castSucc.succ := by ext; rfl
        rw [this]; simp [frame, oneY]
      have hcomb : (frame .Z (oneY (Fin.last (m + 1))) .Z).combine (bondWord d.castSucc) =
          Fin.snoc (frame .Z (fun _ : Fin (m + 1) => .X) .X) .I := by
        have hvs : frame .Z (oneY (Fin.last (m + 1))) .Z =
            Fin.snoc (Fin.snoc (Fin.cons .Z (fun _ : Fin (m + 1) => .X)) .Y) .Z := by
          rw [frame_eq_snoc_snoc, oneY_self, oneY_init_last]
        rw [hvs, combine_bond_last, frame_as_snoc]; rfl
      rw [termResponse, hbp.1, hbp.2, hoff, hvd, hvl, hcomb, placed_snoc_I r _ (by omega)]
      simp only [Pauli.phase]; ring
    -- Induction on `k < m + 1`: `J * aVal k r = (2k + 2) h D` and `J * bVal k r = -(2k + 3) h D`!
    have hind : ∀ k (hk : k < m + 1) (r : Fin N), 1 ≤ r.val → r.val + k + (m + 5) ≤ N →
        (p.J : ℂ) * aVal ⟨k, hk⟩ r = (2 * (k : ℂ) + 2) * (p.h : ℂ) * D ∧
        (p.J : ℂ) * bVal ⟨k, hk⟩ r = -((2 * (k : ℂ) + 3) * (p.h : ℂ) * D) := by
      intro k
      induction k with
      | zero =>
        intro hk r hr1 hr2
        have hz := hZYZ r (by omega) 0
        rw [hZbondL_zero, show (0 : Fin (m + 2)) = (⟨0, hk⟩ : Fin (m + 1)).castSucc from rfl,
          hZbondR_castSucc] at hz
        have hxz := hXZ (offset r 1)
          (by simp [Chain.offset, Nat.mod_eq_of_lt (by omega : r.val + 1 < N)])
          (by simp [Chain.offset, Nat.mod_eq_of_lt (by omega : r.val + 1 < N)]; omega)
        have hlin : (2 * Complex.I) * (-(p.J : ℂ) * aVal ⟨0, hk⟩ r + 2 * (p.h : ℂ) * D) = 0 := by
          linear_combination hz - (2 * Complex.I) * hxz
        have ha0 : (p.J : ℂ) * aVal ⟨0, hk⟩ r = 2 * (p.h : ℂ) * D := by
          have h0 := (mul_eq_zero.mp hlin).resolve_left h2i
          linear_combination -h0
        have hs0 := hsum_ab ⟨0, hk⟩ r hr1 (by omega)
        simp only [Nat.cast_zero, mul_zero, zero_add]
        refine ⟨ha0, ?_⟩
        linear_combination hs0 - ha0
      | succ k ih =>
        intro hk r hr1 hr2
        have hz := hZYZ r (by omega) (⟨k + 1, by omega⟩ : Fin (m + 2))
        have hsuc : (⟨k + 1, by omega⟩ : Fin (m + 2)) = (⟨k, by omega⟩ : Fin (m + 1)).succ := rfl
        have hcs : (⟨k + 1, by omega⟩ : Fin (m + 2)) = (⟨k + 1, hk⟩ : Fin (m + 1)).castSucc := rfl
        rw [hsuc, hZbondL_succ, ← hsuc, hcs, hZbondR_castSucc] at hz
        have hprev := (ih (by omega) (offset r 1)
          (by simp [Chain.offset, Nat.mod_eq_of_lt (by omega : r.val + 1 < N)])
          (by simp [Chain.offset, Nat.mod_eq_of_lt (by omega : r.val + 1 < N)]; omega)).2
        have hlin : (2 * Complex.I) * (-(p.J : ℂ) * bVal ⟨k, by omega⟩ (offset r 1) -
            (p.J : ℂ) * aVal ⟨k + 1, hk⟩ r + (p.h : ℂ) * D) = 0 := by linear_combination hz
        have ha1 : (p.J : ℂ) * aVal ⟨k + 1, hk⟩ r = (2 * ((k + 1 : ℕ) : ℂ) + 2) * (p.h : ℂ) * D := by
          have h0 := (mul_eq_zero.mp hlin).resolve_left h2i
          push_cast
          linear_combination -h0 - hprev
        have hs1 := hsum_ab ⟨k + 1, hk⟩ r hr1 (by omega)
        refine ⟨ha1, ?_⟩
        push_cast at ha1 ⊢
        linear_combination hs1 - ha1
    -- Final step `j = Fin.last (m + 1)` at `r = 1`!
    let r1 : Fin N := ⟨1, by omega⟩
    have hz := hZYZ r1 (by dsimp [r1]; omega) (Fin.last (m + 1))
    have hfl : Fin.last (m + 1) = (Fin.last m).succ := rfl
    rw [hfl, hZbondL_succ, ← hfl, hZbondR_last] at hz
    have hprev := (hind m (by omega) (offset r1 1)
      (by simp [r1, Chain.offset, Nat.mod_eq_of_lt (by omega : 2 < N)])
      (by simp [r1, Chain.offset, Nat.mod_eq_of_lt (by omega : 2 < N)]; omega)).2
    change (p.J : ℂ) * bVal (Fin.last m) (offset r1 1) = _ at hprev
    have hzx := hZX r1 (by dsimp [r1]; omega) (by dsimp [r1]; omega)
    have hlin : (2 * Complex.I) * ((2 * (m : ℂ) + 5) * (p.h : ℂ) * D) = 0 := by
      linear_combination hz + (2 * Complex.I) * hprev - (2 * Complex.I) * hzx
    have h0 := (mul_eq_zero.mp hlin).resolve_left h2i
    have hcnt : (2 * (m : ℂ) + 5) ≠ 0 := by exact_mod_cast (show 2 * m + 5 ≠ 0 by omega)
    have hh : (p.h : ℂ) ≠ 0 := by exact_mod_cast hp.2.2
    rw [mul_assoc] at h0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hcnt)).resolve_left hh

/-! ### Open-chain drop, frame reduction, interaction range, and main theorem -/

private lemma open_dropAt {p : AxisParameters} (hp : nonzeroCouplings p) {N k : ℕ}
    (hk : 2 ≤ k) (hN : 3 * (k + 1) + 4 ≤ N) (Q : Op (Fin 2) (Fin N))
    (hQ : Chain.IsLocalCharge .openFree (k + 1) (axisHamiltonian .openFree p N) Q) :
    Q ∈ Chain.rangeLE (Fin 2) .openFree N k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  apply open_reduce_of_top_zero (by omega) (by omega) hQ.1
  intro s hs v l r
  by_cases eq : v = pureWord n .Z .Z
  · rw [eq]; exact open_D_zero (by omega) p hp hQ s hs
  · exact open_top_other_zero (by omega) p hp hQ s hs v l r eq

private lemma open_axis_range_two {q : AxisParameters} (hq : nonzeroCouplings q) (k : ℕ)
    (hk : 2 ≤ k) : ∀ N, 3 * k + 4 ≤ N → ∀ Q,
      Chain.IsLocalCharge .openFree k (axisHamiltonian .openFree q N) Q →
        Q ∈ Chain.rangeLE (Fin 2) .openFree N 2 := by
  induction k, hk using Nat.le_induction with
  | base => exact fun N _ Q hQ => hQ.1
  | succ k hk ih =>
    intro N hN Q hQ
    exact ih N (by omega) Q ⟨open_dropAt hq hk (by omega) Q hQ, hQ.2⟩

private lemma open_exists_axis_form {p : Parameters} (hp : isingMixed p) :
    ∃ (S S' : Matrix (Fin 2) (Fin 2) ℂ) (q : AxisParameters), S * S' = 1 ∧
      nonzeroCouplings q ∧ ∀ N, 2 ≤ N →
        conj S S' (hamiltonian .openFree p N) = axisHamiltonian .openFree q N := by
  obtain ⟨d, β, v, w, hd, hβ, vv, ww, orth, hJ, hb⟩ := isingMixed_decompose hp
  let a := Real.sqrt (v ⬝ᵥ v)
  let c := Real.sqrt (w ⬝ᵥ w)
  have ha : 0 < a := Real.sqrt_pos.mpr vv
  have hc : 0 < c := Real.sqrt_pos.mpr ww
  have aa : (a : ℂ) * a = ((v ⬝ᵥ v : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt vv.le
  have cc : (c : ℂ) * c = ((w ⬝ᵥ w : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt ww.le
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have unitP : ((a : ℂ)⁻¹ • spin v) * ((a : ℂ)⁻¹ • spin v) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, spin_mul_self, smul_smul, smul_smul, ← aa]
    field_simp; exact one_smul _ _
  have unitQ : ((c : ℂ)⁻¹ • spin w) * ((c : ℂ)⁻¹ • spin w) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, spin_mul_self, smul_smul, smul_smul, ← cc]
    field_simp; exact one_smul _ _
  have anti : ((a : ℂ)⁻¹ • spin v) * ((c : ℂ)⁻¹ • spin w) =
      -(((c : ℂ)⁻¹ • spin w) * ((a : ℂ)⁻¹ • spin v)) := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, spin_anticomm orth,
      smul_neg, smul_neg, smul_comm]
  obtain ⟨S, S', inv, toZ, toX⟩ := exists_frame unitP unitQ anti
  have conjV : S * spin v * S' = (a : ℂ) • Pauli.Z.matrix := by
    rw [← toZ, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ ha', one_smul]
  have conjW : S * spin w * S' = (c : ℂ) • Pauli.X.matrix := by
    rw [← toX, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc', one_smul]
  have conjB : S * spin p.b * S' =
      ((β * a : ℝ) : ℂ) • Pauli.Z.matrix + (c : ℂ) • Pauli.X.matrix := by
    rw [hb, spin_decompose, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, conjV, conjW,
      smul_smul, Complex.ofReal_mul]
  have conjBond : conj S S' (bondDensity p) =
      ((a * a / d : ℝ) : ℂ) • Op.tensor ![Pauli.Z.matrix, Pauli.Z.matrix] := by
    have pair : (fun i => S * ![spin v, spin v] i * S') =
        ![(a : ℂ) • Pauli.Z.matrix, (a : ℂ) • Pauli.Z.matrix] := by
      funext i; fin_cases i <;> simp [conjV]
    rw [bondDensity_eq hJ, conj_smul, conj_tensor, pair, tensor_pair_smul, smul_smul]
    congr 1; push_cast; ring
  refine ⟨S, S', ⟨-(a * a / d), -c, -(β * a)⟩, inv, ⟨?_, ?_, ?_⟩, fun N hN => ?_⟩
  · exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero ha.ne' ha.ne') hd)
  · exact neg_ne_zero.mpr hc.ne'
  · exact neg_ne_zero.mpr (mul_ne_zero hβ ha.ne')
  · have hstarts1 : Boundary.openFree.starts N 1 = Finset.univ := by ext j; simp [Boundary.starts]
    have expand : hamiltonian .openFree p N =
        ∑ j ∈ Boundary.openFree.starts N 2, Op.embed (Chain.shift j hN) (bondDensity p) +
          ∑ j : Fin N, Op.site (spin p.b) j := by
      simp only [hamiltonian, hN, ↓reduceDIte, Chain.translationSum, field_eq]
    rw [expand]
    simp only [conj_add, conj_sum, conj_embed inv, conj_site inv, conjBond, conjB,
      Op.embed_smul, embed_pair hN, site_add, site_smul, axisHamiltonian, Chain.productSum,
      hstarts1, productAt_one, Finset.sum_add_distrib, Finset.smul_sum,
      Complex.ofReal_neg, neg_neg]
    abel

private lemma open_axisHamiltonian_not_range_one {N : ℕ} (hN : 3 ≤ N) {q : AxisParameters}
    (hJ : q.J ≠ 0) :
    axisHamiltonian .openFree q N ∉ Chain.rangeLE (Fin 2) .openFree N 1 := by
  intro h
  let j0 : Fin N := ⟨0, by omega⟩
  have zero := PauliWord.coeff_eq_zero_of_not_within (rangeOpen_le_periodic h) (bondWord j0)
    (bondWord_not_within_one (by omega) j0)
  have hsub := axisHamiltonian_periodic_sub_open q (by omega : 2 ≤ N)
  have hopen_eq : axisHamiltonian .openFree q N = axisHamiltonian .periodic q N -
      (-(q.J : ℂ)) • (bondWord ⟨N - 1, by omega⟩).matrix :=
    eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hsub).symm
  have hne : bondWord j0 ≠ bondWord ⟨N - 1, by omega⟩ := fun heq => by
    have h1 := bondWord_injective hN heq
    have := congrArg Fin.val h1; dsimp [j0] at this; omega
  rw [hopen_eq, PauliWord.coeff_sub, PauliWord.coeff_smul, PauliWord.coeff_matrix,
    ite_eq_right hne, mul_zero, sub_zero, coeff_bond_axisHamiltonian hN, neg_eq_zero] at zero
  exact hJ (Complex.ofReal_eq_zero.mp zero)

private lemma open_interactionRange_isingMixed {p : Parameters} (hp : isingMixed p) :
    Lean4QIntegrability.NoHigherLocalCharges.IsInteractionRange
      (SpinHalfNearestNeighbor.openFree.family p) 2 := by
  obtain ⟨S, S', q, inv, hq, form⟩ := open_exists_axis_form hp
  refine ⟨⟨0, fun N _ _ => hamiltonian_mem_rangeLE .openFree p N⟩, ?_⟩
  rintro t ⟨M, eventually⟩
  by_contra small
  have size : 2 ≤ max M 3 := by omega
  have hN : max M 3 ∈ (SpinHalfNearestNeighbor.openFree.family p).sizes := by
    change 1 ≤ max M 3; omega
  have mem : hamiltonian .openFree p (max M 3) ∈ Chain.rangeLE (Fin 2) .openFree (max M 3) t :=
    eventually (max M 3) hN (le_max_left M 3)
  have moved := conj_mem_rangeLE inv (Chain.rangeLE_mono (by omega : t ≤ 1) mem)
  rw [form _ size] at moved
  exact open_axisHamiltonian_not_range_one (le_max_right M 3) hq.1 moved

/-- Open-chain `NoHigherLocalCharges` on `isingMixed`. -/
public theorem openIsingMixed :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.openFree.isingMixed where
  nonempty := by
    let p : Parameters := ⟨Matrix.vecMulVec ![0, 0, 1] ![0, 0, 1], ![1, 0, 1]⟩
    have le : p.J.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
    have pivot : p.J 2 2 ≠ 0 := by simp [p]
    refine ⟨p, ?_, le_antisymm le (rank_pos_iff_entry.mpr ⟨2, 2, pivot⟩), ?_, ?_⟩
    · change p.J.IsSymm
      rw [symmetric_iff_entries]
      intro i j; fin_cases i <;> fin_cases j <;> simp [p]
    · rw [fieldInImage_iff_pivot p pivot fun k l => rank_le_one_iff_minors.mp le 2 k 2 l]
      rintro ⟨t, ht⟩; have e := ht 0; simp [p] at e
    · rw [fieldPerpImage_iff_columns]
      intro h; have e := h 2; simp [p] at e
  applicable p _ :=
    ⟨le_rfl, fun M => ⟨max 2 M, by change 1 ≤ max 2 M; omega, le_max_right 2 M⟩,
      fun N _ => hamiltonian_isHermitian .openFree p N,
      2, 0, fun N _ _ => hamiltonian_mem_rangeLE .openFree p N⟩
  satisfies p hp := by
    obtain ⟨S, S', q, inv, hq, form⟩ := open_exists_axis_form hp
    refine ⟨2, open_interactionRange_isingMixed hp, fun k hk => ⟨3 * k + 4, fun N _ large Q hQ => ?_⟩⟩
    have size : 2 ≤ N := by omega
    have charge : Chain.IsLocalCharge .openFree k (hamiltonian .openFree p N) Q := hQ
    have moved := isLocalCharge_conj inv charge
    rw [form N size] at moved
    have low := open_axis_range_two hq k hk.le N large _ moved
    have back := conj_mem_rangeLE (mul_eq_one_comm.mp inv) low
    have undo : conj S' S (conj S S' Q) = Q := conj_conj inv (Q : Op (Fin 2) (Fin N))
    rw [undo] at back
    exact back

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
