module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity
import Lean4QIntegrability.Knowledge.Pauli.Locality
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingLongitudinal
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Frame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.HokkyoDensity
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Translation
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily.Common
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Exact-range-three Hermitian conserved quantities on the periodic `isingLongitudinal` and
`isingTransverse` subdomains of `SpinHalfNearestNeighbor`. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.HokkyoNonintegrability (translationInvariant_sum)
open NoHigherLocalCharges.RankTwoDifferentKernels
  (hokkyoDensity hokkyoDensity_isBondDensity hokkyoDensity_isStrictPart)
open NoHigherLocalCharges.IsingMixed (commute_conj conj_mem_rangeLE conj_conj)
open LocalConservedQuantityHierarchy.IsingTransverse
  (exists_transverse_frame frameCharge frameDensity_isHermitian conj_frameCharge
    axisCharge_commute_hamiltonian axisCharge_not_mem)
open ReshetikhinFamily (axisMatrix rankOne_factor bondDensity_eq_rankOne trace_axis_mul)

private theorem axisMatrix_isHermitian (u : Fin 3 → ℝ) : (axisMatrix u).IsHermitian := by
  rw [Matrix.IsHermitian, axisMatrix, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (Pauli.matrix_isHermitian (axis α)).eq]

private theorem rankOne_applicable_threeLocal {p : Parameters}
    (hsymm : symmetricExchange p) (hrank : p.J.rank = 1) :
    Lean4QIntegrability.ThreeLocalConservedQuantity.Applicable (periodic.family p) := by
  obtain ⟨c, u, α, hc, hα, hJ⟩ := rankOne_factor hsymm hrank
  have hne : bondDensity p ≠ 0 := by
    rw [bondDensity_eq_rankOne hJ]
    intro hzero
    have htr := congrArg (fun M : Op (Fin 2) (Fin 2) =>
      (Op.tensor ![(axis α).matrix, (axis α).matrix] * M).trace) hzero
    simp only [mul_zero, Matrix.trace_zero, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Op.tensor_mul] at htr
    have ht : (Op.tensor fun i : Fin 2 => ![(axis α).matrix, (axis α).matrix] i *
        ![axisMatrix u, axisMatrix u] i).trace =
        ((axis α).matrix * axisMatrix u).trace * ((axis α).matrix * axisMatrix u).trace := by
      let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
        { toFun := fun s => (s 0, s 1)
          invFun := fun p => ![p.1, p.2]
          left_inv := fun s => by funext i; match i with | 0 => rfl | 1 => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      let Q : Matrix (Fin 2) (Fin 2) ℂ := (axis α).matrix * axisMatrix u
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [Fintype.sum_equiv e _ (fun p => Q p.1 p.1 * Q p.2 p.2) (fun s => by
            simp [e, Q, Op.tensor_apply, Fin.prod_univ_two]),
        Fintype.sum_prod_type]
      simp only [Q, Fin.sum_univ_two]
      ring
    rw [ht, trace_axis_mul] at htr
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc)
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hα))
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hα))) htr
  refine ⟨le_rfl, fun M => ⟨max 2 M, le_max_left 2 M, le_max_right 2 M⟩, fun N hN => ?_,
    hokkyoDensity p, bondDensity p, hokkyoDensity_isBondDensity p,
    hokkyoDensity_isStrictPart p, hne⟩
  refine ⟨hamiltonian_isHermitian .periodic p N, ?_⟩
  rw [← (hokkyoDensity_isBondDensity p).2 N hN (show 2 ≤ N from hN)]
  exact translationInvariant_sum (show 2 ≤ N from hN) (hokkyoDensity p)

private noncomputable def threeString (u : Fin 3 → ℝ) (N : ℕ) : Op (Fin 2) (Fin N) :=
  Op.tensor fun i : Fin N => if i.val < 3 then axisMatrix u else 1

private theorem threeString_isHermitian (u : Fin 3 → ℝ) (N : ℕ) :
    (threeString u N).IsHermitian := by
  ext s t
  simp only [Matrix.conjTranspose_apply, threeString, Op.tensor_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with hi
  · exact congrFun (congrFun (axisMatrix_isHermitian u).eq (s i)) (t i)
  · simp only [Matrix.one_apply]
    by_cases h1 : t i = s i
    · rw [h1]; simp
    · have h2 : s i ≠ t i := fun h => h1 h.symm
      simp [h1, h2]

private theorem threeString_eq_embed (u : Fin 3 → ℝ) {N : ℕ} (h₃ : 3 ≤ N) :
    threeString u N =
      Op.embed (Chain.shift ⟨0, by omega⟩ h₃) (Op.tensor fun _ : Fin 3 => axisMatrix u) := by
  ext s t
  simp only [threeString, Op.embed_apply, Op.tensor_apply, Function.comp_apply]
  have hshift (a : Fin 3) : (Chain.shift ⟨0, by omega⟩ h₃ a).val = a.val := by
    change (0 + a.val) % N = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt h₃)]
  have hrange (i : Fin N) : (∃ a : Fin 3, Chain.shift ⟨0, by omega⟩ h₃ a = i) ↔ i.val < 3 := by
    constructor
    · rintro ⟨a, rfl⟩; rw [hshift a]; exact a.isLt
    · intro hi; refine ⟨⟨i.val, hi⟩, Fin.ext (hshift ⟨i.val, hi⟩)⟩
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.val < 3)
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => i.val < 3)]
  have hS : ∏ i ∈ S, (if i.val < 3 then axisMatrix u else 1) (s i) (t i) =
      ∏ a : Fin 3, axisMatrix u (s (Chain.shift ⟨0, by omega⟩ h₃ a))
        (t (Chain.shift ⟨0, by omega⟩ h₃ a)) := by
    let e : Fin 3 ≃ {i : Fin N // i ∈ S} :=
      { toFun := fun a => ⟨Chain.shift ⟨0, by omega⟩ h₃ a,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hshift a]; exact a.isLt⟩⟩
        invFun := fun i => ⟨i.val.val, (Finset.mem_filter.mp i.2).2⟩
        left_inv := fun a => Fin.ext (hshift a)
        right_inv := fun i => Subtype.ext (Fin.ext (hshift ⟨i.val.val, (Finset.mem_filter.mp i.2).2⟩)) }
    rw [← Finset.prod_coe_sort S]
    symm
    refine Fintype.prod_equiv e _ _ fun a => ?_
    have ha' : a.val % N < 3 := by rw [Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt h₃)]; exact a.isLt
    simp [e, ha']
  have hSc : ∀ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < 3),
      (if i.val < 3 then axisMatrix u else 1) (s i) (t i) = if s i = t i then 1 else 0 := by
    intro i hi
    have hni : ¬ i.val < 3 := (Finset.mem_filter.mp hi).2
    simp [hni, Matrix.one_apply]
  change (∏ i ∈ S, _) * (∏ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < 3), _) = _
  rw [hS, Finset.prod_congr rfl hSc, Finset.prod_ite, Finset.prod_const_one, one_mul,
    Finset.prod_const]
  split_ifs with hcond
  · have hfilt : (Finset.univ.filter (fun i : Fin N => ¬ i.val < 3)).filter (fun i => ¬ s i = t i) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro hni
      exact not_not.mpr (hcond i fun a ha => hni ((hrange i).mp ⟨a, ha⟩))
    rw [hfilt, Finset.card_empty, pow_zero, mul_one]
  · have hne : ((Finset.univ.filter (fun i : Fin N => ¬ i.val < 3)).filter (fun i => ¬ s i = t i)).Nonempty := by
      push Not at hcond
      obtain ⟨i, hi, hst⟩ := hcond
      have hni : ¬ i.val < 3 := fun h => by
        obtain ⟨a, ha⟩ := (hrange i).mpr h
        exact hi a ha
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩, hst⟩⟩
    rw [zero_pow (Finset.card_ne_zero.mpr hne), mul_zero]

private theorem threeString_mem_rangeLE (u : Fin 3 → ℝ) {N : ℕ} (h₃ : 3 ≤ N) :
    threeString u N ∈ Chain.rangeLE (Fin 2) .periodic N 3 := by
  rw [threeString_eq_embed u h₃]
  exact Submodule.subset_span (Or.inr ⟨3, h₃, le_rfl, ⟨0, by omega⟩, Finset.mem_univ _, _, rfl⟩)

private theorem threeString_notMem_rangeLE_two {u : Fin 3 → ℝ} {α : Fin 3} (hα : u α ≠ 0)
    {N : ℕ} (h₆ : 6 ≤ N) :
    threeString u N ∉ Chain.rangeLE (Fin 2) .periodic N 2 := by
  intro mem
  let w : PauliWord N := fun i => if i.val < 3 then axis α else .I
  have hzero : PauliWord.coeff w (threeString u N) = 0 :=
    PauliWord.coeff_eq_zero_of_not_within mem w fun h => by
      rcases h with hI | ⟨j, hcov⟩
      · have h0 := hI ⟨0, by omega⟩
        simp only [w, Nat.zero_lt_succ, ↓reduceIte] at h0
        fin_cases α <;> cases h0
      · obtain ⟨d0, hd0, e0⟩ := hcov ⟨0, by omega⟩ (by fin_cases α <;> simp [w, axis])
        obtain ⟨d1, hd1, e1⟩ := hcov ⟨1, by omega⟩ (by fin_cases α <;> simp [w, axis])
        obtain ⟨d2, hd2, e2⟩ := hcov ⟨2, by omega⟩ (by fin_cases α <;> simp [w, axis])
        have hne01 : d0 ≠ d1 := fun heq => by
          subst heq; have h : (0 : ℕ) = 1 := congrArg Fin.val (e0.trans e1.symm); omega
        have hne02 : d0 ≠ d2 := fun heq => by
          subst heq; have h : (0 : ℕ) = 2 := congrArg Fin.val (e0.trans e2.symm); omega
        have hne12 : d1 ≠ d2 := fun heq => by
          subst heq; have h : (1 : ℕ) = 2 := congrArg Fin.val (e1.trans e2.symm); omega
        omega
  have hcoeff : PauliWord.coeff w (threeString u N) = (u α : ℂ) ^ 3 := by
    rw [PauliWord.coeff, PauliWord.matrix, PauliString.toOp, threeString, Op.tensor_mul]
    have htr : (Op.tensor fun i : Fin N => (w i).matrix *
        (if i.val < 3 then axisMatrix u else 1)).trace =
        ∏ i : Fin N, ((w i).matrix * (if i.val < 3 then axisMatrix u else 1)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Op.tensor_apply]
      exact (Fintype.prod_sum fun i (a : Fin 2) => ((w i).matrix * if i.val < 3 then axisMatrix u else 1) a a).symm
    rw [htr]
    have hfac : ∀ i : Fin N, ((w i).matrix * (if i.val < 3 then axisMatrix u else 1)).trace =
        if i.val < 3 then (2 : ℂ) * (u α : ℂ) else (2 : ℂ) := by
      intro i
      by_cases hi : i.val < 3
      · simp only [w, hi, ↓reduceIte, trace_axis_mul]
      · simp [w, hi, Pauli.matrix, Matrix.trace, Matrix.diag_apply]
    rw [Finset.prod_congr rfl fun i _ => hfac i]
    have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => i.val < 3)
      (fun i : Fin N => if i.val < 3 then (2 : ℂ) * (u α : ℂ) else (2 : ℂ))
    rw [← hsplit]
    have hcard : (Finset.univ.filter (fun i : Fin N => i.val < 3)).card = 3 := by
      have heq : (Finset.univ.filter (fun i : Fin N => i.val < 3)) =
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [heq]
      have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have h02 : (⟨0, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      have h12 : (⟨1, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    have hcard2 : (Finset.univ.filter (fun i : Fin N => ¬ i.val < 3)).card = N - 3 := by
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin N => i.val < 3)
          (Finset.univ.filter fun i : Fin N => ¬ i.val < 3) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : (Finset.univ.filter fun i : Fin N => i.val < 3) ∪
          (Finset.univ.filter fun i : Fin N => ¬ i.val < 3) = Finset.univ := by
        ext i; simp; omega
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion] at htot
      simp only [Finset.card_univ, Fintype.card_fin, hcard] at htot
      omega
    have hp1 : ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.val < 3),
        (if i.val < 3 then (2 : ℂ) * (u α : ℂ) else 2) = ((2 : ℂ) * (u α : ℂ)) ^ 3 := by
      rw [Finset.prod_congr rfl (g := fun _ => (2 : ℂ) * (u α : ℂ))
        (fun i hi => by simp [(Finset.mem_filter.mp hi).2]), Finset.prod_const, hcard]
    have hp2 : ∏ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < 3),
        (if i.val < 3 then (2 : ℂ) * (u α : ℂ) else 2) = (2 : ℂ) ^ (N - 3) := by
      rw [Finset.prod_congr rfl (g := fun _ => (2 : ℂ))
        (fun i hi => by simp [(Finset.mem_filter.mp hi).2]), Finset.prod_const, hcard2]
    have h2pow : (2 : ℂ) ^ N = (2 : ℂ) ^ 3 * (2 : ℂ) ^ (N - 3) := by
      rw [← pow_add, show 3 + (N - 3) = N by omega]
    have h2N : ((2 : ℂ) ^ N) ≠ 0 := pow_ne_zero N two_ne_zero
    rw [hp1, hp2, mul_pow]
    field_simp [h2N]
    rw [h2pow]
    ring
  rw [hcoeff] at hzero
  exact pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hα) hzero

private theorem commute_embed_axis {N : ℕ} (h₂ : 2 ≤ N) (j : Fin N) (u : Fin 3 → ℝ) :
    Commute (Op.embed (Chain.shift j h₂) (Op.tensor ![axisMatrix u, axisMatrix u]))
      (threeString u N) := by
  have hemb : Op.embed (Chain.shift j h₂) (Op.tensor ![axisMatrix u, axisMatrix u]) =
      Op.tensor fun i : Fin N =>
        if i = j ∨ i = Chain.offset j 1 then axisMatrix u else 1 := by
    have hs0 : Chain.shift j h₂ 0 = j := by
      ext; change (j.val + 0) % N = j.val; rw [Nat.add_zero, Nat.mod_eq_of_lt j.isLt]
    have hs1 : Chain.shift j h₂ 1 = Chain.offset j 1 := rfl
    have hne : j ≠ Chain.offset j 1 := by
      simpa only [hs0, hs1] using (Chain.shift j h₂).injective.ne (by decide : (0 : Fin 2) ≠ 1)
    ext s t
    simp only [Op.embed_apply, Op.tensor_apply, Fin.prod_univ_two, Function.comp_apply, hs0, hs1,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    let S : Finset (Fin N) := {j, Chain.offset j 1}
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => i = j ∨ i = Chain.offset j 1)]
    have hSf : Finset.univ.filter (fun i : Fin N => i = j ∨ i = Chain.offset j 1) = S := by
      ext i; simp [S]
    rw [hSf, Finset.prod_pair hne]
    simp only [true_or, or_true, ↓reduceIte]
    have hrest : ∀ i ∈ Finset.univ.filter (fun i : Fin N => ¬ (i = j ∨ i = Chain.offset j 1)),
        (if i = j ∨ i = Chain.offset j 1 then axisMatrix u else 1) (s i) (t i) =
        if s i = t i then 1 else 0 := by
      intro i hi
      have hni := (Finset.mem_filter.mp hi).2
      simp [hni, Matrix.one_apply]
    rw [Finset.prod_congr rfl hrest, Finset.prod_ite, Finset.prod_const_one, one_mul,
      Finset.prod_const]
    split_ifs with hcond
    · have hfilt : (Finset.univ.filter (fun i : Fin N => ¬ (i = j ∨ i = Chain.offset j 1))).filter
          (fun i => ¬ s i = t i) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro hni
        refine not_not.mpr (hcond i fun a ha => ?_)
        fin_cases a
        · exact hni (Or.inl (hs0.symm.trans ha).symm)
        · exact hni (Or.inr (hs1.symm.trans ha).symm)
      rw [hfilt, Finset.card_empty, pow_zero, mul_one]
    · have hne' : ((Finset.univ.filter (fun i : Fin N => ¬ (i = j ∨ i = Chain.offset j 1))).filter
          (fun i => ¬ s i = t i)).Nonempty := by
        push Not at hcond
        obtain ⟨i, hi, hst⟩ := hcond
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hst⟩⟩
        rintro (rfl | rfl)
        · exact hi 0 hs0
        · exact hi 1 hs1
      rw [zero_pow (Finset.card_ne_zero.mpr hne'), mul_zero]
  rw [hemb, threeString, Commute, SemiconjBy, Op.tensor_mul, Op.tensor_mul]
  congr 1; funext i
  by_cases h1 : i = j ∨ i = Chain.offset j 1 <;> by_cases h2 : i.val < 3 <;>
    simp [h1, h2]

private theorem commute_site_axis {N : ℕ} (j : Fin N) (u : Fin 3 → ℝ) :
    Commute (Op.site (axisMatrix u) j) (threeString u N) := by
  rw [Op.site, threeString, Commute, SemiconjBy, Op.tensor_mul, Op.tensor_mul]
  congr 1; funext i
  by_cases h1 : i = j <;> by_cases h2 : i.val < 3 <;> simp [h1, h2]

private theorem site_axisMatrix {N : ℕ} (u : Fin 3 → ℝ) (j : Fin N) :
    Op.site (axisMatrix u) j = ∑ α, (u α : ℂ) • Op.site (axis α).matrix j := by
  ext s t
  simp only [Op.site, axisMatrix, Op.tensor_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
    Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self,
    Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
      Function.update_of_ne (Finset.ne_of_mem_erase hi)]

public theorem periodicIsingLongitudinal :
    Tasks.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity.periodic.isingLongitudinal where
  nonempty := LocalConservedQuantityHierarchy.periodicIsingLongitudinal.nonempty
  applicable _ hp := rankOne_applicable_threeLocal hp.1 hp.2.1
  satisfies (p : Parameters) hp := by
    obtain ⟨hsymm, hrank, himg⟩ := hp
    have sym : ∀ i j, p.J i j = p.J j i := symmetric_iff_entries.mp hsymm
    have minors := rank_le_one_iff_minors.mp hrank.le
    obtain ⟨i, j, entry⟩ := rank_pos_iff_entry.mp (by omega : 0 < p.J.rank)
    have hdiag : p.J i i ≠ 0 := by
      intro zero
      have e := minors i j i j
      rw [zero, zero_mul, sym j i] at e
      exact entry (mul_self_eq_zero.mp e.symm)
    have pivot (k l : Fin 3) : p.J i i * p.J k l = p.J i l * p.J k i := minors i k i l
    obtain ⟨t, hfield⟩ := (fieldInImage_iff_pivot p hdiag pivot).mp himg
    let c : ℝ := 1 / p.J i i
    let u : Fin 3 → ℝ := fun k => p.J i k
    have hJ (k l : Fin 3) : p.J k l = c * u k * u l := by
      have e := pivot k l
      rw [sym k i] at e
      dsimp [c, u]; field_simp; linear_combination e
    have hb (k : Fin 3) : p.b k = t * u k := by rw [hfield k, sym k i]
    refine ⟨6, le_rfl, fun N _ h₆ => ?_⟩
    have h₂ : 2 ≤ N := by omega
    have h₃ : 3 ≤ N := by omega
    refine ⟨threeString u N, threeString_isHermitian u N,
      ⟨threeString_mem_rangeLE u h₃, ?_⟩,
      threeString_notMem_rangeLE_two (α := i) hdiag h₆⟩
    change Commute (hamiltonian .periodic p N) (threeString u N)
    rw [hamiltonian, dite_eq_left h₂, bondDensity_eq_rankOne hJ]
    refine Commute.add_left ?_ ?_
    · rw [Chain.translationSum]
      refine Commute.sum_left _ _ _ fun k _ => ?_
      rw [Op.embed_smul]
      exact (commute_embed_axis h₂ k u).smul_left _
    · have hfld : ∑ α : Fin 3, (p.b α : ℂ) • ∑ k : Fin N, Op.site (axis α).matrix k =
          (t : ℂ) • ∑ k : Fin N, Op.site (axisMatrix u) k := by
        simp_rw [hb, Complex.ofReal_mul, mul_smul, site_axisMatrix, Finset.smul_sum]
        rw [Finset.sum_comm]
      rw [hfld]
      exact (Commute.sum_left _ _ _ fun k _ => commute_site_axis k u).smul_left _

public theorem periodicIsingTransverse :
    Tasks.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity.periodic.isingTransverse where
  nonempty := LocalConservedQuantityHierarchy.periodicIsingTransverse.nonempty
  applicable _ hp := rankOne_applicable_threeLocal hp.1 hp.2.1
  satisfies (p : Parameters) hp := by
    obtain ⟨S, S', P, R, T, q, inv, hq, hh, hP, hR, hT, toZ, toX, toY, form⟩ :=
      exists_transverse_frame hp
    have inv' : S' * S = 1 := mul_eq_one_comm.mp inv
    refine ⟨6, le_rfl, fun N hN h₆ => ?_⟩
    have two : 2 ≤ N := hN
    have : NeZero N := ⟨by omega⟩
    have fits : 2 + 1 ≤ N := by omega
    have moved := conj_frameCharge inv toZ toX toY fits
    refine ⟨frameCharge P R T N 2 fits,
      Chain.translationSum_isHermitian _ _ (frameDensity_isHermitian hP hR hT _),
      ⟨Chain.translationSum_mem_rangeLE fits le_rfl _, ?_⟩, ?_⟩
    · have comm := commute_conj inv'
        (axisCharge_commute_hamiltonian (by omega : 2 ≤ 2) (by omega) fits q hh)
      change Commute (hamiltonian .periodic p N) (frameCharge P R T N 2 fits)
      rw [← form N two, ← moved, conj_conj inv, conj_conj inv] at comm
      exact comm
    · intro mem
      have low' := conj_mem_rangeLE inv mem
      rw [moved] at low'
      exact axisCharge_not_mem (by omega) (by omega) fits low'

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity
