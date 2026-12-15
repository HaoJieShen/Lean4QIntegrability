module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.ThreeLocalConservedQuantity
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Density
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.TracelessBasis
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Translation
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact-range-three conserved quantity results for the two formalized periodic
subdomains of `SpinOneNearestNeighbor`:
- `freeSpins`: `not_applicable` because `bondDensity p = 0`, so every periodic bond
  density generating `H_N` has zero strict two-site part.
- `rankOneCommonProjector`: `holds` with `Q = P_0 P_1 P_2` for `N ≥ 6`, where `P` is
  the nontrivial orthogonal projector commuting with `axis n` and `potential p`. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.HokkyoNonintegrability (IsStrictPart Orthogonal translationInvariant_sum)
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity)
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.LocalCoordinates
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX
  (embed_site site_mem_rangeLE_one)

private abbrev Site := Matrix (Fin 3) (Fin 3) ℂ

private theorem generator_trace (a : Fin 8) : (generator a).trace = 0 := by
  fin_cases a <;>
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, generator, Spin.sx, Spin.sy, Spin.sz,
      Spin.lowering_apply, Spin.raising, Spin.Level, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.diagonal_apply] <;>
    ring

private theorem potential_hermitian (p : Parameters) : (potential p).IsHermitian := by
  rw [Matrix.IsHermitian, potential, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.conjTranspose_smul, (generator_isHermitian i).eq, Complex.star_def, Complex.conj_ofReal]

private noncomputable def canonDensity (p : Parameters) : Op (Fin 3) (Fin 2) :=
  bondDensity p + Op.site (potential p) 0

private theorem canonDensity_isBondDensity (p : Parameters) :
    IsBondDensity (periodic.family p) (canonDensity p) := by
  constructor
  · apply Matrix.IsHermitian.add (bondDensity_isHermitian p)
    change (Op.site (potential p) (0 : Fin 2)).IsHermitian
    rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
    congr 1
    funext i
    by_cases h : i = 0 <;> simp [Function.update, h, (potential_hermitian p).eq]
  · intro N _ hN
    change Chain.translationSum .periodic hN (bondDensity p + Op.site (potential p) 0) =
      hamiltonian .periodic p N
    simp only [Chain.translationSum, Boundary.starts, Op.embed_add, Finset.sum_add_distrib,
      hamiltonian, hN, ↓reduceDIte]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [embed_site, Chain.shift_apply, Fin.val_zero, Chain.offset_zero]

private theorem not_within_one_of_ne {α : Type*} {unit : α} {w : Fin 2 → α}
    (h0 : w 0 ≠ unit) (h1 : w 1 ≠ unit) : ¬ Within unit w 1 := by
  rintro (all | ⟨j, fit⟩)
  · exact h0 (all 0)
  · obtain ⟨a0, ha0, hj0⟩ := fit 0 h0
    obtain ⟨a1, ha1, hj1⟩ := fit 1 h1
    have eq0 : a0 = 0 := by omega
    have eq1 : a1 = 0 := by omega
    subst eq0; subst eq1
    rw [Chain.offset_zero] at hj0 hj1
    exact absurd (hj0.trans hj1.symm) (by decide)

private theorem coeff_bondDensity_unit (p : Parameters) (w : Fin 2 → Letter 3)
    (h : w 0 = .inl () ∨ w 1 = .inl ()) :
    coeff (siteBasis (by decide : 0 < 3)) w (bondDensity p) = 0 := by
  simp only [bondDensity, map_sum, map_smul, coeff_tensor, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  rcases h with h0 | h1
  · simp [h0, scalarPart, generator_trace a]
  · simp [h1, scalarPart, generator_trace b]

private theorem eq_bondDensity_of_isStrictPart (p : Parameters) {h u : Op (Fin 3) (Fin 2)}
    (hdens : IsBondDensity (periodic.family p) h) (hu : IsStrictPart h u) :
    u = bondDensity p := by
  let b := siteBasis (by decide : 0 < 3)
  rw [← reconstruct b u, ← reconstruct b (bondDensity p)]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  by_cases h0 : w 0 = .inl ()
  · rw [strict_coeff_unit (by decide : 0 < 3) hu w 0 h0, coeff_bondDensity_unit p w (Or.inl h0)]
  · by_cases h1 : w 1 = .inl ()
    · rw [strict_coeff_unit (by decide : 0 < 3) hu w 1 h1, coeff_bondDensity_unit p w (Or.inr h1)]
    · have hnot : ¬ Within (.inl ()) w 1 := not_within_one_of_ne h0 h1
      have hdiff1 : coeff b w (h - u) = 0 :=
        (mem_range_iff b (siteBasis_unit _) (h - u) 1).mp hu.1 w hnot
      have hpot : coeff b w (Op.site (potential p) 0) = 0 :=
        (mem_range_iff b (siteBasis_unit _) (Op.site (potential p) 0) 1).mp
          (site_mem_rangeLE_one .periodic (potential p) (0 : Fin 2)) w hnot
      have hasm : assemble (d := 3) (N := 6) (k := 2) (by decide) (fun _ => h - canonDensity p) ∈
          Chain.rangeLE (Fin 3) .periodic 6 1 := by
        have h6mem : 6 ∈ (periodic.family p).sizes := show 2 ≤ 6 by decide
        have eq0 : assemble (d := 3) (N := 6) (k := 2) (by decide) (fun _ => h - canonDensity p) = 0 := by
          change ∑ j : Fin 6, Op.embed (Chain.shift j (by decide : 2 ≤ 6)) (h - canonDensity p) = 0
          simp only [Op.embed_sub, Finset.sum_sub_distrib]
          change Chain.translationSum .periodic (by decide : 2 ≤ 6) h -
            Chain.translationSum .periodic (by decide : 2 ≤ 6) (canonDensity p) = 0
          have h1 : Chain.translationSum .periodic (by decide : 2 ≤ 6) h =
              hamiltonian .periodic p 6 := hdens.2 6 h6mem (by decide)
          have h2 : Chain.translationSum .periodic (by decide : 2 ≤ 6) (canonDensity p) =
              hamiltonian .periodic p 6 := (canonDensity_isBondDensity p).2 6 h6mem (by decide)
          rw [h1, h2, sub_self]
        rw [eq0]
        exact Submodule.zero_mem _
      have hdiff2 : coeff b w (h - canonDensity p) = 0 :=
        (assemble_lower_iff b (siteBasis_unit _) (by decide : 2 * 2 ≤ 6)
          (fun _ => h - canonDensity p)).mp hasm 0 w h0 h1
      rw [map_sub, sub_eq_zero] at hdiff1 hdiff2
      rw [← hdiff1, hdiff2, canonDensity, map_add, hpot, add_zero]

private theorem trace_tensor_two (A B : Site) :
    (Op.tensor ![A, B]).trace = A.trace * B.trace := by
  let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
    { toFun := fun s => (s 0, s 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun s => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  calc
    (Op.tensor ![A, B]).trace = ∑ s : Fin 2 → Fin 3, A (s 0) (s 0) * B (s 1) (s 1) := by
      simp [Matrix.trace, Matrix.diag_apply, Op.tensor_apply, Fin.prod_univ_two]
    _ = ∑ p : Fin 3 × Fin 3, A p.1 p.1 * B p.2 p.2 :=
      Fintype.sum_equiv e (fun s => A (s 0) (s 0) * B (s 1) (s 1))
        (fun p => A p.1 p.1 * B p.2 p.2) (fun _ => rfl)
    _ = A.trace * B.trace := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

private theorem orth_tensor_of_site (M A B : Site) (j : Fin 2)
    (hA : A.trace = 0) (hB : B.trace = 0) :
    Orthogonal (Op.site M j) (Op.tensor ![A, B]) := by
  unfold Orthogonal
  rw [Op.site, Op.tensor_conjTranspose, Op.tensor_mul]
  match j with
  | 0 =>
    have eq : (Op.tensor fun i : Fin 2 =>
        (Function.update (fun _ : Fin 2 => (1 : Site)) 0 M i).conjTranspose * ![A, B] i) =
        Op.tensor ![M.conjTranspose * A, B] := by
      congr 1; funext i; match i with | 0 => simp | 1 => simp
    rw [eq, trace_tensor_two, hB, mul_zero]
  | 1 =>
    have eq : (Op.tensor fun i : Fin 2 =>
        (Function.update (fun _ : Fin 2 => (1 : Site)) 1 M i).conjTranspose * ![A, B] i) =
        Op.tensor ![A, M.conjTranspose * B] := by
      congr 1; funext i; match i with | 0 => simp | 1 => simp
    rw [eq, trace_tensor_two, hA, zero_mul]

private theorem orth_rangeLE1_tensor (A B : Site) (hA : A.trace = 0) (hB : B.trace = 0)
    {T : Op (Fin 3) (Fin 2)} (hT : T ∈ Chain.rangeLE (Fin 3) .periodic 2 1) :
    Orthogonal T (Op.tensor ![A, B]) := by
  induction hT using Submodule.span_induction with
  | mem X gen =>
    rcases gen with rfl | ⟨m, hm, short, j, _, Y, rfl⟩
    · simp only [Orthogonal, Matrix.conjTranspose_one, one_mul, trace_tensor_two, hA, zero_mul]
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp short with rfl | rfl
      · have hY : Op.embed (Chain.shift j hm) Y = Y ![] ![] • (1 : Op (Fin 3) (Fin 2)) := by
          ext s t
          simp only [Op.embed_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases hst : s = t
          · subst hst
            simp only [↓reduceIte, mul_one]
            exact congrArg₂ Y (Subsingleton.elim _ _) (Subsingleton.elim _ _)
          · have hnot : ¬ ∀ i : Fin 2, (∀ a : Fin 0, Chain.shift j hm a ≠ i) → s i = t i :=
              fun h => hst (funext fun i => h i fun a => a.elim0)
            rw [ite_eq_right hnot, ite_eq_right hst, mul_zero]
        rw [hY, Orthogonal, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul,
          Matrix.conjTranspose_one, one_mul, trace_tensor_two, hA, zero_mul, smul_zero]
      · let M : Site := Matrix.of fun x y => Y ![x] ![y]
        have hY : Op.embed (Chain.shift j hm) Y = Op.site M j := by
          ext s t
          have hsh : ∀ a : Fin 1, Chain.shift j hm a = j := fun a => by
            match a with | 0 => simp [Chain.shift_apply, Chain.offset_zero]
          simp only [Op.embed_apply, Op.site, Op.tensor_apply, Fin.prod_univ_two, M]
          match j with
          | 0 =>
            by_cases h1 : s 1 = t 1
            · have hall : ∀ i : Fin 2, (∀ a : Fin 1, Chain.shift (0 : Fin 2) hm a ≠ i) → s i = t i := by
                intro i hi; match i with
                | 0 => exact absurd (hsh 0) (hi 0)
                | 1 => exact h1
              rw [ite_eq_left hall]
              simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
                Matrix.of_apply, h1, Matrix.one_apply_eq, mul_one]
              congr 1 <;> (funext a; match a with | 0 => simp [hsh])
            · have hnot : ¬ ∀ i : Fin 2, (∀ a : Fin 1, Chain.shift (0 : Fin 2) hm a ≠ i) → s i = t i :=
                fun h => h1 (h 1 fun a => by rw [hsh]; decide)
              rw [ite_eq_right hnot]
              simp [Matrix.one_apply_ne h1]
          | 1 =>
            by_cases h0 : s 0 = t 0
            · have hall : ∀ i : Fin 2, (∀ a : Fin 1, Chain.shift (1 : Fin 2) hm a ≠ i) → s i = t i := by
                intro i hi; match i with
                | 0 => exact h0
                | 1 => exact absurd (hsh 0) (hi 0)
              rw [ite_eq_left hall]
              simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
                Matrix.of_apply, h0, Matrix.one_apply_eq, one_mul]
              congr 1 <;> (funext a; match a with | 0 => simp [hsh])
            · have hnot : ¬ ∀ i : Fin 2, (∀ a : Fin 1, Chain.shift (1 : Fin 2) hm a ≠ i) → s i = t i :=
                fun h => h0 (h 0 fun a => by rw [hsh]; decide)
              rw [ite_eq_right hnot]
              simp [Matrix.one_apply_ne h0]
        rw [hY]
        exact orth_tensor_of_site M A B j hA hB
  | zero => simp [Orthogonal]
  | add X Y _ _ hx hy =>
    simp only [Orthogonal, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add] at hx hy ⊢
    rw [hx, hy, add_zero]
  | smul c X _ hx =>
    simp only [Orthogonal, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul] at hx ⊢
    rw [hx, smul_zero]

private theorem isStrictPart_canonDensity (p : Parameters) :
    IsStrictPart (canonDensity p) (bondDensity p) := by
  refine ⟨?_, fun T hT => ?_⟩
  · simpa [canonDensity] using site_mem_rangeLE_one .periodic (potential p) (0 : Fin 2)
  · simp only [Orthogonal, bondDensity, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
      Matrix.trace_smul]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [orth_rangeLE1_tensor (generator a) (generator b) (generator_trace a) (generator_trace b) hT,
      smul_zero]

private theorem bond_eq (p : Parameters) (c : ℝ) (n : Fin 8 → ℝ)
    (eq : ∀ a b, p.K a b = c * n a * n b) :
    bondDensity p = (c : ℂ) • Op.tensor ![axis n, axis n] := by
  ext s t
  simp only [bondDensity, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, eq,
    Complex.ofReal_mul, Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, axis, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem axis_ne_zero {n : Fin 8 → ℝ}
    (hdip : ∀ a : Fin 8, 3 ≤ a.val → n a = 0) (hnorm : (∑ a : Fin 8, n a ^ 2) = 1) :
    axis n ≠ 0 := by
  intro hzero
  have h2 : n 2 = 0 := by
    have h00 := congrArg (fun M : Site => M 0 0) hzero
    have hsum : (axis n) 0 0 = (n 2 : ℂ) := by
      simp only [axis, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
      rw [hdip 3 (by decide), hdip 4 (by decide), hdip 5 (by decide),
        hdip 6 (by decide), hdip 7 (by decide)]
      norm_num [generator, Spin.sx, Spin.sy, Spin.sz, Spin.lowering_apply, Spin.raising, Spin.Level,
        Matrix.smul_apply, Matrix.diagonal_apply]
    rw [hsum, Matrix.zero_apply] at h00
    exact_mod_cast h00
  have h01 : ((n 0 : ℂ) - Complex.I * (n 1 : ℂ)) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 = 0 := by
    have h01' := congrArg (fun M : Site => M 0 1) hzero
    have hsum : (axis n) 0 1 = ((n 0 : ℂ) - Complex.I * (n 1 : ℂ)) * ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
      simp only [axis, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
      rw [hdip 3 (by decide), hdip 4 (by decide), hdip 5 (by decide),
        hdip 6 (by decide), hdip 7 (by decide)]
      norm_num [generator, Spin.sx, Spin.sy, Spin.sz, Spin.lowering_apply, Spin.raising, Spin.Level,
        Matrix.smul_apply, Matrix.diagonal_apply]
      ring
    rwa [hsum, Matrix.zero_apply] at h01'
  have hsqrt : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hcomb : (n 0 : ℂ) - Complex.I * (n 1 : ℂ) = 0 := by
    have h1 : ((n 0 : ℂ) - Complex.I * (n 1 : ℂ)) * ((Real.sqrt 2 : ℝ) : ℂ) = 0 := by
      linear_combination 2 * h01
    exact (mul_eq_zero.mp h1).resolve_right hsqrt
  have h0 : n 0 = 0 := by
    have := congrArg Complex.re hcomb
    simpa using this
  have h1 : n 1 = 0 := by
    have := congrArg Complex.im hcomb
    simpa using this
  have hsum0 : (∑ a : Fin 8, n a ^ 2) = 0 := by
    rw [Fin.sum_univ_eight, h0, h1, h2, hdip 3 (by decide), hdip 4 (by decide),
      hdip 5 (by decide), hdip 6 (by decide), hdip 7 (by decide)]
    norm_num
  linarith

private theorem bondDensity_ne_zero_of_rankOne {p : Parameters} (hp : rankOneCommonProjector p) :
    bondDensity p ≠ 0 := by
  obtain ⟨c, n, hc, hdip, hnorm, heq, -⟩ := hp
  have hax : axis n ≠ 0 := axis_ne_zero hdip hnorm
  intro hzero
  rw [bond_eq p c n heq] at hzero
  apply hax
  ext i j
  have hij := congrArg (fun M : Op (Fin 3) (Fin 2) => M ![i, i] ![j, j]) hzero
  simp only [Matrix.smul_apply, smul_eq_mul, Op.tensor_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply] at hij
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have hsq : axis n i j * axis n i j = 0 := (mul_eq_zero.mp hij).resolve_left hcC
  exact mul_self_eq_zero.mp hsq

private def nonscalar (D : Site) : Prop := ∀ c : ℂ, D ≠ c • (1 : Site)

private def factor (D : Site) (k : ℕ) {N : ℕ} (i : Fin N) : Site :=
  if i.val < k then D else 1

private noncomputable def stringOp (D : Site) (N k : ℕ) : Op (Fin 3) (Fin N) :=
  Op.tensor (factor D k)

private theorem embed_tensor {N m : ℕ} (e : Fin m ↪ Fin N) (v : Fin m → Site) :
    Op.embed e (Op.tensor v) = Op.tensor (Function.extend e v fun _ => 1) := by
  classical
  ext s t
  simp only [Op.embed_apply, Op.tensor_apply, Function.comp_apply]
  split_ifs with agrees
  · apply Fintype.prod_of_injective e e.injective
    · intro i hi
      rw [Function.extend_apply' _ _ _ hi, agrees i (fun j eq => hi ⟨j, eq⟩)]
      exact Matrix.one_apply_eq _
    · intro i
      rw [e.injective.extend_apply]
  · push Not at agrees
    obtain ⟨i, outside, different⟩ := agrees
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hi : i ∉ Set.range e := fun ⟨j, eq⟩ => outside j eq
    rw [Function.extend_apply' _ _ _ hi]
    simp [different]

private theorem string_mem {N k : ℕ} {D : Site} (h : k ≤ N) (hN : 0 < N) :
    stringOp D N k ∈ Chain.rangeLE (Fin 3) .periodic N k := by
  let j : Fin N := ⟨0, hN⟩
  let e := Chain.shift j h
  have val (i : Fin k) : (e i).val = i.val := by
    simp [e, j, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt h)]
  have eq : Op.embed e (Op.tensor fun _ : Fin k => D) = stringOp D N k := by
    rw [embed_tensor]
    congr 1
    funext i
    by_cases lt : i.val < k
    · let a : Fin k := ⟨i.val, lt⟩
      have hit : e a = i := Fin.ext (val a)
      rw [← hit, e.injective.extend_apply]
      simp [factor, hit, lt]
    · have miss : i ∉ Set.range e := by
        rintro ⟨a, rfl⟩
        exact lt (val a ▸ a.isLt)
      rw [Function.extend_apply' _ _ _ miss]
      simp [factor, lt]
  rw [← eq]
  exact Chain.embed_shift_mem_rangeLE h le_rfl (Finset.mem_univ j) _

private theorem string_hermitian {N k : ℕ} {D : Site} (hD : D.IsHermitian) :
    (stringOp D N k).IsHermitian := by
  rw [Matrix.IsHermitian, stringOp, Op.tensor_conjTranspose]
  congr 1
  funext i
  by_cases h : i.val < k <;> simp [factor, h, hD.eq]

private theorem string_not_mem_two {N : ℕ} {D : Site} (hD : nonscalar D) (h6 : 6 ≤ N) :
    stringOp D N 3 ∉ Chain.rangeLE (Fin 3) .periodic N 2 := by
  let b := siteBasis (by decide : 0 < 3)
  have strict : ∃ a : StrictIndex 3, b.repr D (.inr a) ≠ 0 := by
    by_contra all
    push Not at all
    apply hD (b.repr D (.inl ()))
    conv_lhs => rw [← b.sum_repr D]
    rw [Fintype.sum_sum_type, Fintype.sum_unique]
    have zero : ∑ a : StrictIndex 3, b.repr D (.inr a) • b (.inr a) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [all a, zero_smul]
    rw [zero, add_zero, siteBasis_unit]
  obtain ⟨a, ha⟩ := strict
  let w : Fin N → Letter 3 := fun i => if i.val < 3 then .inr a else .inl ()
  have nonzero : coeff b w (stringOp D N 3) ≠ 0 := by
    rw [stringOp, coeff_tensor]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    by_cases lt : i.val < 3
    · simp [w, factor, lt, ha]
    · simp only [w, factor, lt, ↓reduceIte]
      have : b.repr (1 : Site) (.inl ()) = 1 := by
        rw [← siteBasis_unit (by decide : 0 < 3), b.repr_self]
        simp
      rw [this]
      exact one_ne_zero
  intro mem
  apply nonzero
  refine (mem_range_iff b (siteBasis_unit _) _ 2).mp mem w ?_
  rintro (unit | ⟨j, cover⟩)
  · have := unit ⟨0, by omega⟩
    simp [w] at this
  · have hit (r : ℕ) (hr : r < 3) : ∃ m < 2, (j.val + m) % N = r := by
      have ne : w ⟨r, by omega⟩ ≠ .inl () := by simp [w, hr]
      obtain ⟨m, hm, eq⟩ := cover ⟨r, by omega⟩ ne
      exact ⟨m, hm, (congrArg Fin.val eq).symm⟩
    obtain ⟨m0, hm0, e0⟩ := hit 0 (by decide)
    obtain ⟨m1, hm1, e1⟩ := hit 1 (by decide)
    obtain ⟨m2, hm2, e2⟩ := hit 2 (by decide)
    have hneq : m0 ≠ m1 ∧ m0 ≠ m2 ∧ m1 ≠ m2 := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;> omega
    omega

private theorem string_commute_site {N k : ℕ} {D A : Site} (hA : Commute A D) (j : Fin N) :
    Commute (Op.site A j) (stringOp D N k) := by
  rw [Commute, SemiconjBy, Op.site, stringOp, Op.tensor_mul, Op.tensor_mul]
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi
    by_cases lt : i.val < k <;> simp [factor, lt, hA.eq]
  · simp [Function.update_of_ne hi]

private theorem string_commute_pair {N k : ℕ} {D A : Site} (hA : Commute A D)
    (e : Fin 2 ↪ Fin N) :
    Commute (Op.embed e (Op.tensor ![A, A])) (stringOp D N k) := by
  rw [embed_tensor, Commute, SemiconjBy, stringOp, Op.tensor_mul, Op.tensor_mul]
  congr 1
  funext i
  by_cases mem : i ∈ Set.range e
  · obtain ⟨a, rfl⟩ := mem
    rw [e.injective.extend_apply]
    have hval : (![A, A] : Fin 2 → Site) a = A := by fin_cases a <;> rfl
    rw [hval]
    by_cases lt : (e a).val < k <;> simp [factor, lt, hA.eq]
  · rw [Function.extend_apply' _ _ _ mem, one_mul, mul_one]

private theorem nonscalar_projector {P : Site} (idem : P * P = P) (nz : P ≠ 0) (ne : P ≠ 1) :
    nonscalar P := by
  intro c eq
  rw [eq, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul] at idem
  have hc := congrArg (fun M : Site => M 0 0) idem
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hc
  rcases mul_eq_zero.mp (show c * (c - 1) = 0 by rw [mul_sub, hc, mul_one, sub_self]) with h | h
  · exact nz (by rw [eq, h, zero_smul])
  · exact ne (by rw [eq, sub_eq_zero.mp h, one_smul])

private noncomputable def sector : Site := Matrix.diagonal ![1, 0, 0]

private theorem sector_example : ∃ p, rankOneCommonProjector p := by
  let n : Fin 8 → ℝ := fun a => if a = 2 then 1 else 0
  let p : Parameters := ⟨Matrix.of (fun a b => 1 * n a * n b), 0⟩
  refine ⟨p, 1, n, one_ne_zero, ?_, ?_, fun _ _ => rfl, sector, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; simp [n, show a ≠ 2 by omega]
  · simp [n, ite_pow]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sector]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sector]
  · intro eq; have := congrArg (fun M : Site => M 0 0) eq; simp [sector] at this
  · intro eq; have := congrArg (fun M : Site => M 1 1) eq; simp [sector] at this
  · have ax : axis n = Spin.sz 2 := by
      suffices axis n = generator 2 from this
      rw [axis, Finset.sum_eq_single 2]
      · simp [n]
      · intro a _ ha; simp [n, ha]
      · simp
    rw [ax, Commute, SemiconjBy, sector, Spin.sz, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    simp [mul_comm]
  · simp [potential, p]

public theorem periodicFreeSpins :
    Tasks.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.periodic.freeSpins where
  nonempty := ⟨⟨0, 0⟩, rfl⟩
  outside p hp := by
    rintro ⟨_, _, _, h, u, hdens, hu, hne⟩
    have hzero : bondDensity p = 0 := by simp [bondDensity, show p.K = 0 from hp]
    exact hne ((eq_bondDensity_of_isStrictPart p hdens hu).trans hzero)

public theorem periodicRankOneCommonProjector :
    Tasks.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.periodic.rankOneCommonProjector where
  nonempty := sector_example
  applicable p hp := by
    refine ⟨show 2 ≤ 3 by decide, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩, ?_,
      canonDensity p, bondDensity p, canonDensity_isBondDensity p,
      isStrictPart_canonDensity p, bondDensity_ne_zero_of_rankOne hp⟩
    intro N hN
    refine ⟨hamiltonian_isHermitian .periodic p N, ?_⟩
    rw [← (canonDensity_isBondDensity p).2 N hN (show 2 ≤ N from hN)]
    exact translationInvariant_sum _ _
  satisfies p hp := by
    obtain ⟨c, n, -, -, -, heq, P, herm, idem, nz, ne, ax, pot⟩ := hp
    refine ⟨6, le_rfl, fun N _ h6 => ?_⟩
    refine ⟨stringOp P N 3, string_hermitian herm,
      ⟨string_mem (by omega) (by omega), ?_⟩,
      string_not_mem_two (nonscalar_projector idem nz ne) h6⟩
    have h2 : 2 ≤ N := by omega
    change Commute (hamiltonian .periodic p N) (stringOp P N 3)
    simp only [hamiltonian, h2, ↓reduceDIte]
    refine Commute.add_left ?_ (Commute.sum_left _ _ _ fun j _ => string_commute_site pot.symm j)
    refine Commute.sum_left _ _ _ fun j _ => ?_
    rw [bond_eq p c n heq, Op.embed_smul]
    exact (string_commute_pair ax.symm (Chain.shift j h2)).smul_left _

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity
