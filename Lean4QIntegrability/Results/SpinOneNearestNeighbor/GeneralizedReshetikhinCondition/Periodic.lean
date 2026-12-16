module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Density
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.TracelessBasis
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Translation
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Generalized Reshetikhin condition results on the two formalized periodic subdomains
of `SpinOneNearestNeighbor`:
- `freeSpins`: `not_applicable` because every periodic bond density has `strictPart h = 0`.
- `rankOneCommonProjector`: `fails` because `strictPart h = c (S^n ⊗ S^n) ≠ 0` lies in scope,
  yet adjacent bonds commute (`[leftBond u, rightBond u] = 0`), collapsing the candidate
  range-three charge into `rangeLE .periodic N 2`. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart charge)
open Lean4QIntegrability.HokkyoNonintegrability (translationInvariant_sum)
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity leftBond rightBond)
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.LocalCoordinates
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX
  (embed_site site_mem_rangeLE_one)

attribute [local instance] LieRing.ofAssociativeRing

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

private theorem strictPart_add (A B : Op (Fin 3) (Fin 2)) :
    strictPart (A + B) = strictPart A + strictPart B := by
  ext s t
  simp only [strictPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.of_apply, Matrix.trace_add,
    Finset.sum_add_distrib, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

private theorem strictPart_smul (c : ℂ) (A : Op (Fin 3) (Fin 2)) :
    strictPart (c • A) = c • strictPart A := by
  ext s t
  simp only [strictPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.of_apply, Matrix.trace_smul,
    ← Finset.mul_sum, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

private theorem strictPart_zero : strictPart (0 : Op (Fin 3) (Fin 2)) = 0 := by
  simpa using strictPart_smul 0 0

private theorem strictPart_sum {ι : Type*} (s : Finset ι) (f : ι → Op (Fin 3) (Fin 2)) :
    strictPart (∑ i ∈ s, f i) = ∑ i ∈ s, strictPart (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [strictPart_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, strictPart_add, ih]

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

private theorem strictPart_tensor_traceless (A B : Site) (hA : A.trace = 0) (hB : B.trace = 0) :
    strictPart (Op.tensor ![A, B]) = Op.tensor ![A, B] := by
  have htr₂ : (Matrix.of fun x y : Fin 3 => ∑ z : Fin 3, Op.tensor ![A, B] ![x, z] ![y, z]) = 0 := by
    ext x y
    simp only [Matrix.of_apply, Matrix.zero_apply, Op.tensor_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← Finset.mul_sum]
    change A x y * B.trace = 0
    rw [hB, mul_zero]
  have htr₁ : (Matrix.of fun x y : Fin 3 => ∑ z : Fin 3, Op.tensor ![A, B] ![z, x] ![z, y]) = 0 := by
    ext x y
    simp only [Matrix.of_apply, Matrix.zero_apply, Op.tensor_apply, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← Finset.sum_mul]
    change A.trace * B x y = 0
    rw [hA, zero_mul]
  have htr : (Op.tensor ![A, B]).trace = 0 := by rw [trace_tensor_two, hA, zero_mul]
  have hsite0 : Op.site (0 : Site) (0 : Fin 2) = 0 := by
    ext s t; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
  have hsite1 : Op.site (0 : Site) (1 : Fin 2) = 0 := by
    ext s t; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
  rw [strictPart, htr₂, htr₁, htr, hsite0, hsite1]
  simp

private theorem strictPart_one : strictPart (1 : Op (Fin 3) (Fin 2)) = 0 := by
  ext s t
  have hs : s = ![s 0, s 1] := funext fun i => by match i with | 0 => rfl | 1 => rfl
  have ht : t = ![t 0, t 1] := funext fun i => by match i with | 0 => rfl | 1 => rfl
  have htr : (1 : Op (Fin 3) (Fin 2)).trace = 9 := by
    simp [Matrix.trace_one]
  have h1 : ∀ x y : Fin 3, (∑ z : Fin 3, (1 : Op (Fin 3) (Fin 2)) ![x, z] ![y, z]) =
      if x = y then 3 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp only [ite_eq_right hxy]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [Matrix.one_apply_ne]
      intro eq; exact hxy (congrFun eq 0)
  have h2 : ∀ x y : Fin 3, (∑ z : Fin 3, (1 : Op (Fin 3) (Fin 2)) ![z, x] ![z, y]) =
      if x = y then 3 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp only [ite_eq_right hxy]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [Matrix.one_apply_ne]
      intro eq; exact hxy (congrFun eq 1)
  simp only [strictPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.of_apply, h1, h2, htr,
    Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.zero_apply]
  by_cases h0 : s 0 = t 0 <;> by_cases h1' : s 1 = t 1
  · have hst : s = t := funext fun i => by match i with | 0 => exact h0 | 1 => exact h1'
    subst hst; norm_num [Matrix.one_apply]
  · have hst : s ≠ t := fun eq => h1' (congrFun eq 1)
    simp [hst, h0, h1', Matrix.one_apply]
  · have hst : s ≠ t := fun eq => h0 (congrFun eq 0)
    simp [hst, h0, h1', Matrix.one_apply]
  · have hst : s ≠ t := fun eq => h0 (congrFun eq 0)
    simp [hst, h0, h1']

private theorem strictPart_site (M : Site) (j : Fin 2) :
    strictPart (Op.site M j) = 0 := by
  have htr0 : (Op.site M (0 : Fin 2)).trace = 3 * M.trace := by
    have eq : Op.site M (0 : Fin 2) = Op.tensor ![M, 1] := by
      ext s t; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
    rw [eq, trace_tensor_two, Matrix.trace_one, Fintype.card_fin]
    ring
  have htr1 : (Op.site M (1 : Fin 2)).trace = 3 * M.trace := by
    have eq : Op.site M (1 : Fin 2) = Op.tensor ![1, M] := by
      ext s t; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
    rw [eq, trace_tensor_two, Matrix.trace_one, Fintype.card_fin]
    ring
  match j with
  | 0 =>
    have hA : (Matrix.of fun x y : Fin 3 => ∑ z : Fin 3, Op.site M (0 : Fin 2) ![x, z] ![y, z]) =
        (3 : ℂ) • M := by
      ext x y; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
    have hB : (Matrix.of fun x y : Fin 3 => ∑ z : Fin 3, Op.site M (0 : Fin 2) ![z, x] ![z, y]) =
        M.trace • (1 : Site) := by
      ext x y
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy
        simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.trace, Matrix.diag_apply]
      · simp [hxy, Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.one_apply_ne hxy]
    rw [strictPart, hA, hB, htr0]
    ext s t
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Op.site, Op.tensor_apply, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.zero_apply]
    by_cases h0 : s 0 = t 0 <;> by_cases h1 : s 1 = t 1
    · have hst : s = t := funext fun i => by match i with | 0 => exact h0 | 1 => exact h1
      subst hst; simp; ring
    · have hst : s ≠ t := fun eq => h1 (congrFun eq 1)
      simp [hst, h0, h1]
    · have hst : s ≠ t := fun eq => h0 (congrFun eq 0)
      simp [hst, h0]; ring
    · have hst : s ≠ t := fun eq => h0 (congrFun eq 0)
      simp [hst, h0, h1]
  | 1 =>
    have hA : (Matrix.of fun x y : Fin 3 => ∑ z : Fin 3, Op.site M (1 : Fin 2) ![x, z] ![y, z]) =
        M.trace • (1 : Site) := by
      ext x y
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases hxy : x = y
      · subst hxy
        simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.trace, Matrix.diag_apply]
      · simp [hxy, Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.one_apply_ne hxy]
    have hB : (Matrix.of fun x y : Fin 3 => ∑ z : Fin 3, Op.site M (1 : Fin 2) ![z, x] ![z, y]) =
        (3 : ℂ) • M := by
      ext x y; simp [Op.site, Op.tensor_apply, Fin.prod_univ_two]
    rw [strictPart, hA, hB, htr1]
    ext s t
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Op.site, Op.tensor_apply, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Matrix.zero_apply]
    by_cases h0 : s 0 = t 0 <;> by_cases h1 : s 1 = t 1
    · have hst : s = t := funext fun i => by match i with | 0 => exact h0 | 1 => exact h1
      subst hst; simp; ring
    · have hst : s ≠ t := fun eq => h1 (congrFun eq 1)
      simp [hst, h1]; ring
    · have hst : s ≠ t := fun eq => h0 (congrFun eq 0)
      simp [hst, h0, h1]
    · have hst : s ≠ t := fun eq => h0 (congrFun eq 0)
      simp [hst, h0, h1]

private theorem strictPart_eq_zero_of_mem_rangeLE1 {T : Op (Fin 3) (Fin 2)}
    (hT : T ∈ Chain.rangeLE (Fin 3) .periodic 2 1) : strictPart T = 0 := by
  induction hT using Submodule.span_induction with
  | mem X gen =>
    rcases gen with rfl | ⟨m, hm, short, j, _, Y, rfl⟩
    · exact strictPart_one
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
        rw [hY, strictPart_smul, strictPart_one, smul_zero]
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
        exact strictPart_site M j
  | zero => exact strictPart_zero
  | add X Y _ _ hx hy => rw [strictPart_add, hx, hy, add_zero]
  | smul c X _ hx => rw [strictPart_smul, hx, smul_zero]

private theorem strictPart_bondDensity (p : Parameters) :
    strictPart (bondDensity p) = bondDensity p := by
  simp only [bondDensity, strictPart_sum, strictPart_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [strictPart_tensor_traceless (generator a) (generator b) (generator_trace a) (generator_trace b)]

private theorem strictPart_eq_bondDensity (p : Parameters) {h : Op (Fin 3) (Fin 2)}
    (hdens : IsBondDensity (periodic.family p) h) : strictPart h = bondDensity p := by
  let b := siteBasis (by decide : 0 < 3)
  have hdiff_mem : h - canonDensity p ∈ Chain.rangeLE (Fin 3) .periodic 2 1 := by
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
    refine (mem_range_iff b (siteBasis_unit _) (h - canonDensity p) 1).mpr fun w hw => ?_
    have h0 : w 0 ≠ .inl () := fun eq => hw (Or.inr ⟨1, fun i hi => by
      match i with
      | 0 => exact absurd eq hi
      | 1 => exact ⟨0, by decide, by simp [Chain.offset_zero]⟩⟩)
    have h1 : w 1 ≠ .inl () := fun eq => hw (Or.inr ⟨0, fun i hi => by
      match i with
      | 0 => exact ⟨0, by decide, by simp [Chain.offset_zero]⟩
      | 1 => exact absurd eq hi⟩)
    exact (assemble_lower_iff b (siteBasis_unit _) (by decide : 2 * 2 ≤ 6)
      (fun _ => h - canonDensity p)).mp hasm 0 w h0 h1
  have hsplit : h = bondDensity p + (Op.site (potential p) 0 + (h - canonDensity p)) := by
    simp [canonDensity]; abel
  rw [hsplit, strictPart_add, strictPart_bondDensity, strictPart_add,
    strictPart_site, strictPart_eq_zero_of_mem_rangeLE1 hdiff_mem, add_zero, add_zero]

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

private theorem lie_left_right_rankOne (c : ℂ) (S : Site) :
    let u : Op (Fin 3) (Fin 2) := c • Op.tensor ![S, S]
    ⁅leftBond u, rightBond u⁆ = 0 := by
  intro u
  have hl : leftBond u = c • Op.tensor ![S, S, 1] := by
    simp only [u, leftBond, Op.embed_smul, embed_tensor]
    congr 2; funext i; match i with
    | 0 =>
      have h := (Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3)).injective.extend_apply ![S, S] (fun _ => 1) 0
      simpa [Chain.shift_apply, Chain.offset] using h
    | 1 =>
      have h := (Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3)).injective.extend_apply ![S, S] (fun _ => 1) 1
      simpa [Chain.shift_apply, Chain.offset] using h
    | 2 =>
      have h : (2 : Fin 3) ∉ Set.range (Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3)) := by
        rintro ⟨a, ha⟩; fin_cases a <;> simp [Chain.shift_apply, Chain.offset] at ha
      rw [Function.extend_apply' _ _ _ h]; rfl
  have hr : rightBond u = c • Op.tensor ![1, S, S] := by
    simp only [u, rightBond, Op.embed_smul, embed_tensor]
    congr 2; funext i; match i with
    | 0 =>
      have h : (0 : Fin 3) ∉ Set.range (Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3)) := by
        rintro ⟨a, ha⟩; fin_cases a <;> simp [Chain.shift_apply, Chain.offset] at ha
      rw [Function.extend_apply' _ _ _ h]; rfl
    | 1 =>
      have h := (Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3)).injective.extend_apply ![S, S] (fun _ => 1) 0
      simpa [Chain.shift_apply, Chain.offset] using h
    | 2 =>
      have h := (Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3)).injective.extend_apply ![S, S] (fun _ => 1) 1
      simpa [Chain.shift_apply, Chain.offset] using h
  rw [hl, hr]
  change (c • Op.tensor ![S, S, 1]) * (c • Op.tensor ![1, S, S]) -
      (c • Op.tensor ![1, S, S]) * (c • Op.tensor ![S, S, 1]) = 0
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Op.tensor_mul, Op.tensor_mul]
  have hmul : (Op.tensor fun i : Fin 3 => ![S, S, 1] i * ![1, S, S] i) =
      (Op.tensor fun i : Fin 3 => ![1, S, S] i * ![S, S, 1] i) := by
    congr 1; funext i; match i with | 0 => simp | 1 => simp | 2 => simp
  rw [hmul, sub_self]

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
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.freeSpins where
  nonempty := ⟨⟨0, 0⟩, rfl⟩
  outside p hp := by
    rintro ⟨_, _, _, h, hdens, hne⟩
    have hzero : bondDensity p = 0 := by simp [bondDensity, show p.K = 0 from hp]
    exact hne ((strictPart_eq_bondDensity p hdens).trans hzero)

public theorem periodicRankOneCommonProjector :
    Tasks.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition.periodic.rankOneCommonProjector where
  nonempty := sector_example
  applicable p hp := by
    refine ⟨show 2 ≤ 3 by decide, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩, ?_,
      canonDensity p, canonDensity_isBondDensity p, ?_⟩
    · intro N hN
      refine ⟨hamiltonian_isHermitian .periodic p N, ?_⟩
      rw [← (canonDensity_isBondDensity p).2 N hN (show 2 ≤ N from hN)]
      exact translationInvariant_sum _ _
    · have hsp : strictPart (canonDensity p) = bondDensity p :=
        strictPart_eq_bondDensity p (canonDensity_isBondDensity p)
      change strictPart (canonDensity p) ≠ 0
      rw [hsp]
      exact bondDensity_ne_zero_of_rankOne hp
  satisfies p hp hSat := by
    obtain ⟨c, n, _, _, _, heq, -⟩ := hp
    obtain ⟨A, _, B, h6, hcharge⟩ := hSat (canonDensity p) (canonDensity_isBondDensity p)
    have hBmem : B ∈ (periodic.family p).sizes := show 2 ≤ B by omega
    obtain ⟨_, hnot2, _⟩ := hcharge B hBmem le_rfl
    apply hnot2
    have hsp : strictPart (canonDensity p) = (c : ℂ) • Op.tensor ![axis n, axis n] :=
      (strictPart_eq_bondDensity p (canonDensity_isBondDensity p)).trans (bond_eq p c n heq)
    change charge ((by decide : 3 ≤ 6).trans h6) (strictPart (canonDensity p)) A ∈
      Chain.rangeLE (Fin 3) .periodic B 2
    rw [hsp]
    unfold charge
    rw [lie_left_right_rankOne (c : ℂ) (axis n)]
    have hts0 : Chain.translationSum .periodic ((by decide : 3 ≤ 6).trans h6) (0 : Op (Fin 3) (Fin 3)) = 0 := by
      simp [Chain.translationSum, Op.embed_zero]
    rw [hts0, smul_zero, zero_add]
    exact Chain.translationSum_mem_rangeLE _ le_rfl A

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.GeneralizedReshetikhinCondition
