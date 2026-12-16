module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Density
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.TracelessBasis
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.FreeSpins
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! `RegularTwoParameterRMatrix` fails on periodic `SpinOneNearestNeighbor.freeSpins`:
the family lies in the criterion's scope via the single-site potential bond density, yet
every generating bond density has vanishing strict two-site part (`strictPart h = 0`),
ruling out the criterion's nonzero strict-part requirement. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity)
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.LocalCoordinates
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site)

private abbrev Site := Matrix (Fin 3) (Fin 3) ℂ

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

private theorem strictPart_one : strictPart (1 : Op (Fin 3) (Fin 2)) = 0 := by
  ext s t
  have htr : (1 : Op (Fin 3) (Fin 2)).trace = 9 := by simp [Matrix.trace_one]
  have h1 : ∀ x y : Fin 3, (∑ z : Fin 3, (1 : Op (Fin 3) (Fin 2)) ![x, z] ![y, z]) =
      if x = y then 3 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [ite_eq_right hxy]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [Matrix.one_apply_ne]
      intro eq; exact hxy (congrFun eq 0)
  have h2 : ∀ x y : Fin 3, (∑ z : Fin 3, (1 : Op (Fin 3) (Fin 2)) ![z, x] ![z, y]) =
      if x = y then 3 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp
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

private theorem strictPart_eq_zero_of_freeSpins (p : Parameters) (hp : freeSpins p)
    {h : Op (Fin 3) (Fin 2)} (hdens : IsBondDensity (periodic.family p) h) :
    strictPart h = 0 := by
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
  have hzero : bondDensity p = 0 := by simp [bondDensity, show p.K = 0 from hp]
  have hsplit : h = Op.site (potential p) 0 + (h - canonDensity p) := by
    simp [canonDensity, hzero]
  rw [hsplit, strictPart_add, strictPart_site, strictPart_eq_zero_of_mem_rangeLE1 hdiff_mem,
    add_zero]

public theorem periodicFreeSpins :
    Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.periodic.freeSpins where
  nonempty := ⟨⟨0, 0⟩, rfl⟩
  applicable p hp :=
    ⟨ReshetikhinCondition.periodicFreeSpins.applicable p hp, fun h => False.elim (by
      change 2 ≤ 1 at h
      omega)⟩
  satisfies p hp := by
    rintro ⟨_, _, _, _, _, _, _, hd, hn⟩
    exact hn (strictPart_eq_zero_of_freeSpins p hp hd)

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
