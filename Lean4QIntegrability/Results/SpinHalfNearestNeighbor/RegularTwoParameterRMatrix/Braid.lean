module

public import Lean4QIntegrability.Criteria.RegularTwoParameterRMatrix.Basic
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Rational
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.RegularTwoParameterRMatrix
open ReshetikhinCondition (leftBond rightBond)
open LocalConservedQuantityHierarchy.XXX
open NormedSpace
open scoped Matrix.Norms.Operator

noncomputable section

abbrev Bond := Op (Fin 2) (Fin 2)
abbrev Triple := Op (Fin 2) (Fin 3)

def bare (J : ℂ) (s : ℂ) : Bond :=
  (1 - Complex.I * J * s) • (1 + (2 * Complex.I * J * s) • swap 0 1)

def dressed (J : ℂ) (G : Bond) : Checked 2 :=
  fun p => exp (p.1 • G) * bare J (p.1 - p.2) * exp (-p.2 • G)

private theorem rational {M : Type} [Ring M] [Algebra ℂ M] (X Y : M)
    (xx : X * X = 1) (yy : Y * Y = 1) (braid : Y * X * Y = X * Y * X)
    (a b : ℂ) :
    (1 + a • Y) * (1 + (a + b) • X) * (1 + b • Y) =
      (1 + b • X) * (1 + (a + b) • Y) * (1 + a • X) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, xx, yy, braid]
  module

-- Move the exponentials to the two ends of the braid. X and Y are the same
-- one-site evolution on the first and second factors, respectively.
private theorem dress {M : Type} [Monoid M] (X Y : ℂ → M)
    (xy : ∀ s t, Commute (X s) (Y t)) (xx : ∀ s t, Commute (X s) (X t))
    (inv : ∀ t, X (-t) * X t = 1) (invY : ∀ t, Y (-t) * Y t = 1)
    (A B D P Q S : M)
    (ha : ∀ t, Commute (Y t * X t) A) (hd : ∀ t, Commute (X t * Y t) D)
    (hq : ∀ t, Commute (X t * Y t) Q)
    (hb : ∀ t, Commute (X t) B) (hp : ∀ t, Commute (X t) P)
    (hs : ∀ t, Commute (X t) S) (h : P * Q * S = A * B * D) (u v w : ℂ) :
    Y u * P * Y (-v) * (X u * Q * X (-w)) * (Y v * S * Y (-w)) =
      X v * A * X (-w) * (Y u * B * Y (-w)) * (X u * D * X (-v)) := by
  have twist : Y (-v) * Q * Y v = X v * Q * X (-v) := by
    have e := congrArg (fun z => Y (-v) * z * X (-v)) (hq v).eq
    simp only [(xy v v).eq, ← mul_assoc, invY, one_mul] at e
    rw [mul_assoc _ (X v), (xx v (-v)).eq, inv, mul_one] at e
    exact e.symm
  have l : Y u * P * Y (-v) * (X u * Q * X (-w)) * (Y v * S * Y (-w)) =
      X v * (Y u * X u) * (P * Q * S) * (X (-w) * Y (-w)) * X (-v) := by
    simp only [mul_assoc]
    rw [(xy u (-v)).symm.left_comm, (hp u).symm.left_comm, (xy (-w) v).left_comm,
      (hs (-w)).left_comm, ← mul_assoc (Y (-v)) Q, ← mul_assoc (Y (-v) * Q), twist]
    simp only [mul_assoc]
    rw [(hp v).symm.left_comm, (xx u v).left_comm, (xy v u).symm.left_comm,
      (hs (-v)).left_comm, (xx (-v) (-w)).left_comm, (xy (-v) (-w)).eq]
  rw [l, h]
  simp only [mul_assoc]
  rw [(xy (-w) u).left_comm, (hb (-w)).left_comm, (xy u (-w)).symm.left_comm,
    (xx (-w) u).left_comm, (hb u).symm.left_comm, ← mul_assoc (Y u) (X u),
    (ha u).left_comm, ← mul_assoc (X (-w)) (Y (-w)), (hd (-w)).symm.left_comm]
  simp only [mul_assoc]

private theorem embed_swap {N : ℕ} (e : Fin 2 ↪ Fin N) :
    Op.embed e (swap (B := (Fin 2)) 0 1) = swap (e 0) (e 1) := by
  ext s t
  rw [Op.embed_apply, swap_apply, swap_apply]
  have equiv :
      ((∀ i, (∀ a, e a ≠ i) → s i = t i) ∧ (s ∘ e) ∘ Equiv.swap 0 1 = t ∘ e) ↔
        s ∘ Equiv.swap (e 0) (e 1) = t := by
    constructor
    · rintro ⟨off, on⟩
      funext i
      by_cases inside : ∃ a, e a = i
      · obtain ⟨j, rfl⟩ := inside
        simpa [Function.comp_def, e.injective.swap_apply] using congrFun on j
      · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
          (Ne.symm (not_exists.mp inside 0)) (Ne.symm (not_exists.mp inside 1))]
        exact off i (not_exists.mp inside)
    · intro eq
      refine ⟨fun i hi => ?_, funext fun j => ?_⟩
      · simpa [Equiv.swap_apply_of_ne_of_ne (Ne.symm (hi 0)) (Ne.symm (hi 1))] using congrFun eq i
      · simpa [Function.comp_def, e.injective.swap_apply] using congrFun eq (e j)
  split_ifs <;> tauto

private theorem bare_braid (J u v w : ℂ) : Braid (d := 2) (fun p => bare J (p.1 - p.2)) u v w := by
  have p : swap (B := Fin 2) (1 : Fin 3) 2 * swap 0 1 * swap 1 2 =
      swap 0 1 * swap 1 2 * swap 0 1 := by
    simp only [swap, ← sitePermutation_mul]
    congr 1
    decide
  have r := rational _ _ (swap_mul_self _ _) (swap_mul_self _ _) p
    (2 * Complex.I * J * (u - v)) (2 * Complex.I * J * (v - w))
  rw [← mul_add, sub_add_sub_cancel] at r
  simp only [Braid, bare, leftBond, rightBond, Op.embed_smul, Op.embed_add,
    Op.embed_one, embed_swap, smul_mul_assoc, mul_smul_comm]
  simp only [smul_smul]
  exact congrArg₂ (fun (c : ℂ) (z : Triple) => c • z) (by ring) r

private theorem embed_exp (e : Fin 2 ↪ Fin 3) (G : Bond) :
    Op.embed e (exp G) = exp (Op.embed e G) := by
  let f : Bond →+* Triple :=
    { toFun := Op.embed e
      map_zero' := Op.embed_zero e
      map_add' := Op.embed_add e
      map_one' := Op.embed_one e
      map_mul' := Op.embed_mul e }
  exact map_exp f (Op.embedLinear e).continuous_of_finiteDimensional G

private theorem site_commute (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (Op.site M (0 : Fin 3)) (Op.site M 1) := by
  rw [Commute, SemiconjBy, Op.site, Op.site, Op.tensor_mul, Op.tensor_mul]
  congr 1
  funext k
  fin_cases k <;> simp

private theorem total_commute (M : Matrix (Fin 2) (Fin 2) ℂ) (J s : ℂ) :
    Commute (Op.site M (0 : Fin 3) + Op.site M 1) (leftBond (bare J s)) := by
  have p : Commute (Op.site M (0 : Fin 2) + Op.site M 1) (swap 0 1) := by
    have sym (a b : Fin 2 → Fin 2) :
        (a ∘ Equiv.swap 0 1 = b) ↔ (b ∘ Equiv.swap 0 1 = a) := by
      constructor <;> intro h <;> subst_vars <;> simp [Function.comp_def]
    ext a b
    simp only [Matrix.mul_apply, swap_apply, ite_mul, mul_ite, mul_one, one_mul, mul_zero, zero_mul]
    simp_rw [sym _ b]
    simp [Op.site, Fin.prod_univ_two, Matrix.one_apply, add_comm, mul_comm]
  have q := (Commute.one_right _).add_right (p.smul_right (2 * Complex.I * J * s))
  have r : Commute (Op.site M (0 : Fin 2) + Op.site M 1) (bare J s) := q.smul_right _
  have e := congrArg (leftBond (d := 2)) r.eq
  simp only [leftBond, Op.embed_mul, Op.embed_add, NoHigherLocalCharges.XXX.embed_site] at e
  exact e

theorem dressed_braid (J : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (u v w : ℂ) :
    Braid (dressed J (Complex.I • Op.site M 0)) u v w := by
  let X := fun t : ℂ => exp (t • Complex.I • Op.site M (0 : Fin 3))
  let Y := fun t : ℂ => exp (t • Complex.I • Op.site M (1 : Fin 3))
  have xy (s t : ℂ) : Commute (X s) (Y t) :=
    ((((site_commute M).smul_left Complex.I).smul_right Complex.I).smul_left s |>.smul_right t).exp
  have inv (G : Triple) (t : ℂ) : exp (-t • G) * exp (t • G) = 1 := by
    erw [← exp_add_of_commute (((Commute.refl G).smul_left (-t)).smul_right t)]
    simp
  have left (s t : ℂ) : Commute (X t * Y t) (leftBond (bare J s)) := by
    unfold X Y
    erw [← exp_add_of_commute ((((site_commute M).smul_left Complex.I).smul_right Complex.I
      |>.smul_left t).smul_right t), ← smul_add, ← smul_add]
    exact (((total_commute M J s).smul_left _).smul_left _).exp_left
  have right (s t : ℂ) : Commute (X t) (rightBond (bare J s)) := by
    have q := NoHigherLocalCharges.XXX.commute_site_embed
      (Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3)) M (bare J s) (i := 0) (by decide)
    exact ((q.smul_left _).smul_left _).exp_left
  simp only [Braid, dressed, leftBond, rightBond, Op.embed_mul, embed_exp, Op.embed_smul,
    NoHigherLocalCharges.XXX.embed_site]
  exact dress X Y xy (fun s t => (((Commute.refl _).smul_left s).smul_right t).exp)
    (inv _) (inv _) _ _ _ _ _ _ (fun t => by rw [(xy t t).symm.eq]; exact left _ t)
    (left _) (left _) (right _) (right _) (right _) (bare_braid J u v w) u v w

end

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix
