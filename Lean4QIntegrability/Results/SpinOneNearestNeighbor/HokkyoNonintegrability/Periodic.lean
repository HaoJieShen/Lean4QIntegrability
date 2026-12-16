module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.HokkyoNonintegrability
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Density
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.TracelessBasis
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Out-of-scope (`not_applicable`) proofs for `HokkyoNonintegrability` on the two
formalized periodic subdomains of `SpinOneNearestNeighbor`:
- `freeSpins`: `bondDensity p = 0`, contradicting `InjectiveInteraction u` with `X = S^z`.
- `rankOneCommonProjector`: `u = c (S^n ⊗ S^n)` commutes with the nonzero traceless
  operator `S^n ⊗ I`, contradicting `InjectiveInteraction u`. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.HokkyoNonintegrability

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.HokkyoNonintegrability (IsStrictPart)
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

private theorem axis_trace (n : Fin 8 → ℝ) : (axis n).trace = 0 := by
  simp only [axis, Matrix.trace_sum, Matrix.trace_smul]
  exact Finset.sum_eq_zero fun a _ => by rw [generator_trace a, smul_zero]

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
    Tasks.SpinOneNearestNeighbor.HokkyoNonintegrability.periodic.freeSpins where
  nonempty := ⟨⟨0, 0⟩, rfl⟩
  outside p hp := by
    rintro ⟨_, _, _, h, u, hdens, hu, hinj, _⟩
    have hu0 : u = 0 :=
      (eq_bondDensity_of_isStrictPart p hdens hu).trans
        (by simp [bondDensity, show p.K = 0 from hp]; rfl)
    have hsz : generator 2 ≠ 0 := by
      intro hz
      have h00 := congrArg (fun M : Site => M 0 0) hz
      norm_num [generator, Spin.sz] at h00
    exact hsz ((hinj (generator 2) (generator_trace 2)).1 (hu0 ▸ Commute.zero_left _))

public theorem periodicRankOneCommonProjector :
    Tasks.SpinOneNearestNeighbor.HokkyoNonintegrability.periodic.rankOneCommonProjector where
  nonempty := sector_example
  outside p hp := by
    obtain ⟨c, n, _, hdip, hnorm, heq, -⟩ := hp
    rintro ⟨_, _, _, h, u, hdens, hu, hinj, _⟩
    have hueq : u = (c : ℂ) • Op.tensor ![axis n, axis n] :=
      (eq_bondDensity_of_isStrictPart p hdens hu).trans (bond_eq p c n heq)
    have hcomm0 : Commute (Op.tensor ![axis n, axis n]) (Op.site (axis n) 0) := by
      rw [Commute, SemiconjBy, Op.site, Op.tensor_mul, Op.tensor_mul]
      congr 1
      funext k
      match k with
      | 0 => simp
      | 1 => simp
    have hcomm : Commute u (Op.site (axis n) 0) := hueq ▸ hcomm0.smul_left (c : ℂ)
    exact axis_ne_zero hdip hnorm ((hinj (axis n) (axis_trace n)).1 hcomm)

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.HokkyoNonintegrability
