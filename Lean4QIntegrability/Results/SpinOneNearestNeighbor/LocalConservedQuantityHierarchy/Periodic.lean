module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.TracelessBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Products of a nonscalar conserved on-site observable give a commuting hierarchy.
A nonidentity coordinate survives on every site of the product. This gives the lower
range bound even when an alternative representation wraps around the ring. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.LocalCoordinates

private abbrev Site := Matrix (Fin 3) (Fin 3) ℂ

private def nonscalar (D : Site) : Prop := ∀ c : ℂ, D ≠ c • (1 : Site)

private def factor (D : Site) (k : ℕ) {N : ℕ} (i : Fin N) : Site :=
  if i.val < k then D else 1

private noncomputable def stringOp (D : Site) (N k : ℕ) : Op (Fin 3) (Fin N) :=
  Op.tensor (factor D k)

variable {N m k : ℕ} {D : Site}

private theorem embed_tensor (e : Fin m ↪ Fin N) (v : Fin m → Site) :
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

private theorem string_mem (bc : Boundary) (h : k ≤ N) (hN : 0 < N) :
    stringOp D N k ∈ Chain.rangeLE (Fin 3) bc N k := by
  let j : Fin N := ⟨0, hN⟩
  let e := Chain.shift j h
  have val (i : Fin k) : (e i).val = i.val := by
    simp [e, j, Nat.mod_eq_of_lt (i.isLt.trans_le h)]
  have eq : factor D k = Function.extend e (fun _ => D) (fun _ => 1) := by
    funext i
    by_cases hi : i.val < k
    · let a : Fin k := ⟨i.val, hi⟩
      have he : e a = i := Fin.ext (val a)
      rw [← he, e.injective.extend_apply]
      simp [factor, val, a.isLt]
    · have off : i ∉ Set.range e := by
        rintro ⟨a, rfl⟩
        exact hi ((val a).symm ▸ a.isLt)
      rw [Function.extend_apply' _ _ _ off]
      simp [factor, hi]
  rw [stringOp, eq, ← embed_tensor]
  have start : j ∈ bc.starts N k := by
    cases bc
    · exact Finset.mem_univ _
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [j] using h⟩
  exact Chain.embed_shift_mem_rangeLE h le_rfl start _

/-- Every allowed window is also a periodic window, so a lower bound on
the ring remains valid when the closing bond is removed. -/
private theorem range_le_periodic (bc : Boundary) :
    Chain.rangeLE (Fin 3) bc N k ≤ Chain.rangeLE (Fin 3) .periodic N k := by
  apply Submodule.span_mono
  rintro Q (hQ | ⟨m, h, hk, j, -, A, rfl⟩)
  · exact Or.inl hQ
  · exact Or.inr ⟨m, h, hk, j, Finset.mem_univ j, A, rfl⟩

private theorem string_exact (hd : nonscalar D) (hk : 0 < k) (h : k ≤ N) :
    stringOp D N k ∉ Chain.rangeLE (Fin 3) .periodic N (k - 1) := by
  classical
  let b := siteBasis (by decide : 0 < 3)
  let u : Letter 3 := .inl ()
  have hu : b u = 1 := siteBasis_unit _
  obtain ⟨a, ha, nz⟩ : ∃ a, a ≠ u ∧ b.repr D a ≠ 0 := by
    by_contra! vanish
    apply hd (b.repr D u)
    rw [← hu]
    apply b.repr.injective
    ext i
    by_cases hi : i = u
    · subst i
      simp
    · simp [vanish i hi, hi]
  let w : Fin N → Letter 3 := fun i => if i.val < k then a else u
  have active (i : Fin k) : w (i.castLE h) ≠ u := by
    simp [w, i.isLt, ha]
  have outside : ¬ Within u w (k - 1) := by
    rintro (allId | ⟨j, fit⟩)
    · exact active ⟨0, hk⟩ (allId _)
    have fit' (i : Fin k) : ∃ t : Fin (k - 1), i.castLE h = Chain.offset j t.val := by
      obtain ⟨t, ht, eq⟩ := fit _ (active i)
      exact ⟨⟨t, ht⟩, eq⟩
    choose f hf using fit'
    have inj : Function.Injective f := by
      intro i l eq
      have same : i.castLE h = l.castLE h := by rw [hf i, eq, ← hf l]
      exact Fin.ext (congrArg (fun x : Fin N => x.val) same)
    have := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at this
    omega
  intro low
  have zero := (mem_range_iff b hu _ _).mp low w outside
  rw [stringOp, coeff_tensor] at zero
  apply (Finset.prod_ne_zero_iff.mpr ?_) zero
  intro i _
  by_cases hi : i.val < k
  · simpa only [factor, w, ite_eq_left hi] using nz
  · simp only [factor, w, ite_eq_right hi]
    rw [← hu]
    simp

private theorem tensor_commute (v : Fin N → Site) (hv : ∀ i, Commute (v i) D) :
    Commute (Op.tensor v) (stringOp D N k) := by
  rw [Commute, SemiconjBy, stringOp, Op.tensor_mul, Op.tensor_mul]
  congr 1
  funext i
  by_cases hi : i.val < k
  · simpa only [factor, ite_eq_left hi] using (hv i).eq
  · simp [factor, hi]

private theorem pair_commute (S : Site) (hs : Commute S D) (e : Fin 2 ↪ Fin N) :
    Commute (Op.embed e (Op.tensor ![S, S])) (stringOp D N k) := by
  rw [embed_tensor]
  apply tensor_commute
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    rw [e.injective.extend_apply]
    fin_cases j <;> exact hs
  · rw [Function.extend_apply' _ _ _ hi]
    exact Commute.one_left _

private theorem conserved (bc : Boundary) (p : Parameters) (hv : Commute (potential p) D)
    (hb : ∀ e : Fin 2 ↪ Fin N, Commute (Op.embed e (bondDensity p)) (stringOp D N k)) :
    Commute (hamiltonian bc p N) (stringOp D N k) := by
  unfold hamiltonian
  apply Commute.add_left
  · split
    · exact Commute.sum_left _ _ _ fun _ _ => hb _
    · exact Commute.zero_left _
  · apply Commute.sum_left
    intro j _
    apply tensor_commute
    intro i
    by_cases hi : i = j
    · subst i
      simpa only [Function.update_self] using hv
    · rw [Function.update_of_ne hi]
      exact Commute.one_left _

private theorem applicable (bc : Boundary) (p : Parameters) : Applicable (family bc p) :=
  ⟨show 2 ≤ 3 by decide, fun m => ⟨max (minimumSize bc) m, le_max_left (minimumSize bc) m, le_max_right (minimumSize bc) m⟩,
    fun N _ => hamiltonian_isHermitian bc p N,
    2, 0, fun N _ _ => hamiltonian_mem_rangeLE bc p N⟩

private theorem hierarchy (bc : Boundary) (p : Parameters) (hD : D.IsHermitian) (hd : nonscalar D)
    (comm : ∀ N k, Commute (hamiltonian bc p N) (stringOp D N k)) :
    Satisfies (family bc p) := by
  classical
  have bound : EventualRangeBound (family bc p) 2 :=
    ⟨0, fun N _ _ => hamiltonian_mem_rangeLE bc p N⟩
  have ex := (applicable bc p).2.2.2
  have le := Nat.find_min' ex bound
  refine ⟨Nat.find ex, ⟨Nat.find_spec ex, fun _ h => Nat.find_min ex h⟩,
    fun a => a + 2, fun a => 2 * (a + 2), show Nat.find ex < 3 by omega,
    fun a _ => ⟨Nat.add_lt_add_right (Nat.lt_succ_self a) 2, le_rfl⟩, fun N _ => ?_⟩
  refine ⟨fun a => stringOp D N (a.val + 2), fun a => ?_, fun a b => ?_⟩
  · have reached : 2 * (a.val + 2) ≤ N := a.property.2
    have fits : a.val + 2 ≤ N := by omega
    refine ⟨?_, ⟨string_mem bc fits (by omega), comm N _⟩,
      fun low => string_exact hd (show 0 < a.val + 2 by omega) fits (range_le_periodic bc low)⟩
    change (stringOp D N (a.val + 2)).IsHermitian
    rw [Matrix.IsHermitian, stringOp, Op.tensor_conjTranspose]
    congr 1
    funext i
    unfold factor
    split <;> simp [hD.eq]
  · apply tensor_commute
    intro i
    unfold factor
    split
    · exact Commute.refl _
    · exact Commute.one_left _

private theorem potential_hermitian (p : Parameters) : (potential p).IsHermitian := by
  rw [Matrix.IsHermitian, potential, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Matrix.conjTranspose_smul, (generator_isHermitian i).eq,
      Complex.star_def, Complex.conj_ofReal]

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

private noncomputable def sector : Site := Matrix.diagonal ![1, 0, 0]

private theorem sector_hermitian : sector.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sector]

private theorem sector_idempotent : sector * sector = sector := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sector]

private theorem sector_nonzero : sector ≠ 0 := by
  intro eq
  have := congrArg (fun M : Site => M 0 0) eq
  simp [sector] at this

private theorem sector_ne_one : sector ≠ 1 := by
  intro eq
  have := congrArg (fun M : Site => M 1 1) eq
  simp [sector] at this

private theorem nonscalar_projector {P : Site} (idem : P * P = P) (nz : P ≠ 0) (ne : P ≠ 1) :
    nonscalar P := by
  intro c eq
  rw [eq, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul] at idem
  have hc := congrArg (fun M : Site => M 0 0) idem
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hc
  rcases mul_eq_zero.mp (show c * (c - 1) = 0 by rw [mul_sub, hc, mul_one, sub_self]) with h | h
  · exact nz (by rw [eq, h, zero_smul])
  · exact ne (by rw [eq, sub_eq_zero.mp h, one_smul])

/-- A nontrivial conserved sector for exchange along the z axis and zero potential. -/
private theorem sector_example : ∃ p, rankOneCommonProjector p := by
  let n : Fin 8 → ℝ := fun a => if a = 2 then 1 else 0
  let p : Parameters := ⟨Matrix.of (fun a b => 1 * n a * n b), 0⟩
  refine ⟨p, 1, n, one_ne_zero, ?_, ?_, fun _ _ => rfl,
    sector, sector_hermitian, sector_idempotent, sector_nonzero, sector_ne_one, ?_, ?_⟩
  · intro a ha
    simp [n, show a ≠ 2 by omega]
  · simp [n, ite_pow]
  · have ax : axis n = Spin.sz 2 := by
      suffices axis n = generator 2 from this
      rw [axis, Finset.sum_eq_single 2]
      · simp [n]
      · intro a _ ha
        simp [n, ha]
      · simp
    rw [ax, Commute, SemiconjBy, sector, Spin.sz, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    simp [mul_comm]
  · simp [potential, p]

/-- The potential itself supplies a local observable unless it is scalar.
For a scalar potential a fixed one-dimensional sector suffices. -/
public theorem hierarchyFreeSpins (bc : Boundary) :
    Claim (⟨Parameters, family bc⟩ : Model (ChainFamily bc))
      (LocalConservedQuantityHierarchy.criterion bc) freeSpins := by
  refine ⟨⟨⟨0, 0⟩, rfl⟩, fun p _ => applicable bc p, fun p hp => ?_⟩
  obtain ⟨D, herm, ns, comm⟩ :
      ∃ D : Site, D.IsHermitian ∧ nonscalar D ∧ Commute (potential p) D := by
    by_cases h : nonscalar (potential p)
    · exact ⟨_, potential_hermitian p, h, Commute.refl _⟩
    · unfold nonscalar at h
      push Not at h
      obtain ⟨c, hc⟩ := h
      exact ⟨sector, sector_hermitian,
        nonscalar_projector sector_idempotent sector_nonzero sector_ne_one,
        hc.symm ▸ (Commute.one_left sector).smul_left c⟩
  have zero : bondDensity p = 0 := by simp [bondDensity, show p.K = 0 from hp]
  refine hierarchy bc p herm ns fun N k => conserved bc p comm fun e => ?_
  rw [zero, Op.embed_zero]
  exact Commute.zero_left _

/-- The common projector commutes sitewise with the interaction and the potential. -/
public theorem hierarchyRankOneCommonProjector (bc : Boundary) :
    Claim (⟨Parameters, family bc⟩ : Model (ChainFamily bc))
      (LocalConservedQuantityHierarchy.criterion bc) rankOneCommonProjector := by
  refine ⟨sector_example, fun p _ => applicable bc p, fun p hp => ?_⟩
  obtain ⟨c, n, -, -, -, eq, P, herm, idem, nz, ne, ax, pot⟩ := hp
  refine hierarchy bc p herm (nonscalar_projector idem nz ne) fun N k =>
    conserved bc p pot.symm fun e => ?_
  rw [bond_eq p c n eq, Op.embed_smul]
  exact (pair_commute _ ax.symm e).smul_left _

public theorem periodicFreeSpins :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.freeSpins :=
  hierarchyFreeSpins .periodic

public theorem periodicRankOneCommonProjector :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.rankOneCommonProjector :=
  hierarchyRankOneCommonProjector .periodic

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
