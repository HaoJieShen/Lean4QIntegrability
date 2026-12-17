module

public import Lean4QIntegrability.Core.Catalog.Relation
public import Lean4QIntegrability.Criteria.NoHigherLocalCharges.Basic
public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenChiralRankOneInPlaneField
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.EndpointShape
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Mathlib.Tactic.LinearCombination

/-! The exceptional boundary charge described in PR #234, in the right-axis frame.
The last Z is conserved for `H = ∑ (c Z + d X)ⱼ Zⱼ₊₁ + t ∑ Zⱼ`. In its `δ` sector
the longitudinal field on the penultimate spin is `t + δ c`. The commutator below
keeps both sectors on the full chain. The witness concerns the resonant parameters
only. Together with the hierarchy obstruction of #234 it rules out extending
the periodic two-criterion cover to `openFree`. -/

@[expose] public noncomputable section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ConditionalBoundary

open Lean4QIntegrability.SpinHalfNearestNeighbor
open RankOnePeriodic (canonical)
open Chain (offset shift)

variable {N : ℕ}

abbrev block (a b e : Pauli) := PauliWord.matrix (![a, b, e] : PauliWord 3)

/-- Twice the last-spin projector times `c Z` on the penultimate spin plus
`δ d ZX` on its left bond. No normalization of `(c,d)` is needed. -/
def tail (c d δ : ℝ) : Op (Fin 2) (Fin 3) :=
  (c : ℂ) • block .I .Z .I + ((δ * c : ℝ) : ℂ) • block .I .Z .Z +
  ((δ * d : ℝ) : ℂ) • block .Z .X .I + (d : ℂ) • block .Z .X .Z

private def active (c d t : ℝ) : Op (Fin 2) (Fin 3) :=
  ((d : ℂ) • block .X .Z .I + (c : ℂ) • block .Z .Z .I) +
  ((d : ℂ) • block .I .X .Z + (c : ℂ) • block .I .Z .Z) +
  (t : ℂ) • block .I .Z .I

private lemma combine_three (a b e x y z : Pauli) :
    PauliWord.combine ![a,b,e] ![x,y,z] = ![a.combine x,b.combine y,e.combine z] := by
  funext i
  fin_cases i <;> rfl

private lemma local_defect (c d t δ : ℝ) :
    active c d t * tail c d δ - tail c d δ * active c d t =
      (2 * Complex.I * d * (δ * t + c : ℂ)) • block .Z .Y .I +
      (2 * Complex.I * d * (t + δ * c : ℂ)) • block .Z .Y .Z := by
  simp only [active, tail, block, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    PauliWord.matrix_mul, combine_three, PauliWord.phase, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pauli.phase, Pauli.combine]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

private lemma embed_word {m : ℕ} (hm : m ≤ N) (j : Fin N) (v : PauliWord m) :
    Op.embed (shift j hm) v.matrix = (placed j v).matrix :=
  PauliWord.embed_matrix _ _ _ (placed_at j v hm)
    fun i hi => placed_miss j v i fun a e => hi ⟨a, e.symm⟩

private lemma site_word (j : Fin N) :
    Op.site Pauli.Z.matrix j = (placed j (![.Z] : PauliWord 1)).matrix := by
  apply congrArg Op.tensor
  funext i
  by_cases h : i = j
  · subst i
    simpa using congrArg Pauli.matrix (placed_at j (![.Z] : PauliWord 1) j.pos 0).symm
  · have miss := placed_miss j (![.Z] : PauliWord 1) i (fun a => by fin_cases a; simpa using h)
    simp [Function.update_of_ne h, miss, Pauli.matrix]

/-- The only possible overlap with earlier bonds is a shared Z on the first tail site. -/
private lemma passive (h : 3 ≤ N) (j : Fin N) (c d δ : ℝ) (u : PauliWord N)
    (ha : u j = .I ∨ u j = .Z) (hb : u (offset j 1) = .I)
    (he : u (offset j 2) = .I ∨ u (offset j 2) = .Z) :
    Commute u.matrix (Op.embed (shift j h) (tail c d δ)) := by
  have aux (v : PauliWord 3) (hv : (v 0 = .I ∨ v 0 = .Z) ∧ (v 2 = .I ∨ v 2 = .Z)) :
      Commute u.matrix (placed j v).matrix := by
    have symm (a b : Pauli) : a.combine b = b.combine a := by cases a <;> cases b <;> rfl
    have phase : u.phase (placed j v) = (placed j v).phase u := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hit : ∃ a : Fin 3, i = offset j a.val
      · obtain ⟨a, rfl⟩ := hit
        rw [placed_at j v h]
        rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
        · simp only [Fin.val_zero, Chain.offset_zero]
          rcases ha with ha | ha <;> rcases hv.1 with hv | hv <;> rw [ha, hv] <;> rfl
        · rw [show (1 : Fin 3).val = 1 from rfl, hb]; cases v 1 <;> rfl
        · rw [show (2 : Fin 3).val = 2 from rfl]
          rcases he with he | he <;> rcases hv.2 with hv | hv <;> rw [he, hv] <;> rfl
      · rw [placed_miss j v i (not_exists.mp hit)]
        cases u i <;> rfl
    rw [Commute, SemiconjBy, PauliWord.matrix_mul, PauliWord.matrix_mul, phase,
      show u.combine (placed j v) = (placed j v).combine u from funext fun _ => symm _ _]
  simp only [tail, block, Op.embed_add, Op.embed_smul, embed_word]
  repeat' apply Commute.add_right
  all_goals apply Commute.smul_right; apply aux; decide

private def bracket (Q : Op (Fin 2) (Fin N)) :
    Op (Fin 2) (Fin N) →ₗ[ℂ] Op (Fin 2) (Fin N) where
  toFun A := A * Q - Q * A
  map_add' _ _ := by simp [add_mul, mul_add, add_sub_add_comm]
  map_smul' _ _ := by simp [smul_sub]

private lemma restrict_to_tail (h : 3 ≤ N) (j : Fin N) (endAt : j.val + 3 = N)
    (c d t δ : ℝ) :
    bracket (Op.embed (shift j h) (tail c d δ))
        (hamiltonian .openFree (canonical c d 0 t 0) N) =
      bracket (Op.embed (shift j h) (tail c d δ)) (Op.embed (shift j h) (active c d t)) := by
  let b := offset j 1
  have bval : b.val = j.val + 1 := Nat.mod_eq_of_lt (by omega)
  have eval : (offset j 2).val = j.val + 2 := Nat.mod_eq_of_lt (by omega)
  have jb : j ≠ b := by omega
  have h₂ : 2 ≤ N := by omega
  let F := bracket (Op.embed (shift j h) (tail c d δ))
  let bond := fun i => Op.embed (shift i h₂) (bondDensity (canonical c d 0 t 0))
  have expand (i : Fin N) : bond i =
      (d : ℂ) • (placed i (![.X,.Z] : PauliWord 2)).matrix +
      (c : ℂ) • (placed i (![.Z,.Z] : PauliWord 2)).matrix := by
    have e : bondDensity (canonical c d 0 t 0) =
        (d : ℂ) • PauliWord.matrix (![.X,.Z] : PauliWord 2) +
        (c : ℂ) • PauliWord.matrix (![.Z,.Z] : PauliWord 2) := by
      simp [bondDensity, canonical, axis, Fin.sum_univ_three, PauliWord.matrix]
    simp only [bond, e, Op.embed_add, Op.embed_smul, embed_word]
  have bonds : F (∑ i ∈ Boundary.openFree.starts N 2, bond i) = F (bond j + bond b) := by
    rw [map_sum, map_add, ← Finset.sum_pair jb (f := fun i => F (bond i))]
    symm
    have sub : ({j, b} : Finset (Fin N)) ⊆ Boundary.openFree.starts N 2 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [Boundary.starts] <;> omega
    refine Finset.sum_subset sub ?_
    intro i hi outside
    simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at outside
    have hij : i.val < j.val := by omega
    have pass (a : Pauli) :
        Commute (placed i (![a,.Z] : PauliWord 2)).matrix (Op.embed (shift j h) (tail c d δ)) := by
      apply passive
      · rw [placed_on_interval i _ hi]
        split
        · right
          rw [show (⟨j.val - i.val, by omega⟩ : Fin 2) = 1 from Fin.ext (by dsimp; omega)]
          rfl
        · exact Or.inl rfl
      · rw [placed_on_interval i _ hi, dite_eq_right (by change ¬(i.val ≤ b.val ∧ b.val < _); omega)]
      · left; rw [placed_on_interval i _ hi, dite_eq_right (by omega)]
    rw [expand]
    exact sub_eq_zero.mpr (((pass .X).smul_left _).add_left ((pass .Z).smul_left _)).eq
  have field : F (∑ i : Fin N, Op.site Pauli.Z.matrix i) = F (Op.site Pauli.Z.matrix b) := by
    rw [map_sum, Finset.sum_eq_single b]
    · intro i _ hi
      rw [site_word]
      have value (k : Fin N) : placed i (![.Z] : PauliWord 1) k = if k = i then .Z else .I := by
        by_cases eq : k = i
        · subst k
          simpa using placed_at i (![.Z] : PauliWord 1) i.pos 0
        · rw [ite_eq_right eq, placed_miss _ _ _ (fun a => by fin_cases a; simpa using eq)]
      have diag (k : Fin N) :
          placed i (![.Z] : PauliWord 1) k = .I ∨ placed i (![.Z] : PauliWord 1) k = .Z := by
        rw [value]; split <;> simp
      exact sub_eq_zero.mpr (passive h j c d δ _ (diag _)
        (by rw [value, ite_eq_right (Ne.symm hi)]) (diag _)).eq
    · simp
  have left (a : Pauli) :
      placed j (![a,.Z] : PauliWord 2) = placed j (![a,.Z,.I] : PauliWord 3) := by
    simpa using (placed_nested j (0 : Fin 3) (![a,.Z] : PauliWord 2) (by decide) h).symm.trans
      (congrArg (placed j) (show placed (0 : Fin 3) (![a,.Z] : PauliWord 2) = ![a,.Z,.I] by
        funext i; fin_cases i <;> rfl))
  have right (a : Pauli) :
      placed b (![a,.Z] : PauliWord 2) = placed j (![.I,a,.Z] : PauliWord 3) := by
    rw [show b = offset j (1 : Fin 3).val from rfl, ← placed_nested j (1 : Fin 3) _ (by decide) h]
    congr 1; funext i; fin_cases i <;> rfl
  have center : placed b (![.Z] : PauliWord 1) = placed j (![.I,.Z,.I] : PauliWord 3) := by
    rw [show b = offset j (1 : Fin 3).val from rfl, ← placed_nested j (1 : Fin 3) _ (by decide) h]
    congr 1; funext i; fin_cases i <;> rfl
  have splitH : hamiltonian .openFree (canonical c d 0 t 0) N =
      (∑ i ∈ Boundary.openFree.starts N 2, bond i) + (t : ℂ) • ∑ i : Fin N, Op.site Pauli.Z.matrix i := by
    simp [hamiltonian, h₂, Chain.translationSum, bond, canonical, axis, Fin.sum_univ_three]
  change F _ = F _
  rw [splitH, map_add, map_smul, bonds, field, ← map_smul, ← map_add]
  simp only [active, block, Op.embed_add, Op.embed_smul, embed_word, expand, site_word, left, right, center]

/-- Place the conditional observable on the last three spins, without projecting the chain. -/
def charge (h : 3 ≤ N) (c d δ : ℝ) : Op (Fin 2) (Fin N) :=
  Op.embed (shift ⟨N - 3, by omega⟩ h) (tail c d δ)

theorem charge_isHermitian (h : 3 ≤ N) (c d δ : ℝ) : (charge h c d δ).IsHermitian := by
  simp only [charge, Matrix.IsHermitian, Op.embed_conjTranspose, tail, block,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    PauliWord.matrix, (PauliString.toOp_isHermitian _).eq]

/-- The two coefficients describe the defect even away from the resonance. -/
theorem charge_defect (h : 3 ≤ N) (c d t δ : ℝ) :
    let H := hamiltonian .openFree (canonical c d 0 t 0) N
    let Q := charge h c d δ
    H * Q - Q * H = Op.embed (shift ⟨N - 3, by omega⟩ h)
      ((2 * Complex.I * d * (δ * t + c : ℂ)) • block .Z .Y .I +
       (2 * Complex.I * d * (t + δ * c : ℂ)) • block .Z .Y .Z) := by
  dsimp only
  rw [← local_defect, Op.embed_sub, Op.embed_mul, Op.embed_mul]
  exact restrict_to_tail h ⟨N - 3, by omega⟩ (by dsimp; omega) c d t δ

private lemma placed_eq (h : 3 ≤ N) (j : Fin N) (u v : PauliWord 3) :
    placed j u = placed j v ↔ u = v := by
  refine ⟨fun eq => funext fun a => ?_, congrArg (placed j)⟩
  simpa only [placed_at j _ h] using congrFun eq (offset j a.val)

/-- Exactly when the effective longitudinal field vanishes, this particular
observable is conserved. This does not exclude other charges off resonance. -/
theorem charge_commute_iff (h : 3 ≤ N) (c d t δ : ℝ) (hd : d ≠ 0) (sign : δ ^ 2 = 1) :
    Commute (hamiltonian .openFree (canonical c d 0 t 0) N) (charge h c d δ) ↔ t + δ * c = 0 := by
  rw [Commute, SemiconjBy, ← sub_eq_zero, charge_defect h c d t δ]
  constructor
  · intro eq
    let j : Fin N := ⟨N - 3, by omega⟩
    have probe := congrArg (placed j (![.Z,.Y,.Z] : PauliWord 3)).coeff eq
    have ne : (![.Z,.Y,.Z] : PauliWord 3) ≠ ![.Z,.Y,.I] := by decide
    simp only [Op.embed_add, Op.embed_smul, block, embed_word, PauliWord.coeff_add,
      PauliWord.coeff_smul, PauliWord.coeff_matrix, PauliWord.coeff_zero, j, placed_eq h,
      ite_eq_right ne, ↓reduceIte, mul_zero, zero_add, mul_one] at probe
    have nz : 2 * Complex.I * (d : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hd)
    exact Complex.ofReal_eq_zero.mp (by
      rw [Complex.ofReal_add, Complex.ofReal_mul]
      exact (mul_eq_zero.mp probe).resolve_left nz)
  · intro ht
    have hδ : δ * t + c = 0 := by linear_combination δ * ht - c * sign
    have a := congrArg Complex.ofReal hδ
    have b := congrArg Complex.ofReal ht
    push_cast at a b
    simp [a, b]

/-- The strict three-site coordinate is independent of the sector. -/
theorem charge_coeff (h : 3 ≤ N) (c d δ : ℝ) :
    (placed (⟨N - 3, by omega⟩ : Fin N) (![.Z,.X,.Z] : PauliWord 3)).coeff (charge h c d δ) = d := by
  have a : (![.Z,.X,.Z] : PauliWord 3) ≠ ![.I,.Z,.I] := by decide
  have b : (![.Z,.X,.Z] : PauliWord 3) ≠ ![.I,.Z,.Z] := by decide
  have e : (![.Z,.X,.Z] : PauliWord 3) ≠ ![.Z,.X,.I] := by decide
  simp [charge, tail, block, Op.embed_add, Op.embed_smul, embed_word, placed_eq h, a, b, e]

theorem charge_range (h : 3 ≤ N) (c d δ : ℝ) (hd : d ≠ 0) :
    charge h c d δ ∈ Chain.rangeLE (Fin 2) .openFree N 3 ∧
    charge h c d δ ∉ Chain.rangeLE (Fin 2) .openFree N 2 := by
  let j : Fin N := ⟨N - 3, by omega⟩
  have start : j ∈ Boundary.openFree.starts N 3 := by simp [Boundary.starts, j]; omega
  refine ⟨Chain.embed_shift_mem_rangeLE h le_rfl start _, fun small => ?_⟩
  let w : PauliWord 3 := ![.Z,.X,.Z]
  have full (a : Fin 3) : placed j w (offset j a.val) ≠ .I := by
    rw [placed_at j w h]; fin_cases a <;> decide
  have large : ¬ (placed j w).Within 2 := by
    rintro (empty | ⟨i, cover⟩)
    · exact full 0 (empty _)
    have two (a : Fin 3) : offset j a.val = i ∨ offset j a.val = offset i 1 := by
      obtain ⟨r, hr, eq⟩ := cover _ (full a)
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> simp [eq]
    have val (a : Fin 3) : (offset j a.val).val = j.val + a.val := by
      apply Nat.mod_eq_of_lt; dsimp [j]; omega
    have pair (a : Fin 3) : j.val + a.val = i.val ∨ j.val + a.val = (offset i 1).val := by
      rw [← val]; exact (two a).imp (congrArg Fin.val) (congrArg Fin.val)
    have := pair 0
    have := pair 1
    have := pair 2
    omega
  exact Complex.ofReal_ne_zero.mpr hd
    ((charge_coeff h c d δ).symm.trans (PauliWord.coeff_eq_zero_of_not_within small _ large))

/-- A parameter-level counterexample on the resonant slice of the open chain. -/
theorem not_noHigherLocalCharges (c d t δ : ℝ) (hd : d ≠ 0) (sign : δ ^ 2 = 1)
    (resonance : t + δ * c = 0) :
    ¬ Lean4QIntegrability.NoHigherLocalCharges.Satisfies
      (family .openFree (canonical c d 0 t 0)) := by
  rintro ⟨r, hr, absence⟩
  have le : r ≤ 2 := hr.2 ⟨0, fun N _ _ => hamiltonian_mem_rangeLE _ _ N⟩
  obtain ⟨B, bound⟩ := absence 3 (by omega)
  have h : 3 ≤ B + 3 := by omega
  obtain ⟨locality, strict⟩ := charge_range h c d δ hd
  exact strict (Chain.rangeLE_mono le (bound (B + 3) (show 1 ≤ B + 3 by omega) (by omega)
    (charge h c d δ) ⟨locality, (charge_commute_iff h c d t δ hd sign).mpr resonance⟩))

/-- At `c = d = t = 1` the `δ = -1` sector supplies a strict range-three
charge, but there is no hierarchy. Thus the periodic cover needs its boundary
hypothesis even for uniform couplings and free ends. -/
theorem not_covers_openFree :
    ¬ Criterion.Covers [Lean4QIntegrability.LocalConservedQuantityHierarchy.openFree,
      Lean4QIntegrability.NoHigherLocalCharges.openFree]
      (Model.range openFree Lean4QIntegrability.SpinHalfNearestNeighbor.all) := by
  let p := canonical 1 1 0 1 0
  have hp : chiralRankOneInPlaneField p := by
    refine ⟨?_, ?_, Or.inl ?_⟩
    · intro eq
      have e := congrFun (congrFun eq 0) 2
      norm_num [p, canonical, Matrix.transpose_apply] at e
    · have outer : p.J = Matrix.vecMulVec ![1,0,1] ![0,0,1] := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [p, canonical, Matrix.vecMulVec]
      have le : p.J.rank ≤ 1 := outer ▸ Matrix.rank_vecMulVec_le _ _
      have pos : 0 < p.J.rank := rank_pos_iff_entry.mpr ⟨0, 2, by norm_num [p, canonical]⟩
      omega
    · intro eq
      have e := congrFun eq 0
      norm_num [p, canonical, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e
  intro cover
  obtain ⟨C, mem, _, pass⟩ := cover.covered _ ⟨p, trivial, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact LocalConservedQuantityHierarchy.openChiralRankOneInPlaneField.satisfies p hp pass
  · exact not_noHigherLocalCharges 1 1 1 (-1) one_ne_zero (by norm_num) (by norm_num) pass

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ConditionalBoundary
