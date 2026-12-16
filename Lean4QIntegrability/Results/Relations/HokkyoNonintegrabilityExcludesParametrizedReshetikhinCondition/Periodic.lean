module

public import Lean4QIntegrability.Tasks.Relations.HokkyoNonintegrabilityExcludesParametrizedReshetikhinCondition
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.FiniteReduction
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Rotation
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge

/-! On periodic chains the parametrized Reshetikhin identity at the base point makes the
adjacent-bond commutator sum, corrected by the derivative of the density, a conserved
operator of range at most three. Hokkyo's test then lowers its range to two, while an
injective strict interaction keeps the adjacent-bond commutator sum at exact range three. -/

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityExcludesParametrizedReshetikhinCondition

open Chain (shift)
open ReshetikhinCondition (leftBond rightBond IsBondDensity)
open HokkyoNonintegrability (IsStrictPart InjectiveInteraction)
open Results.XXZ.NoHigherLocalCharges.ZeroField
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Highest PhysicalStrings FiniteReduction
open Subwindow (within)
open Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse (embed_eq_self)
attribute [local instance] LieRing.ofAssociativeRing

variable {d N : ℕ}

private theorem embed_within_left (A : Op (Fin d) (Fin 2)) (fits : 0 + 2 ≤ 3) :
    Op.embed (within 0 fits) A = leftBond A := by
  rw [leftBond]
  congr 1
  ext a
  fin_cases a <;> rfl

private theorem embed_within_right (A : Op (Fin d) (Fin 2)) (fits : 1 + 2 ≤ 3) :
    Op.embed (within 1 fits) A = rightBond A := by
  rw [rightBond]
  congr 1
  ext a
  fin_cases a <;> rfl

/-- The two-bond string of the range reduction is the ordered three-site commutator. -/
private theorem string_one (h : Op (Fin d) (Fin 2)) :
    string h 1 = ⁅leftBond h, rightBond h⁆ := by
  rw [string, NestedBonds.chain, NestedBonds.chain, bond, bond, dite_eq_left (by decide),
    dite_eq_left (by decide), embed_within_left, embed_within_right]

private theorem translationSum_add {m : ℕ} (fits : m ≤ N) (A C : Op (Fin d) (Fin m)) :
    Chain.translationSum .periodic fits (A + C) =
      Chain.translationSum .periodic fits A + Chain.translationSum .periodic fits C := by
  simp only [Chain.translationSum, Op.embed_add, Finset.sum_add_distrib]

/-- The commutator of the bond sum of `h` with the bond sum of any two-site operator. -/
private theorem lie_bondSum (room : 3 ≤ N) (h D : Op (Fin d) (Fin 2)) :
    ⁅Chain.translationSum .periodic (by omega : 2 ≤ N) h,
      Chain.translationSum .periodic (by omega : 2 ≤ N) D⁆ =
      Chain.translationSum .periodic room
        (⁅leftBond h, leftBond D⁆ + ⁅leftBond h, rightBond D⁆ + ⁅rightBond h, leftBond D⁆) := by
  have two : 2 ≤ N := by omega
  have left : growLeft (n := 1) h D = ⁅leftBond h, rightBond D⁆ := by
    rw [growLeft, embed_within_left, embed_within_right]
  have right : growRight (n := 1) h D = ⁅leftBond D, rightBond h⁆ := by
    rw [growRight, embed_within_left, embed_within_right]
  have inner : internalBracket (n := 1) h D = ⁅h, D⁆ := by
    rw [internalBracket, Fin.sum_univ_one]
    congr 1
    exact embed_eq_self _ (fun j => Fin.ext (by change 0 + j.val = j.val; omega)) h
  have key := hamiltonian_lie_assemble (n := 1) room h (fun _ => D)
  simp only [left, right, inner] at key
  have bondPart : Chain.translationSum .periodic two ⁅h, D⁆ =
      Chain.translationSum .periodic room ⁅leftBond h, leftBond D⁆ := by
    simp only [Chain.translationSum, Boundary.starts, embed_lie, embed_leftBond two room]
  have total :
      ⁅leftBond h, leftBond D⁆ + ⁅leftBond h, rightBond D⁆ + ⁅rightBond h, leftBond D⁆ =
        (⁅leftBond h, rightBond D⁆ - ⁅leftBond D, rightBond h⁆) + ⁅leftBond h, leftBond D⁆ := by
    rw [← lie_skew (leftBond D) (rightBond h)]
    abel
  rw [total, translationSum_add, ← bondPart]
  exact key

/-- The base-point identity makes the corrected adjacent-bond charge commute with the
bond sum on every ring of at least four sites. -/
private theorem lie_charge (room : 4 ≤ N) {h dh K : Op (Fin d) (Fin 2)}
    (identity : ParametrizedReshetikhinCondition.LocalIdentity h dh K) :
    ⁅Chain.translationSum .periodic (by omega : 2 ≤ N) h,
      Chain.translationSum .periodic (by omega : 3 ≤ N) ⁅leftBond h, rightBond h⁆ +
        Chain.translationSum .periodic (by omega : 2 ≤ N) (Complex.I • dh)⁆ = 0 := by
  have two : 2 ≤ N := by omega
  have three : 3 ≤ N := by omega
  have leftSmul : leftBond (Complex.I • dh) = Complex.I • leftBond dh := Op.embed_smul _ _ _
  have rightSmul : rightBond (Complex.I • dh) = Complex.I • rightBond dh := Op.embed_smul _ _ _
  rw [lie_add, lie_translationSum_lie_bonds room, lie_bondSum three, ← translationSum_add,
    leftSmul, rightSmul, lie_smul, lie_smul, lie_smul, ← smul_add, ← smul_add]
  unfold ParametrizedReshetikhinCondition.LocalIdentity at identity
  rw [identity]
  simp only [Chain.translationSum, Boundary.starts, Op.embed_sub, embed_leftBond two three,
    embed_rightBond two three, Finset.sum_sub_distrib, ← next_apply]
  rw [Equiv.sum_comp (XXZ.NoHigherLocalCharges.ZeroField.next N)
    (fun j => Op.embed (shift j two) K), sub_self]

/-- Two bond densities of the same family differ by a one-local term on the bond, so they
share their strict parts. -/
private theorem strict_of_density {H : ChainFamily .periodic}
    (unbounded : ∀ m : ℕ, ∃ N ∈ H.sizes, m ≤ N) (hd : 0 < H.dim)
    {h h₀ u : Op (Fin H.dim) (Fin 2)} (density : IsBondDensity H h)
    (density₀ : IsBondDensity H h₀) (strict : IsStrictPart h u) : IsStrictPart h₀ u := by
  obtain ⟨N, hN, large⟩ := unbounded 3
  have two : 2 ≤ N := by omega
  refine ⟨?_, strict.2⟩
  have diff : h₀ - h ∈ Chain.rangeLE (Fin H.dim) .periodic 2 1 := by
    by_contra bond
    apply periodic_bond_sum_not_range_one hd bond large
    have zero : Chain.translationSum .periodic two (h₀ - h) = 0 := by
      have e₀ := density₀.2 N hN two
      have e := density.2 N hN two
      simp only [Chain.translationSum, Op.embed_sub, Finset.sum_sub_distrib] at e₀ e ⊢
      rw [e₀, e, sub_self]
    rw [zero]
    exact Submodule.zero_mem _
  have sum := Submodule.add_mem _ diff strict.1
  rwa [sub_add_sub_cancel] at sum

/-- With an injective strict interaction, the three-site commutator of adjacent bonds has
a nonzero coefficient table with traceless letters at both ends. -/
private theorem top_one_nonzero (hd : 0 < d) {h u : Op (Fin d) (Fin 2)}
    (strict : IsStrictPart h u) (inj : InjectiveInteraction u) (dim : 2 ≤ d) (room : 4 ≤ N) :
    top (N := N) h hd 1 ≠ 0 := by
  have base : top (N := N) h hd 0 ≠ 0 := by
    intro vanishes
    have low := (assemble_lower hd (n := 0) (by omega : 2 * (0 + 2) ≤ N)
      (fun _ => string h 0)).mpr vanishes
    change charge h 0 _ ∈ _ at low
    rw [← hamiltonian_charge] at low
    exact periodic_bond_sum_not_range_one hd (density_not_range_one dim strict inj) (by omega) low
  intro zero
  rw [top_iterated h hd strict inj 1] at zero
  apply base
  apply physical_left_injective N hd strict inj 0
  rw [map_zero]
  exact zero

/-- On periodic chains, `HokkyoNonintegrability` and `ParametrizedReshetikhinCondition`
cannot both hold in their common scope. -/
public theorem periodic :
    Tasks.Relations.HokkyoNonintegrabilityExcludesParametrizedReshetikhinCondition.periodic := by
  rintro H - ⟨dim, unbounded, -, h, u, density, strict, inj, -⟩ - ⟨B, six, test⟩
    ⟨ε, positive, curve, -, -, density₀, identity⟩
  obtain ⟨K, atZero⟩ := identity 0 ⟨neg_lt_zero.mpr positive, positive⟩
  obtain ⟨N, hN, large⟩ := unbounded B
  have hd : 0 < H.dim := by omega
  have two : 2 ≤ N := by omega
  have three : 3 ≤ N := by omega
  have strict₀ := strict_of_density unbounded hd density density₀ strict
  have conserved := lie_charge (N := N) (by omega) atZero
  rw [density₀.2 N hN two] at conserved
  have rangeThree := Submodule.add_mem _
    (Chain.translationSum_mem_rangeLE (b := .periodic) three le_rfl
      ⁅leftBond (curve 0), rightBond (curve 0)⁆)
    (Chain.rangeLE_mono (by decide : 2 ≤ 3)
      (Chain.translationSum_mem_rangeLE (b := .periodic) two le_rfl (Complex.I • deriv curve 0)))
  have rangeTwo := test N hN large _ rangeThree (conserved ▸ Submodule.zero_mem _)
  have drop := (Submodule.add_mem_iff_left _
    (Chain.translationSum_mem_rangeLE (b := .periodic) two le_rfl _)).mp rangeTwo
  apply top_one_nonzero (N := N) hd strict₀ inj dim (by omega)
  apply (assemble_lower hd (n := 1) (by omega) _).mp
  simp only [string_one]
  exact drop

end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityExcludesParametrizedReshetikhinCondition
