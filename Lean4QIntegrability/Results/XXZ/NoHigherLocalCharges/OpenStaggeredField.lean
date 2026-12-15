module

public import Lean4QIntegrability.Tasks.XXZ.NoHigherLocalCharges
import Lean4QIntegrability.Knowledge.Pauli.PauliAlgebra
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.XXZ.ParameterMap
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.FiniteReduction
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.HokkyoDensity
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Injective
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.UniquePair
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Density
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Proof of `NoHigherLocalCharges` on the open staggered-field XXZ subdomain
`XXZ.staggeredField` (restricted to even chain lengths, `hs * Δ ≠ 0`).

On open chains with free ends and even length `N ≥ 2 * (n + 4)`, the one-local staggered field
does not change the leading order-`(n + 4)` commutator equation of the invertible XXZ exchange
(`Δ ≠ 0`), so consecutive window uniqueness forces the top range-`(n + 3)` open density into a
uniform scalar multiple `c • string (density Δ) (n + 1)`. Subtracting `c` times the open sum of
nested XXZ strings leaves a range-`(n + 2)` remainder `D` whose order-`(n + 3)` open-chain
commutator equation contains both the translation-invariant XXZ internal commutator and the
alternating staggered-field commutator `(-1)^s * hs * [stagOp, string]`. Taking first
differences `G s = read1 (D s) - read1 (D (s + 1))` annihilates the translation-invariant
internal commutator, and taking adjacent sums `X s = G s + G (s + 1)` annihilates the staggered
term, reducing `X` via `chain_multiple` to a multiple `α • iterated (read1 h) n`. Substituting
`G 1 = α • u - G 0` into `G 0` projects `(2 * c * hs) • read1 [stagOp, string]` directly into
the signed extension quotient `T_alt` (with negated left kernel `-leftKernel`), where the
derivation-induced staggered `Insertions` family and strict three-site witness
`X X Z + Y Y Z - Z X X - Z Y Y` (trace `256 Δ ≠ 0`) force `c = 0` at every `n ≥ 0`. -/

namespace Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges

open Lean4QIntegrability.SpinHalfNearestNeighbor (axis bondDensity)
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
open XYZZeroField (couplings exchange bondDensity_eq bond_commutator triple triple_eq_iff
  axis_ne_I)
open RankTwoDifferentKernels (eq_smul_pair_of_det injectiveInteraction_of_rank
  hokkyoDensity_isStrictPart)
open Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField
  (bondPair density embed_bondPair word word_mul)
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Chain (offset shift)
open Subwindow (within embed_within)
open NestedBonds (chain chain_left Separated)
open PhysicalStrings (bond string string_zero string_left string_right)
open Highest (read realize read_realize assemble_lower leftKernel rightKernel left_inverse
  right_inverse labels labels_eq)
open LocalCoordinates (Letter StrictIndex siteBasis siteBasis_unit siteBasis_strict coeff reconstruct)
open EndpointTables (Slice Layer vertical horizontal extensions)

attribute [local instance] LieRing.ofAssociativeRing


private lemma two_pos : 0 < (2 : ℕ) := by decide

/-! ### Open-chain densities, assembly, and exact commutator decomposition -/

private abbrev OpenDensity (N k : ℕ) := Fin (N - k + 1) → Op (Fin 2) (Fin k)

private lemma embed_within_within {a b m k n : ℕ} (ha : a + m ≤ k) (hb : b + n ≤ m)
    (A : Op (Fin 2) (Fin n)) :
    Op.embed (within a ha) (Op.embed (within b hb) A) =
      Op.embed (within (a + b) (by omega : a + b + n ≤ k)) A := by
  rw [Op.embed_embed]
  congr 1
  ext i
  simp [within]
  omega

private lemma shift_eq_within {k N : ℕ} (hk : k ≤ N) (s : Fin N) (hs : s.val + k ≤ N) :
    shift s hk = within s.val hs := by
  ext i
  simp [Chain.shift_apply, Chain.offset, within, Nat.mod_eq_of_lt (by omega : s.val + i.val < N)]

private noncomputable def assembleOpen {k N : ℕ} (hk : k ≤ N) :
    OpenDensity N k →ₗ[ℂ] Op (Fin 2) (Fin N) where
  toFun A := ∑ s : Fin (N - k + 1), Op.embed (within s.val (by omega : s.val + k ≤ N)) (A s)
  map_add' A B := by simp [Op.embed_add, Finset.sum_add_distrib]
  map_smul' c A := by simp [Op.embed_smul, Finset.smul_sum]

private lemma embed_within_mem_rangeOpen {k m N : ℕ} (hmk : m ≤ k) (s : ℕ) (hs : s + m ≤ N)
    (A : Op (Fin 2) (Fin m)) :
    Op.embed (within s hs) A ∈ Chain.rangeLE (Fin 2) .openFree N k := by
  by_cases hm : m = 0
  · subst hm
    have h1 : A = (A Fin.elim0 Fin.elim0) • (1 : Op (Fin 2) (Fin 0)) := by
      ext u v
      have hu : u = Fin.elim0 := funext fun i => i.elim0
      have hv : v = Fin.elim0 := funext fun i => i.elim0
      subst hu; subst hv; simp
    rw [h1, Op.embed_smul, Op.embed_one]
    exact Submodule.smul_mem _ _ Chain.one_mem_rangeLE
  · have hpos : 0 < m := Nat.pos_of_ne_zero hm
    have hsN : s < N := by omega
    let j : Fin N := ⟨s, hsN⟩
    have hj : j ∈ Boundary.openFree.starts N m := by
      simp [Boundary.starts, j, hs]
    rw [← shift_eq_within (by omega : m ≤ N) j hs]
    exact Chain.embed_shift_mem_rangeLE (by omega) hmk hj A

private lemma assembleOpen_mem_range {k N : ℕ} (hk : k ≤ N) (A : OpenDensity N k) :
    assembleOpen hk A ∈ Chain.rangeLE (Fin 2) .openFree N k := by
  change (∑ s : Fin (N - k + 1),
    Op.embed (within s.val (by omega : s.val + k ≤ N)) (A s)) ∈ _
  exact Submodule.sum_mem _ fun s _ =>
    embed_within_mem_rangeOpen le_rfl s.val (by omega : s.val + k ≤ N) (A s)

private lemma assembleOpen_single {k N : ℕ} (hk : k ≤ N) (s : Fin (N - k + 1))
    (A : Op (Fin 2) (Fin k)) :
    assembleOpen hk (Pi.single s A) =
      Op.embed (within s.val (by omega : s.val + k ≤ N)) A := by
  classical
  unfold assembleOpen
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single s, Pi.single_eq_same]
  · intro l _ hne; rw [Pi.single_eq_of_ne hne, Op.embed_zero]
  · simp

private lemma mem_rangeOpen_iff_assembleOpen {k N : ℕ} (_hk1 : 1 ≤ k) (hkN : k ≤ N)
    (Q : Op (Fin 2) (Fin N)) :
    Q ∈ Chain.rangeLE (Fin 2) .openFree N k ↔ ∃ A : OpenDensity N k, assembleOpen hkN A = Q := by
  constructor
  · have hle : Chain.rangeLE (Fin 2) .openFree N k ≤ LinearMap.range (assembleOpen hkN) := by
      apply Submodule.span_le.mpr
      rintro X (rfl | ⟨m, hm, hmk, j, hj, A, rfl⟩)
      · exact ⟨Pi.single ⟨0, by omega⟩ 1, (assembleOpen_single hkN _ 1).trans (Op.embed_one _)⟩
      · have hjm : j.val + m ≤ N := by simpa [Boundary.starts] using hj
        let s : ℕ := min j.val (N - k)
        have hs1 : s < N - k + 1 := by omega
        have hs2 : s ≤ j.val := by omega
        have hs3 : (j.val - s) + m ≤ k := by omega
        let B : Op (Fin 2) (Fin k) := Op.embed (within (j.val - s) hs3) A
        refine ⟨Pi.single ⟨s, hs1⟩ B, (assembleOpen_single hkN ⟨s, hs1⟩ B).trans ?_⟩
        rw [embed_within_within, shift_eq_within hm j hjm]
        congr 1
        ext i
        simp [within]
        omega
    exact fun hQ => hle hQ
  · rintro ⟨A, rfl⟩
    exact assembleOpen_mem_range hkN A

private abbrev SingleTable := Layer Unit (Letter 2) (StrictIndex 2)

private noncomputable def read1 {n : ℕ} : Op (Fin 2) (Fin (n + 2)) →ₗ[ℂ] SingleTable n where
  toFun A _ m a b := coeff (siteBasis two_pos) (labels a m b) A
  map_add' X Y := by funext _ m a b; exact map_add (coeff (siteBasis two_pos) (labels a m b)) X Y
  map_smul' c X := by funext _ m a b; exact map_smul (coeff (siteBasis two_pos) (labels a m b)) c X

private lemma rangeOpen_le_periodic {N k : ℕ} :
    Chain.rangeLE (Fin 2) .openFree N k ≤ Chain.rangeLE (Fin 2) .periodic N k := by
  apply Submodule.span_le.mpr
  rintro X (rfl | ⟨m, hm, hmk, j, _, A, rfl⟩)
  · exact Chain.one_mem_rangeLE
  · exact Chain.embed_shift_mem_rangeLE hm hmk (Finset.mem_univ j) A

private lemma op_mem_rangeOpen_of_read1_zero {n : ℕ} {A : Op (Fin 2) (Fin (n + 2))}
    (hA : read1 A = 0) : A ∈ Chain.rangeLE (Fin 2) .openFree (n + 2) (n + 1) := by
  rw [← reconstruct (siteBasis two_pos) A]
  refine Submodule.sum_mem _ fun w _ => ?_
  cases hw0 : w 0 with
  | inl u0 =>
    cases u0
    refine Submodule.smul_mem _ _ ?_
    let B : Op (Fin 2) (Fin (n + 1)) := Op.tensor fun i : Fin (n + 1) => siteBasis two_pos (w i.succ)
    have heq : LocalCoordinates.word (siteBasis two_pos) w =
        Op.embed (within 1 (by omega : 1 + (n + 1) ≤ n + 2)) B := by
      ext s t
      simp only [LocalCoordinates.word, Op.embed_apply, B, Op.tensor_apply, Function.comp_apply]
      conv_lhs => rw [Fin.prod_univ_succ]
      simp only [hw0, siteBasis_unit]
      by_cases h0 : s 0 = t 0
      · have hc : ∀ i : Fin (n + 2), (∀ a : Fin (n + 1), within 1 (by omega) a ≠ i) → s i = t i := by
          intro i hi
          have hi0 : i = 0 := by
            by_contra hne
            have hne0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
            have hlt := i.isLt
            have hp : i.val - 1 < n + 1 := by omega
            exact hi ⟨i.val - 1, hp⟩ (Fin.ext (by simp [within, Fin.natAddEmb_apply, Fin.castLEEmb_apply]; omega))
          subst hi0; exact h0
        rw [ite_eq_left hc, h0, Matrix.one_apply_eq, one_mul]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hwi : within 1 (by omega : 1 + (n + 1) ≤ n + 2) i = i.succ := by
          ext; simp [within, Fin.natAddEmb_apply, Fin.castLEEmb_apply]; omega
        rw [hwi]
      · have hnc : ¬ ∀ i : Fin (n + 2), (∀ a : Fin (n + 1), within 1 (by omega) a ≠ i) → s i = t i := by
          intro hc
          exact h0 (hc 0 fun a ha => by
            have := congrArg Fin.val ha
            simp [within, Fin.natAddEmb_apply, Fin.castLEEmb_apply] at this)
        rw [ite_eq_right hnc, Matrix.one_apply_ne h0, zero_mul]
    rw [heq]
    exact embed_within_mem_rangeOpen le_rfl 1 (by omega) B
  | inr a0 =>
    cases hwl : w (Fin.last (n + 1)) with
    | inl ul =>
      cases ul
      refine Submodule.smul_mem _ _ ?_
      let B : Op (Fin 2) (Fin (n + 1)) := Op.tensor fun i : Fin (n + 1) => siteBasis two_pos (w i.castSucc)
      have heq : LocalCoordinates.word (siteBasis two_pos) w =
          Op.embed (within 0 (by omega : 0 + (n + 1) ≤ n + 2)) B := by
        ext s t
        simp only [LocalCoordinates.word, Op.embed_apply, B, Op.tensor_apply, Function.comp_apply]
        conv_lhs => rw [Fin.prod_univ_castSucc]
        simp only [hwl, siteBasis_unit]
        by_cases hl : s (Fin.last (n + 1)) = t (Fin.last (n + 1))
        · have hc : ∀ i : Fin (n + 2), (∀ a : Fin (n + 1), within 0 (by omega) a ≠ i) → s i = t i := by
            intro i hi
            have hil : i = Fin.last (n + 1) := by
              by_contra hne
              have hp : i.val < n + 1 := by
                have := i.isLt
                have : i.val ≠ n + 1 := fun h => hne (Fin.ext h)
                omega
              exact hi ⟨i.val, hp⟩ (Fin.ext (by simp [within, Fin.natAddEmb_apply, Fin.castLEEmb_apply]))
            subst hil; exact hl
          rw [ite_eq_left hc, hl, Matrix.one_apply_eq, mul_one]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hwi : within 0 (by omega : 0 + (n + 1) ≤ n + 2) i = i.castSucc := by
            ext; simp [within, Fin.natAddEmb_apply, Fin.castLEEmb_apply]
          rw [hwi]
        · have hnc : ¬ ∀ i : Fin (n + 2), (∀ a : Fin (n + 1), within 0 (by omega) a ≠ i) → s i = t i := by
            intro hc
            exact hl (hc (Fin.last (n + 1)) fun a ha => by
              have := congrArg Fin.val ha
              simp [within, Fin.natAddEmb_apply, Fin.castLEEmb_apply] at this
              omega)
          rw [ite_eq_right hnc, Matrix.one_apply_ne hl, mul_zero]
      rw [heq]
      exact embed_within_mem_rangeOpen le_rfl 0 (by omega) B
    | inr b0 =>
      have hz := congrFun (congrFun (congrFun (congrFun hA ()) (Fin.init (Fin.tail w))) a0) b0
      change coeff (siteBasis two_pos) (labels a0 (Fin.init (Fin.tail w)) b0) A = 0 at hz
      rw [labels_eq hw0 hwl] at hz
      rw [hz, zero_smul]
      exact Submodule.zero_mem _

private lemma embed_within_mem_rangeOpen_of_mem {k m N r : ℕ} (hr : r ≤ k)
    (s : ℕ) (hs : s + m ≤ N) {A : Op (Fin 2) (Fin m)}
    (hA : A ∈ Chain.rangeLE (Fin 2) .openFree m r) :
    Op.embed (within s hs) A ∈ Chain.rangeLE (Fin 2) .openFree N k := by
  induction hA using Submodule.span_induction with
  | mem X hX =>
    rcases hX with rfl | ⟨l, hl, hlr, j, hj, B, rfl⟩
    · rw [Op.embed_one]; exact Chain.one_mem_rangeLE
    · have hjl : j.val + l ≤ m := by simpa [Boundary.starts] using hj
      rw [shift_eq_within hl j hjl, embed_within_within]
      exact embed_within_mem_rangeOpen (hlr.trans hr) (s + j.val) (by omega) B
  | zero => rw [Op.embed_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hx hy => rw [Op.embed_add]; exact Submodule.add_mem _ hx hy
  | smul c X _ hx => rw [Op.embed_smul]; exact Submodule.smul_mem _ _ hx

private lemma assembleOpen_lower {n N : ℕ} (room : 2 * (n + 2) ≤ N)
    (A : OpenDensity N (n + 2)) :
    assembleOpen (by omega : n + 2 ≤ N) A ∈ Chain.rangeLE (Fin 2) .openFree N (n + 1) ↔
      ∀ s : Fin (N - (n + 2) + 1), read1 (A s) = 0 := by
  constructor
  · intro hmem
    have hper : assembleOpen (by omega : n + 2 ≤ N) A ∈
        Chain.rangeLE (Fin 2) .periodic N (n + 1) := rangeOpen_le_periodic hmem
    let Aext : Density 2 N (n + 2) := fun j =>
      if hj : j.val + (n + 2) ≤ N then A ⟨j.val, by omega⟩ else 0
    have heq : assemble (by omega : n + 2 ≤ N) Aext = assembleOpen (by omega : n + 2 ≤ N) A := by
      classical
      change (∑ j : Fin N, Op.embed (shift j (by omega)) (Aext j)) =
        ∑ s : Fin (N - (n + 2) + 1), Op.embed (within s.val (by omega)) (A s)
      let e : Fin (N - (n + 2) + 1) ↪ Fin N := ⟨fun s => ⟨s.val, by omega⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
      · rw [Finset.sum_image e.injective.injOn]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hs : (e s).val + (n + 2) ≤ N := by change s.val + (n + 2) ≤ N; omega
        simp only [Aext, hs, dite_true, shift_eq_within (by omega : n + 2 ≤ N) (e s) hs]
        rfl
      · intro j _ hmiss
        have hnot : ¬ (j.val + (n + 2) ≤ N) := by
          intro hle
          exact hmiss (Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [Aext, hnot, Op.embed_zero]
    rw [← heq] at hper
    have hzero := (assemble_lower two_pos room Aext).mp hper
    intro s
    funext _ m a b
    have hs_eq := congrFun (congrFun (congrFun (congrFun hzero ⟨s.val, by omega⟩) m) a) b
    have hs : s.val + (n + 2) ≤ N := by omega
    change (coeff (siteBasis two_pos) (labels a m b)) (Aext ⟨s.val, by omega⟩) = 0 at hs_eq
    simp only [Aext, hs, dite_true] at hs_eq
    exact hs_eq
  · intro hall
    change (∑ s : Fin (N - (n + 2) + 1), Op.embed (within s.val (by omega)) (A s)) ∈ _
    refine Submodule.sum_mem _ fun s _ => ?_
    exact embed_within_mem_rangeOpen_of_mem le_rfl s.val (by omega)
      (op_mem_rangeOpen_of_read1_zero (hall s))


private lemma embed_site_eq {k N : ℕ} (e : Fin k ↪ Fin N) (a : Fin k)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.embed e (Op.site M a) = Op.site M (e a) := by
  ext s t
  simp only [Op.embed_apply, Op.site, Op.tensor_apply, Function.comp_apply]
  by_cases hall : ∀ i : Fin N, i ≠ e a → s i = t i
  · have hc : ∀ i : Fin N, (∀ b : Fin k, e b ≠ i) → s i = t i :=
      fun i hi => hall i (fun h => hi a h.symm)
    rw [ite_eq_left hc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (e a)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self, Function.update_self]
    have h1 : ∏ b ∈ Finset.univ.erase a,
        Function.update (fun _ : Fin k => (1 : Matrix (Fin 2) (Fin 2) ℂ)) a M b (s (e b)) (t (e b)) = 1 :=
      Finset.prod_eq_one fun b hb => by
        have hba : b ≠ a := Finset.ne_of_mem_erase hb
        rw [Function.update_of_ne hba, hall (e b) (e.injective.ne hba), Matrix.one_apply_eq]
    have h2 : ∏ i ∈ Finset.univ.erase (e a),
        Function.update (fun _ : Fin N => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (e a) M i (s i) (t i) = 1 :=
      Finset.prod_eq_one fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
          hall i (Finset.ne_of_mem_erase hi), Matrix.one_apply_eq]
    rw [h1, h2]
  · push Not at hall
    obtain ⟨i, hia, hne⟩ := hall
    have hr : ∏ j : Fin N,
        Function.update (fun _ : Fin N => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (e a) M j (s j) (t j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [Function.update_of_ne hia, Matrix.one_apply_ne hne])
    rw [hr]
    by_cases hcond : ∀ j : Fin N, (∀ b : Fin k, e b ≠ j) → s j = t j
    · rw [ite_eq_left hcond]
      by_cases hi : ∃ b : Fin k, e b = i
      · obtain ⟨b, rfl⟩ := hi
        have hba : b ≠ a := fun h => hia (by rw [h])
        exact Finset.prod_eq_zero (Finset.mem_univ b) (by
          rw [Function.update_of_ne hba]
          exact Matrix.one_apply_ne hne)
      · exact (hne (hcond i fun b hb => hi ⟨b, hb⟩)).elim
    · rw [ite_eq_right hcond]

private lemma commute_site_embed {k N : ℕ} (e : Fin k ↪ Fin N) (i : Fin N)
    (hi : ∀ a : Fin k, e a ≠ i) (M : Matrix (Fin 2) (Fin 2) ℂ) (A : Op (Fin 2) (Fin k)) :
    Commute (Op.site M i) (Op.embed e A) := by
  let e1 : Fin 1 ↪ Fin N := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have hs : Op.site M i = Op.embed e1 (Op.site M (0 : Fin 1)) := (embed_site_eq e1 0 M).symm
  rw [hs]
  exact Results.XXZ.NoHigherLocalCharges.ZeroField.commute_embed_of_disjoint e1 e
    (fun _ a h => hi a h.symm) _ _


private lemma lie_openEx_embed {n N : ℕ} (hN : n + 3 ≤ N) (h : Op (Fin 2) (Fin 2))
    (s : Fin (N - (n + 2) + 1)) (A : Op (Fin 2) (Fin (n + 2))) :
    ⁅assembleOpen (by omega : 2 ≤ N) (fun _ => h),
      Op.embed (within s.val (by omega : s.val + (n + 2) ≤ N)) A⁆ =
    (if hsL : 1 ≤ s.val then
      Op.embed (within (s.val - 1) (by omega : (s.val - 1) + (n + 3) ≤ N)) (growLeft h A)
     else 0) -
    (if hsR : s.val + (n + 3) ≤ N then
      Op.embed (within s.val hsR) (growRight h A)
     else 0) +
    Op.embed (within s.val (by omega : s.val + (n + 2) ≤ N)) (internalBracket h A) := by
  classical
  let hb (j : Fin (N - 2 + 1)) := Op.embed (within j.val (by omega : j.val + 2 ≤ N)) h
  let term (j : Fin (N - 2 + 1)) :=
    ⁅hb j, Op.embed (within s.val (by omega : s.val + (n + 2) ≤ N)) A⁆
  change ⁅∑ j : Fin (N - 2 + 1), hb j, Op.embed (within s.val (by omega : s.val + (n + 2) ≤ N)) A⁆ = _
  rw [sum_lie]
  change (∑ j : Fin (N - 2 + 1), term j) = _
  have hdisj (j : Fin (N - 2 + 1)) (hfar : j.val + 2 ≤ s.val ∨ s.val + (n + 2) ≤ j.val) :
      term j = 0 := by
    apply (Results.XXZ.NoHigherLocalCharges.ZeroField.commute_embed_of_disjoint
      (within j.val (by omega : j.val + 2 ≤ N)) (within s.val (by omega : s.val + (n + 2) ≤ N))
      (fun a b heq => by
        have hv := congrArg Fin.val heq
        have h1 : (within j.val (by omega : j.val + 2 ≤ N) a).val = j.val + a.val := by simp [within]
        have h2 : (within s.val (by omega : s.val + (n + 2) ≤ N) b).val = s.val + b.val := by simp [within]
        omega) h A).lie_eq
  -- Split the sum into: left overhang (j = s - 1), interior (s ≤ j ≤ s + n), right overhang (j = s + n + 1)
  let interior : Finset (Fin (N - 2 + 1)) :=
    Finset.univ.image (fun a : Fin (n + 1) => (⟨s.val + a.val, by omega⟩ : Fin (N - 2 + 1)))
  let leftSet : Finset (Fin (N - 2 + 1)) :=
    if hL : 1 ≤ s.val then {⟨s.val - 1, by omega⟩} else ∅
  let rightSet : Finset (Fin (N - 2 + 1)) :=
    if hR : s.val + (n + 3) ≤ N then {⟨s.val + (n + 1), by omega⟩} else ∅
  have hcover : ∑ j : Fin (N - 2 + 1), term j =
      ∑ j ∈ leftSet ∪ (rightSet ∪ interior), term j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hmiss => ?_
    apply hdisj j
    by_contra hnear
    push Not at hnear
    obtain ⟨h1, h2⟩ := hnear
    by_cases hjL : j.val + 1 = s.val
    · have hL : 1 ≤ s.val := by omega
      apply hmiss
      refine Finset.mem_union_left _ ?_
      simp [leftSet, hL, Fin.ext_iff]; omega
    · by_cases hjR : j.val = s.val + (n + 1)
      · have hR : s.val + (n + 3) ≤ N := by omega
        apply hmiss
        refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
        simp [rightSet, hR, Fin.ext_iff]; omega
      · apply hmiss
        refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_image.mpr ⟨⟨j.val - s.val, by omega⟩, Finset.mem_univ _,
          Fin.ext (by dsimp; omega)⟩
  have hdisj_LR : Disjoint leftSet (rightSet ∪ interior) := by
    rw [Finset.disjoint_left]
    intro j hjL hjRI
    dsimp only [leftSet] at hjL
    split_ifs at hjL with hL
    · rw [Finset.mem_singleton] at hjL
      rcases Finset.mem_union.mp hjRI with hjR | hjI
      · dsimp only [rightSet] at hjR
        split_ifs at hjR with hR
        · rw [Finset.mem_singleton] at hjR
          have := congrArg Fin.val (hjL.symm.trans hjR); dsimp at this; omega
        · simp at hjR
      · obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hjI
        have := congrArg Fin.val (hjL.symm.trans ha.symm); dsimp at this; omega
    · simp at hjL
  have hdisj_RI : Disjoint rightSet interior := by
    rw [Finset.disjoint_left]
    intro j hjR hjI
    dsimp only [rightSet] at hjR
    split_ifs at hjR with hR
    · rw [Finset.mem_singleton] at hjR
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hjI
      have := congrArg Fin.val (hjR.symm.trans ha.symm); dsimp at this; omega
    · simp at hjR
  rw [hcover, Finset.sum_union hdisj_LR, Finset.sum_union hdisj_RI]
  have hLeft : ∑ j ∈ leftSet, term j =
      if hsL : 1 ≤ s.val then
        Op.embed (within (s.val - 1) (by omega : (s.val - 1) + (n + 3) ≤ N)) (growLeft h A)
      else 0 := by
    by_cases hsL : 1 ≤ s.val
    · simp only [leftSet, hsL, dite_true, Finset.sum_singleton]
      unfold term hb growLeft
      rw [Results.XXZ.NoHigherLocalCharges.ZeroField.embed_lie, embed_within_within,
        embed_within_within]
      congr 1
      · congr 1; ext i; simp [within]; omega
    · simp [leftSet, hsL]
  have hRight : ∑ j ∈ rightSet, term j =
      -(if hsR : s.val + (n + 3) ≤ N then
        Op.embed (within s.val hsR) (growRight h A)
      else 0) := by
    by_cases hsR : s.val + (n + 3) ≤ N
    · simp only [rightSet, hsR, dite_true, Finset.sum_singleton]
      unfold term hb growRight
      rw [Results.XXZ.NoHigherLocalCharges.ZeroField.embed_lie, embed_within_within,
        embed_within_within, lie_skew]
      congr 1
    · simp [rightSet, hsR]
  have hInt : ∑ j ∈ interior, term j =
      Op.embed (within s.val (by omega : s.val + (n + 2) ≤ N)) (internalBracket h A) := by
    have hinj : Function.Injective (fun a : Fin (n + 1) => (⟨s.val + a.val, by omega⟩ : Fin (N - 2 + 1))) := by
      intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    rw [Finset.sum_image hinj.injOn, internalBracket, Op.embed_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold term hb
    rw [Results.XXZ.NoHigherLocalCharges.ZeroField.embed_lie, embed_within_within]
  rw [hLeft, hRight, hInt]
  abel


private noncomputable def singleExtensions (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h) : Extensions SingleTable :=
  extensions (Equiv.refl Unit) (leftKernel two_pos h) (rightKernel two_pos h)
    (left_inverse two_pos strict inj) (right_inverse two_pos strict inj)

private lemma read1_growLeft_single {n : ℕ} (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h)
    (A : Op (Fin 2) (Fin (n + 2))) :
    read1 (growLeft h A) = (singleExtensions h strict inj).left n (read1 A) := by
  funext _ m a b
  exact Highest.left_coeff two_pos h A m a b

private lemma read1_growRight_single {n : ℕ} (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h)
    (A : Op (Fin 2) (Fin (n + 2))) :
    read1 (growRight h A) = (singleExtensions h strict inj).right n (read1 A) := by
  funext _ m a b
  exact Highest.right_coeff two_pos h A m a b

private lemma read1_string_eq_iterated (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h) (n : ℕ) :
    read1 (string h n) = (singleExtensions h strict inj).iterated (read1 h) n := by
  induction n with
  | zero => simp [string_zero, Extensions.iterated]
  | succ n ih =>
    rw [Extensions.iterated, ← ih, ← string_left h n, read1_growLeft_single]

private lemma iterated_right_eq_left (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h) (n : ℕ) :
    (singleExtensions h strict inj).right n ((singleExtensions h strict inj).iterated (read1 h) n) =
      (singleExtensions h strict inj).left n ((singleExtensions h strict inj).iterated (read1 h) n) := by
  rw [← read1_string_eq_iterated h strict inj n, ← read1_growRight_single, ← read1_growLeft_single,
    string_right, string_left]

private lemma chain_multiple (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h)
    (unique_pair : ∀ X Y : SingleTable 0,
      (singleExtensions h strict inj).right 0 X = (singleExtensions h strict inj).left 0 Y →
      ∃ c : ℂ, X = c • read1 h ∧ Y = c • read1 h) :
    ∀ (m M : ℕ), m + 2 ≤ M → ∀ (X : Fin M → SingleTable m),
      (∀ r : Fin (M - 1),
        (singleExtensions h strict inj).right m (X ⟨r.val, by omega⟩) =
        (singleExtensions h strict inj).left m (X ⟨r.val + 1, by omega⟩)) →
      ∃ c : ℂ, ∀ s : Fin M, X s = c • (singleExtensions h strict inj).iterated (read1 h) m := by
  let T := singleExtensions h strict inj
  intro m
  induction m with
  | zero =>
    intro M hM X hstep
    obtain ⟨c, hc0, hc1⟩ := unique_pair (X ⟨0, by omega⟩) (X ⟨1, by omega⟩) (hstep ⟨0, by omega⟩)
    refine ⟨c, ?_⟩
    have hbase_ne : read1 h ≠ 0 := by
      intro hz
      have hmem := op_mem_rangeOpen_of_read1_zero hz
      have hper : h ∈ Chain.rangeLE (Fin 2) .periodic 2 1 := rangeOpen_le_periodic hmem
      exact density_not_range_one le_rfl strict inj hper
    intro s
    obtain ⟨k, hk⟩ : ∃ k : ℕ, s.val = k := ⟨s.val, rfl⟩
    have hind : ∀ j (hj : j < M), X ⟨j, hj⟩ = c • read1 h := by
      intro j
      induction j with
      | zero => intro _; exact hc0
      | succ j ih =>
        intro hj
        obtain ⟨d, hd0, hd1⟩ := unique_pair (X ⟨j, by omega⟩) (X ⟨j + 1, hj⟩)
          (hstep ⟨j, by omega⟩)
        have heq : c • read1 h = d • read1 h := (ih (by omega)).symm.trans hd0
        have hcd : c = d := sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, heq, sub_self])).resolve_right hbase_ne)
        rwa [← hcd] at hd1
    simpa [Extensions.iterated] using hind s.val s.isLt
  | succ m ih =>
    intro M hM X hstep
    have hfac : ∀ r : Fin (M - 1), ∃ Z : SingleTable m,
        X ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le M 1)⟩ = T.left m Z ∧
        X ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩ = T.right m Z := fun r =>
      T.factor m _ _ (hstep r)
    choose Z hZL hZR using hfac
    have hZstep : ∀ r : Fin (M - 1 - 1),
        T.right m (Z ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le (M - 1) 1)⟩) =
        T.left m (Z ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩) := fun r => by
      rw [← hZR ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le (M - 1) 1)⟩,
        ← hZL ⟨r.val + 1, Nat.add_lt_of_lt_sub r.isLt⟩]
    obtain ⟨c, hc⟩ := ih (M - 1) (by omega) Z hZstep
    refine ⟨c, fun s => ?_⟩
    by_cases hs : s.val < M - 1
    · have h1 := hZL ⟨s.val, hs⟩
      rw [hc ⟨s.val, hs⟩, map_smul] at h1
      exact h1
    · have hs' : s.val = M - 1 := by omega
      have h1 := hZR ⟨M - 2, by omega⟩
      have hidx : (⟨(M - 2) + 1, Nat.add_lt_of_lt_sub (show M - 2 < M - 1 by omega)⟩ : Fin M) = s :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hc ⟨M - 2, by omega⟩, map_smul, iterated_right_eq_left h strict inj m] at h1
      exact h1


private lemma tensor_trace {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (Op.tensor M).trace = ∏ i : Fin n, (M i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Op.tensor_apply]
  exact (Fintype.prod_sum (fun (i : Fin n) (x : Fin 2) => M i x x)).symm

private lemma pauli_coeff_zero_of_read1_zero {a b c : Pauli} (ha : a ≠ .I) (hc : c ≠ .I)
    {B : Op (Fin 2) (Fin 3)} (hB : read1 B = 0) :
    PauliWord.coeff (![a, b, c] : PauliWord 3) B = 0 := by
  rw [PauliWord.coeff, div_eq_zero_iff]
  left
  rw [← reconstruct (siteBasis two_pos) B, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul]
  have htr_pauli (p : Pauli) (hp : p ≠ .I) : p.matrix.trace = 0 := by
    cases p <;> simp_all [Pauli.matrix, Matrix.trace, Fin.sum_univ_two]
  cases hw0 : w 0 with
  | inl u0 =>
    cases u0
    suffices h0 : (PauliWord.matrix ![a, b, c] * LocalCoordinates.word (siteBasis two_pos) w).trace = 0 by
      rw [h0, smul_zero]
    have hmul : PauliWord.matrix ![a, b, c] * LocalCoordinates.word (siteBasis two_pos) w =
        Op.tensor (fun i : Fin 3 => (![a, b, c] i).matrix * siteBasis two_pos (w i)) := by
      unfold PauliWord.matrix PauliString.toOp LocalCoordinates.word; rw [Op.tensor_mul]
    rw [hmul, tensor_trace, Fin.prod_univ_three, hw0, siteBasis_unit]
    simp [htr_pauli a ha]
  | inr a0 =>
    cases hw2 : w (Fin.last 2) with
    | inl u2 =>
      cases u2
      suffices h0 : (PauliWord.matrix ![a, b, c] * LocalCoordinates.word (siteBasis two_pos) w).trace = 0 by
        rw [h0, smul_zero]
      have hmul : PauliWord.matrix ![a, b, c] * LocalCoordinates.word (siteBasis two_pos) w =
          Op.tensor (fun i : Fin 3 => (![a, b, c] i).matrix * siteBasis two_pos (w i)) := by
        unfold PauliWord.matrix PauliString.toOp LocalCoordinates.word; rw [Op.tensor_mul]
      rw [hmul, tensor_trace, Fin.prod_univ_three]
      change (a.matrix * siteBasis two_pos (w 0)).trace *
        (b.matrix * siteBasis two_pos (w 1)).trace *
        (c.matrix * siteBasis two_pos (w (Fin.last 2))).trace = 0
      rw [hw2, siteBasis_unit, mul_one, htr_pauli c hc, mul_zero]
    | inr c2 =>
      have hcoeff := congrFun (congrFun (congrFun (congrFun hB ()) (Fin.init (Fin.tail w))) a0) c2
      change coeff (siteBasis two_pos) (labels a0 (Fin.init (Fin.tail w)) c2) B = 0 at hcoeff
      rw [labels_eq hw0 hw2] at hcoeff
      rw [hcoeff, zero_smul]

private noncomputable def pauliTable2 (A : Op (Fin 2) (Fin 2)) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => PauliWord.coeff (![axis i, axis j] : PauliWord 2) A

private lemma read1_eq_read1_exchange (A : Op (Fin 2) (Fin 2)) :
    read1 A = read1 (exchange (pauliTable2 A)) := by
  have hsub : read1 (A - exchange (pauliTable2 A)) = 0 := by
    -- Every strict 2-site Pauli word has the same coefficient in A and exchange (pauliTable2 A)
    have hcoeff (a b : Fin 3) :
        PauliWord.coeff (![axis a, axis b] : PauliWord 2) (A - exchange (pauliTable2 A)) = 0 := by
      rw [PauliWord.coeff_sub]
      unfold exchange pauliTable2
      simp only [PauliWord.coeff_sum, PauliWord.coeff_smul, PauliWord.coeff_matrix]
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, axis]
    -- Show `A - exchange (pauliTable2 A)` is in `rangeLE .openFree 2 1`, so its `read1` vanishes!
    have hlow : A - exchange (pauliTable2 A) ∈ Chain.rangeLE (Fin 2) .periodic 2 1 := by
      -- Expand in Pauli basis of 2 sites: every word with `w 0 ≠ I` and `w 1 ≠ I` has coeff 0!
      have hzero : ∀ w : PauliWord 2, ¬ w.Within 1 → w.coeff (A - exchange (pauliTable2 A)) = 0 := by
        intro w hnot
        have h0 : w 0 ≠ .I := by
          intro hi
          apply hnot
          refine Or.inr ⟨1, fun k hk => ?_⟩
          fin_cases k
          · exact (hk hi).elim
          · exact ⟨0, by decide, rfl⟩
        have h1 : w 1 ≠ .I := by
          intro hi
          apply hnot
          refine Or.inr ⟨0, fun k hk => ?_⟩
          fin_cases k
          · exact ⟨0, by decide, rfl⟩
          · exact (hk hi).elim
        have hax (p : Pauli) (hp : p ≠ .I) : ∃ i : Fin 3, p = axis i := by
          cases p
          · exact (hp rfl).elim
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
        obtain ⟨a, ha⟩ := hax (w 0) h0
        obtain ⟨b, hb⟩ := hax (w 1) h1
        have hw : w = ![axis a, axis b] := by funext i; fin_cases i <;> assumption
        rw [hw]; exact hcoeff a b
      have hmem2 : A - exchange (pauliTable2 A) ∈ Chain.rangeLE (Fin 2) .periodic 2 2 := by
        have hid : Op.embed (shift (0 : Fin 2) le_rfl) (A - exchange (pauliTable2 A)) =
            A - exchange (pauliTable2 A) := by
          have hsh : shift (0 : Fin 2) le_rfl = Function.Embedding.refl _ := by
            ext i; simp [shift, Chain.offset, Nat.mod_eq_of_lt i.isLt]
          rw [hsh]; ext s t; simp [Op.embed_apply, Function.comp_def]
        rw [← hid]
        exact Chain.embed_shift_mem_rangeLE le_rfl le_rfl (Finset.mem_univ 0) _
      rw [← PauliWord.reconstruct hmem2]
      refine Submodule.sum_mem _ fun w _ => ?_
      by_cases hw : w.Within 1
      · exact Submodule.smul_mem _ _ (PauliWord.mem_rangeLE hw)
      · rw [hzero w hw, zero_smul]; exact Submodule.zero_mem _
    -- Since `A - exchange ... ∈ rangeLE .periodic 2 1`, every `labels a _ b` coeff vanishes
    funext _ m a b
    have hmem := (LocalCoordinates.mem_range_iff (siteBasis two_pos) (siteBasis_unit two_pos)
      (A - exchange (pauliTable2 A)) 1).mp hlow
    apply hmem
    rintro (all | ⟨j, fits⟩)
    · exact absurd (all 0) (by simp [labels])
    · obtain ⟨p, hp, ep⟩ := fits 0 (by simp [labels])
      obtain ⟨q, hq, eq⟩ := fits (Fin.last 1) (by
        have hlast : labels a m b (Fin.last 1) = Sum.inr b := by
          unfold labels; exact Fin.snoc_last (α := fun _ => Letter 2) (Sum.inr b) m
        rw [hlast]; simp)
      have : p = q := by omega
      exact (by decide : (0 : Fin 2) ≠ Fin.last 1) (ep.trans ((this ▸ eq).symm))
  exact sub_eq_zero.mp (by rwa [← map_sub])

private lemma bond_coefficient_three (A B : Matrix (Fin 3) (Fin 3) ℂ) (i e j : Fin 3) :
    PauliWord.coeff (![axis i, axis e, axis j] : PauliWord 3)
        ⁅leftBond (exchange A), rightBond (exchange B)⁆ =
      (2 * Complex.I) * triple A B i e j := by
  rw [bond_commutator]
  simp only [PauliWord.coeff_smul, PauliWord.coeff_sum,
    Results.XXZ.NoHigherLocalCharges.ZeroField.word, PauliWord.coeff_matrix, triple_eq_iff]
  simp [ite_and, mul_ite]

private lemma growRight_eq_comm_bonds (h K : Op (Fin 2) (Fin 2)) :
    growRight h K = ⁅leftBond K, rightBond h⁆ := by
  unfold growRight leftBond rightBond
  congr 1 <;> (congr 1; ext i; fin_cases i <;> rfl)

private lemma growLeft_eq_comm_bonds (h K : Op (Fin 2) (Fin 2)) :
    growLeft h K = ⁅leftBond h, rightBond K⁆ := by
  unfold growLeft leftBond rightBond
  congr 1 <;> (congr 1; ext i; fin_cases i <;> rfl)


private lemma open_unique_pair_of_rank_or_det {p : SpinHalfNearestNeighbor.Parameters}
    (hstrict : HokkyoNonintegrability.IsStrictPart (bondDensity p) (bondDensity p))
    (hinj : HokkyoNonintegrability.InjectiveInteraction (bondDensity p))
    (hpair : ∀ X Y : Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i e j, triple X (couplings p) i e j = triple (couplings p) Y i e j) →
      ∃ c : ℂ, X = c • couplings p ∧ Y = c • couplings p) :
    ∀ X Y : SingleTable 0,
      (singleExtensions (bondDensity p) hstrict hinj).right 0 X =
      (singleExtensions (bondDensity p) hstrict hinj).left 0 Y →
      ∃ c : ℂ, X = c • read1 (bondDensity p) ∧ Y = c • read1 (bondDensity p) := by
  let h := bondDensity p
  intro X Y hXY
  let AX : Op (Fin 2) (Fin 2) := realize two_pos (fun _ : Fin 1 => X ()) 0
  let AY : Op (Fin 2) (Fin 2) := realize two_pos (fun _ : Fin 1 => Y ()) 0
  have hAX : read1 AX = X := by
    funext _ m a b
    exact congrFun (congrFun (congrFun (congrFun (read_realize two_pos (fun _ : Fin 1 => X ())) 0) m) a) b
  have hAY : read1 AY = Y := by
    funext _ m a b
    exact congrFun (congrFun (congrFun (congrFun (read_realize two_pos (fun _ : Fin 1 => Y ())) 0) m) a) b
  let MX := pauliTable2 AX
  let MY := pauliTable2 AY
  have hMX : read1 AX = read1 (exchange MX) := read1_eq_read1_exchange AX
  have hMY : read1 AY = read1 (exchange MY) := read1_eq_read1_exchange AY
  have hdiff : read1 (growRight h (exchange MX) - growLeft h (exchange MY)) = 0 := by
    rw [map_sub, read1_growRight_single h hstrict hinj, read1_growLeft_single h hstrict hinj, ← hMX, ← hMY, hAX, hAY]
    exact sub_eq_zero.mpr hXY
  have htr : ∀ i e j, triple MX (couplings p) i e j = triple (couplings p) MY i e j := by
    intro i e j
    have hz := pauli_coeff_zero_of_read1_zero (b := axis e) (axis_ne_I i) (axis_ne_I j) hdiff
    rw [PauliWord.coeff_sub, growRight_eq_comm_bonds, growLeft_eq_comm_bonds] at hz
    dsimp only [h] at hz
    rw [bondDensity_eq, bond_coefficient_three, bond_coefficient_three, ← mul_sub] at hz
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h2i)
  obtain ⟨c, hcX, hcY⟩ := hpair MX MY htr
  refine ⟨c, ?_, ?_⟩
  · rw [← hAX, hMX, hcX]
    have hsm : exchange (c • couplings p) = c • bondDensity p := by
      rw [bondDensity_eq]; unfold exchange; simp [Finset.smul_sum, smul_smul]
    rw [hsm, map_smul]
  · rw [← hAY, hMY, hcY]
    have hsm : exchange (c • couplings p) = c • bondDensity p := by
      rw [bondDensity_eq]; unfold exchange; simp [Finset.smul_sum, smul_smul]
    rw [hsm, map_smul]

private def xxzSpinParam (Δ : ℝ) : SpinHalfNearestNeighbor.Parameters :=
  ⟨Matrix.diagonal ![1, 1, Δ], 0⟩

private lemma xxzSpinParam_det (Δ : ℝ) : (xxzSpinParam Δ).J.det = Δ := by
  simp [xxzSpinParam, Matrix.det_diagonal, Fin.prod_univ_three]

private lemma bondDensity_xxzSpinParam (Δ : ℝ) :
    SpinHalfNearestNeighbor.bondDensity (xxzSpinParam Δ) = density Δ := by
  unfold SpinHalfNearestNeighbor.bondDensity density bondPair
  have h0 : SpinHalfNearestNeighbor.axis (0 : Fin 3) = .X := rfl
  have h1 : SpinHalfNearestNeighbor.axis (1 : Fin 3) = .Y := rfl
  have h2 : SpinHalfNearestNeighbor.axis (2 : Fin 3) = .Z := rfl
  have eX : PauliWord.matrix ![Pauli.X, Pauli.X] = PauliWord.matrix (fun _ : Fin 2 => Pauli.X) := by
    congr 1; funext i; fin_cases i <;> rfl
  have eY : PauliWord.matrix ![Pauli.Y, Pauli.Y] = PauliWord.matrix (fun _ : Fin 2 => Pauli.Y) := by
    congr 1; funext i; fin_cases i <;> rfl
  have eZ : PauliWord.matrix ![Pauli.Z, Pauli.Z] = PauliWord.matrix (fun _ : Fin 2 => Pauli.Z) := by
    congr 1; funext i; fin_cases i <;> rfl
  simp only [Fin.sum_univ_three, xxzSpinParam, Matrix.diagonal_apply, Fin.reduceEq, ite_true,
    ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Complex.ofReal_zero, Complex.ofReal_one, zero_smul, one_smul, add_zero,
    zero_add, h0, h1, h2, eX, eY, eZ]

private lemma hokkyoDensity_xxzSpinParam (Δ : ℝ) :
    RankTwoDifferentKernels.hokkyoDensity (xxzSpinParam Δ) = density Δ := by
  unfold RankTwoDifferentKernels.hokkyoDensity
  rw [bondDensity_xxzSpinParam]
  have hz : XXZAxialField.zeeman (XXZAxialField.fieldVector (xxzSpinParam Δ)) = 0 := by
    simp [XXZAxialField.zeeman, XXZAxialField.fieldVector, xxzSpinParam]
  rw [hz]
  have hf : XXZAxialField.firstSite (0 : Op (Fin 2) (Fin 1)) = 0 := by
    ext s t; simp [XXZAxialField.firstSite, Op.embed_apply]
  rw [hf, add_zero]

private lemma density_isStrictPart (Δ : ℝ) :
    HokkyoNonintegrability.IsStrictPart (density Δ) (density Δ) := by
  have h := RankTwoDifferentKernels.hokkyoDensity_isStrictPart (xxzSpinParam Δ)
  rwa [hokkyoDensity_xxzSpinParam, bondDensity_xxzSpinParam] at h

private lemma density_injective {Δ : ℝ} (hΔ : Δ ≠ 0) :
    HokkyoNonintegrability.InjectiveInteraction (density Δ) := by
  have hrank : 2 ≤ (xxzSpinParam Δ).J.rank := by
    rw [SpinHalfNearestNeighbor.rank_three_iff_det_ne_zero.mpr (by rw [xxzSpinParam_det]; exact hΔ)]
    decide
  simpa only [bondDensity_xxzSpinParam] using
    RankTwoDifferentKernels.injectiveInteraction_of_rank hrank

private noncomputable def stagField (N : ℕ) (hs : ℝ) : Op (Fin 2) (Fin N) :=
  ∑ j : Fin N, (((-1 : ℂ) ^ j.val) * (hs : ℂ)) • Op.site Pauli.Z.matrix j

private noncomputable def stagOp (k : ℕ) : Op (Fin 2) (Fin k) :=
  ∑ a : Fin k, ((-1 : ℂ) ^ a.val) • Op.site Pauli.Z.matrix a


private noncomputable def negLeftKernel (h : Op (Fin 2) (Fin 2)) (z : Letter 2) :
    Slice (StrictIndex 2) :=
  -(leftKernel two_pos h z)

private lemma negLeft_inverse {h u : Op (Fin 2) (Fin 2)}
    (strict : HokkyoNonintegrability.IsStrictPart h u)
    (inj : HokkyoNonintegrability.InjectiveInteraction u) :
    ∃ U : Matrix (StrictIndex 2) (Letter 2 × StrictIndex 2) ℂ,
      U * vertical (negLeftKernel h) = 1 := by
  obtain ⟨U, hU⟩ := left_inverse two_pos strict inj
  refine ⟨-U, ?_⟩
  have hv : vertical (negLeftKernel h) = -vertical (leftKernel two_pos h) := by
    ext ⟨z, i⟩ j; rfl
  rw [hv, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hU]

private noncomputable def altExtensions (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h) : Extensions SingleTable :=
  extensions (Equiv.refl Unit) (negLeftKernel h) (rightKernel two_pos h)
    (negLeft_inverse strict inj) (right_inverse two_pos strict inj)

private lemma read1_growLeft {n : ℕ} (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h)
    (A : Op (Fin 2) (Fin (n + 2))) :
    read1 (growLeft h A) = -((altExtensions h strict inj).left n (read1 A)) := by
  funext _ m a b
  change coeff (siteBasis two_pos) (labels a m b) (growLeft h A) =
    -(∑ c, (-(leftKernel two_pos h (m 0))) a c * coeff (siteBasis two_pos) (labels c (Fin.tail m) b) A)
  rw [Highest.left_coeff two_pos h A m a b]
  simp [Matrix.neg_apply, Finset.sum_neg_distrib]

private lemma read1_growRight {n : ℕ} (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h)
    (A : Op (Fin 2) (Fin (n + 2))) :
    read1 (growRight h A) = (altExtensions h strict inj).right n (read1 A) := by
  funext _ m a b
  exact Highest.right_coeff two_pos h A m a b


private def replaceChain {A : Type*} [LieRing A] (h g : ℕ → A) (i : ℕ) : ℕ → ℕ → A
  | 0, _ => g i
  | n + 1, s =>
    if s ≤ n then ⁅replaceChain h g i n s, h (i + n + 1)⁆
    else ⁅chain h i n, g (i + n + 1)⁆

private lemma replaceChain_right {A : Type*} [LieRing A] (h g : ℕ → A) (i n s : ℕ) (hs : s ≤ n) :
    replaceChain h g i (n + 1) s = ⁅replaceChain h g i n s, h (i + n + 1)⁆ := by
  simp [replaceChain, hs]

private lemma replaceChain_left {A : Type*} [LieRing A] (h g : ℕ → A) (i n s : ℕ)
    (hs1 : 1 ≤ s) (hsn : s ≤ n + 1)
    (sep : Separated h i (n + 1))
    (sepHG : ∀ a b, i ≤ a → a + 2 ≤ b → b ≤ i + (n + 1) → ⁅h a, g b⁆ = 0) :
    replaceChain h g i (n + 1) s = ⁅h i, replaceChain h g (i + 1) n (s - 1)⁆ := by
  induction n generalizing s with
  | zero =>
    have hs : s = 1 := by omega
    subst hs
    simp [replaceChain, chain]
  | succ n ih =>
    by_cases hle : s ≤ n + 1
    · rw [replaceChain_right h g i (n + 1) s hle,
        ih s hs1 hle (sep.sub le_rfl (by omega))
          (fun a b ha hab hb => sepHG a b ha hab (by omega))]
      have hfar : ⁅h i, h (i + (n + 1) + 1)⁆ = 0 := sep i (i + (n + 1) + 1) le_rfl (by omega) (by omega)
      rw [lie_lie, hfar, lie_zero, sub_zero]
      have hle' : s - 1 ≤ n := by omega
      rw [replaceChain_right h g (i + 1) n (s - 1) hle']
      have hidx : i + (n + 1) + 1 = i + 1 + n + 1 := by omega
      rw [hidx]
    · have hsn' : s = n + 2 := by omega
      subst hsn'
      have hnot : ¬ (n + 2 ≤ n + 1) := by omega
      simp only [replaceChain, hnot, ite_false]
      rw [chain_left i n (sep.sub le_rfl (by omega))]
      have hfar : ⁅h i, g (i + (n + 1) + 1)⁆ = 0 := sepHG i (i + (n + 1) + 1) le_rfl (by omega) (by omega)
      rw [lie_lie, hfar, lie_zero, sub_zero]
      have hsub : n + 2 - 1 = n + 1 := by omega
      have hidx : i + (n + 1) + 1 = i + 1 + n + 1 := by omega
      rw [hsub, hidx]
      have hnot' : ¬ (n + 1 ≤ n) := by omega
      simp only [hnot', ite_false]

private lemma replaceChain_sum {A : Type*} [LieRing A] (h g : ℕ → A) (S : A) (i n : ℕ)
    (hderiv : ∀ s ≤ n, ⁅S, h (i + s)⁆ = g (i + s)) :
    ⁅S, chain h i n⁆ = ∑ s : Fin (n + 1), replaceChain h g i n s.val := by
  induction n with
  | zero =>
    simpa [chain, replaceChain] using hderiv 0 le_rfl
  | succ n ih =>
    rw [chain, leibniz_lie, ih (fun s hs => hderiv s (by omega)),
      show i + n + 1 = i + (n + 1) by omega, hderiv (n + 1) le_rfl, sum_lie]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      simp [replaceChain, Nat.le_of_lt_succ s.isLt, Nat.add_assoc]
    · simp [replaceChain, Nat.add_assoc]

private noncomputable def zDiffBond (h : Op (Fin 2) (Fin 2)) : Op (Fin 2) (Fin 2) :=
  ⁅Op.site Pauli.Z.matrix (0 : Fin 2) - Op.site Pauli.Z.matrix (1 : Fin 2), h⁆

private noncomputable def stagBond (h : Op (Fin 2) (Fin 2)) (k s : ℕ) : Op (Fin 2) (Fin k) :=
  if hs : s + 2 ≤ k then ((-1 : ℂ) ^ s) • Op.embed (within s hs) (zDiffBond h) else 0

private lemma embed_stagBond (h : Op (Fin 2) (Fin 2)) (p k m s : ℕ) (fit : p + k ≤ m)
    (hs : s + 2 ≤ k) :
    Op.embed (within p fit) (stagBond h k s) =
      ((-1 : ℂ) ^ p) • stagBond h m (p + s) := by
  have hps : p + s + 2 ≤ m := by omega
  simp only [stagBond, hs, hps, dite_true, Op.embed_smul, embed_within_within, smul_smul, pow_add]
  congr 1
  have hsq : (-1 : ℂ) ^ p * (-1 : ℂ) ^ p = 1 := by rw [← mul_pow]; norm_num
  calc
    (-1 : ℂ) ^ s = 1 * (-1 : ℂ) ^ s := (one_mul _).symm
    _ = (-1 : ℂ) ^ p * (-1 : ℂ) ^ p * (-1 : ℂ) ^ s := by rw [hsq]
    _ = (-1 : ℂ) ^ p * ((-1 : ℂ) ^ p * (-1 : ℂ) ^ s) := by ring

private lemma separated_bond_stagBond (h : Op (Fin 2) (Fin 2)) (k a b : ℕ) (hab : a + 2 ≤ b) :
    ⁅bond h k a, stagBond h k b⁆ = 0 := by
  unfold bond stagBond
  split_ifs with ha hb
  · rw [lie_smul]
    have hdisj : ∀ (i j : Fin 2), within a ha i ≠ within b hb j := by
      intro i j heq
      have hv := congrArg Fin.val heq
      have h1 : (within a ha i).val = a + i.val := by simp [within]
      have h2 : (within b hb j).val = b + j.val := by simp [within]
      omega
    rw [(Results.XXZ.NoHigherLocalCharges.ZeroField.commute_embed_of_disjoint _ _ hdisj _ _).lie_eq,
      smul_zero]
  · simp
  · simp
  · simp

private lemma lie_stagOp_bond (h : Op (Fin 2) (Fin 2)) (k s : ℕ) (hs : s + 2 ≤ k) :
    ⁅stagOp k, bond h k s⁆ = stagBond h k s := by
  classical
  let e := within s hs
  unfold stagOp bond stagBond
  simp only [hs, dite_true, sum_lie]
  have hsub : ∑ a : Fin k, ⁅((-1 : ℂ) ^ a.val) • Op.site Pauli.Z.matrix a, Op.embed e h⁆ =
      ∑ a ∈ Finset.univ.image e, ⁅((-1 : ℂ) ^ a.val) • Op.site Pauli.Z.matrix a, Op.embed e h⁆ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ hmiss => ?_
    rw [smul_lie, (commute_site_embed e a (fun b hb => hmiss (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)) _ _).lie_eq,
      smul_zero]
  rw [hsub, Finset.sum_image e.injective.injOn, Fin.sum_univ_two]
  have he0 : (e 0).val = s := by simp [e, within]
  have he1 : (e 1).val = s + 1 := by simp [e, within]
  rw [he0, he1, ← embed_site_eq e 0, ← embed_site_eq e 1, smul_lie, smul_lie,
    pow_succ, mul_neg_one, neg_smul, ← sub_eq_add_neg, ← smul_sub, ← sub_lie,
    ← Op.embed_sub, ← Results.XXZ.NoHigherLocalCharges.ZeroField.embed_lie, zDiffBond]

private noncomputable def stagReplace (h : Op (Fin 2) (Fin 2)) (n s : ℕ) :
    Op (Fin 2) (Fin (n + 2)) :=
  replaceChain (bond h (n + 2)) (stagBond h (n + 2)) 0 n s

private lemma embed_chain_within (h : Op (Fin 2) (Fin 2)) (p k m i n : ℕ)
    (fit : p + k ≤ m) (hbound : i + (n + 2) ≤ k) :
    Op.embed (within p fit) (chain (bond h k) i n) = chain (bond h m) (p + i) n := by
  induction n with
  | zero =>
    have h1 : i + 2 ≤ k := by omega
    have h2 : p + i + 2 ≤ m := by omega
    simp only [chain, bond, h1, h2, dite_true, embed_within_within]
  | succ r ihr =>
    rw [chain, Results.XXZ.NoHigherLocalCharges.ZeroField.embed_lie, ihr (by omega)]
    have h1 : i + r + 1 + 2 ≤ k := by omega
    have h2 : p + i + r + 1 + 2 ≤ m := by omega
    simp only [chain, bond, h1, h2, dite_true, embed_within_within,
      show p + (i + r + 1) = p + i + r + 1 by omega]

private lemma embed_replaceChain (h : Op (Fin 2) (Fin 2)) (p k m i n s : ℕ)
    (fit : p + k ≤ m) (hbound : i + (n + 2) ≤ k) :
    Op.embed (within p fit) (replaceChain (bond h k) (stagBond h k) i n s) =
      ((-1 : ℂ) ^ p) • replaceChain (bond h m) (stagBond h m) (p + i) n s := by
  induction n generalizing s with
  | zero =>
    simpa only [replaceChain] using embed_stagBond h p k m i fit (by omega)
  | succ n ih =>
    unfold replaceChain
    split_ifs with hs
    · rw [Results.XXZ.NoHigherLocalCharges.ZeroField.embed_lie, ih s (by omega)]
      have h1 : i + n + 1 + 2 ≤ k := by omega
      have h2 : p + i + n + 1 + 2 ≤ m := by omega
      have hbond : Op.embed (within p fit) (bond h k (i + n + 1)) = bond h m (p + i + n + 1) := by
        simp only [bond, h1, h2, dite_true, embed_within_within,
          show p + (i + n + 1) = p + i + n + 1 by omega]
      rw [hbond, smul_lie]
    · rw [Results.XXZ.NoHigherLocalCharges.ZeroField.embed_lie,
        embed_chain_within h p k m i n fit (by omega),
        embed_stagBond h p k m (i + n + 1) fit (by omega), lie_smul,
        show p + (i + n + 1) = p + i + n + 1 by omega]

private lemma stagReplace_sum (h : Op (Fin 2) (Fin 2)) (n : ℕ) :
    ⁅stagOp (n + 2), string h n⁆ = ∑ s : Fin (n + 1), stagReplace h n s.val := by
  unfold string stagReplace
  exact replaceChain_sum (bond h (n + 2)) (stagBond h (n + 2)) (stagOp (n + 2)) 0 n
    (fun s hs => by simpa only [Nat.zero_add] using lie_stagOp_bond h (n + 2) s (by omega))

private lemma stagReplace_right (h : Op (Fin 2) (Fin 2)) (n s : ℕ) (hs : s ≤ n) :
    stagReplace h (n + 1) s = growRight h (stagReplace h n s) := by
  unfold stagReplace growRight
  rw [replaceChain_right _ _ 0 n s hs,
    embed_replaceChain h 0 (n + 2) (n + 3) 0 n s (by omega) (by omega)]
  simp only [pow_zero, one_smul, Nat.zero_add, bond, show n + 1 + 2 ≤ n + 3 by omega, dite_true]

private lemma stagReplace_left (h : Op (Fin 2) (Fin 2)) (n s : ℕ) (hs : s ≤ n) :
    stagReplace h (n + 1) (s + 1) = -growLeft h (stagReplace h n s) := by
  unfold stagReplace growLeft
  have sep : Separated (bond h (n + 3)) 0 (n + 1) := by
    intro a b _ hab _
    unfold bond
    split_ifs with ha hb
    · exact (Results.XXZ.NoHigherLocalCharges.ZeroField.commute_embed_of_disjoint _ _
        (fun i j heq => by
          have hv := congrArg Fin.val heq
          have h1 : (within a ha i).val = a + i.val := by simp [within]
          have h2 : (within b hb j).val = b + j.val := by simp [within]
          omega) _ _).lie_eq
    · simp
    · simp
    · simp
  rw [replaceChain_left _ _ 0 n (s + 1) (by omega) (by omega) sep
    (fun a b _ hab _ => separated_bond_stagBond h (n + 3) a b hab)]
  rw [embed_replaceChain h 1 (n + 2) (n + 3) 0 n s (by omega) (by omega)]
  simp only [pow_one, neg_one_smul, lie_neg, neg_neg, Nat.add_zero, Nat.add_sub_cancel,
    bond, show 0 + 2 ≤ n + 3 by omega, dite_true]

private noncomputable def stagInsertions (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h) :
    (altExtensions h strict inj).Insertions where
  value n s := read1 (stagReplace h (n + 1) s)
  right n s before := by
    rw [stagReplace_right h (n + 1) s (by omega), read1_growRight]
  left n s after stop := by
    rw [stagReplace_left h (n + 1) s stop, map_neg, read1_growLeft, neg_neg]
  middle := by
    have hr : stagReplace h 2 1 = growRight h (stagReplace h 1 1) :=
      stagReplace_right h 1 1 le_rfl
    have hl : stagReplace h 2 1 = -growLeft h (stagReplace h 1 0) :=
      stagReplace_left h 1 0 (by omega)
    rw [← map_add]
    have hsum : stagReplace h 2 1 + stagReplace h 2 1 =
        growRight h (stagReplace h 1 1) + -growLeft h (stagReplace h 1 0) := by
      conv_lhs => lhs; rw [hr]
      conv_lhs => rhs; rw [hl]
    rw [hsum, map_add, map_neg, read1_growRight, read1_growLeft, neg_neg]

private lemma stag_class (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h) (n : ℕ) :
    ((altExtensions h strict inj).corrections n).mkQ
      (read1 ⁅stagOp (n + 3), string h (n + 1)⁆) =
        ∑ s : Fin (n + 2), (stagInsertions h strict inj).atOrder n s.val := by
  rw [stagReplace_sum h (n + 1), map_sum, map_sum]
  rfl

/-! ### Three-site witness separating `stagInsertions.base` from `im(growRight + growLeft)` -/


private lemma trace_word (a b c : Pauli) :
    (word a b c).trace = if a = .I ∧ b = .I ∧ c = .I then 8 else 0 := by
  have htr : ∀ p : Pauli, p.matrix.trace = if p = .I then 2 else 0 := by
    intro p; cases p <;> simp [Pauli.matrix, Matrix.trace, Fin.sum_univ_two]
  have hprod : (word a b c).trace = a.matrix.trace * b.matrix.trace * c.matrix.trace := by
    change (Op.tensor ![a.matrix, b.matrix, c.matrix]).trace = _
    rw [tensor_trace, Fin.prod_univ_three]
    rfl
  rw [hprod, htr a, htr b, htr c]
  cases a <;> cases b <;> cases c <;> norm_num

private lemma trace_word_strict_zero {a b c : Pauli} (ha : a ≠ .I) (hc : c ≠ .I)
    {B : Op (Fin 2) (Fin 3)} (hB : read1 B = 0) :
    (word a b c * B).trace = 0 := by
  rw [← reconstruct (siteBasis two_pos) B, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul]
  have htr_pauli (p : Pauli) (hp : p ≠ .I) : p.matrix.trace = 0 := by
    cases p <;> simp_all [Pauli.matrix, Matrix.trace, Fin.sum_univ_two]
  cases hw0 : w 0 with
  | inl u0 =>
    cases u0
    suffices h0 : (word a b c * LocalCoordinates.word (siteBasis two_pos) w).trace = 0 by
      rw [h0, smul_zero]
    have hmul : word a b c * LocalCoordinates.word (siteBasis two_pos) w =
        Op.tensor (fun i : Fin 3 => (![a, b, c] i).matrix * siteBasis two_pos (w i)) := by
      unfold word PauliWord.matrix PauliString.toOp LocalCoordinates.word
      rw [Op.tensor_mul]
    rw [hmul, tensor_trace, Fin.prod_univ_three, hw0, siteBasis_unit]
    simp [htr_pauli a ha]
  | inr a0 =>
    cases hw2 : w (Fin.last 2) with
    | inl u2 =>
      cases u2
      suffices h0 : (word a b c * LocalCoordinates.word (siteBasis two_pos) w).trace = 0 by
        rw [h0, smul_zero]
      have hmul : word a b c * LocalCoordinates.word (siteBasis two_pos) w =
          Op.tensor (fun i : Fin 3 => (![a, b, c] i).matrix * siteBasis two_pos (w i)) := by
        unfold word PauliWord.matrix PauliString.toOp LocalCoordinates.word
        rw [Op.tensor_mul]
      rw [hmul, tensor_trace, Fin.prod_univ_three]
      change (a.matrix * siteBasis two_pos (w 0)).trace *
        (b.matrix * siteBasis two_pos (w 1)).trace *
        (c.matrix * siteBasis two_pos (w (Fin.last 2))).trace = 0
      rw [hw2, siteBasis_unit, mul_one, htr_pauli c hc, mul_zero]
    | inr c2 =>
      have hcoeff := congrFun (congrFun (congrFun (congrFun hB ()) (Fin.init (Fin.tail w))) a0) c2
      change coeff (siteBasis two_pos) (labels a0 (Fin.init (Fin.tail w)) c2) B = 0 at hcoeff
      rw [labels_eq hw0 hw2] at hcoeff
      rw [hcoeff, zero_smul]

private noncomputable def testStag : Op (Fin 2) (Fin 3) :=
  word .X .X .Z + word .Y .Y .Z - word .Z .X .X - word .Z .Y .Y

private lemma trace_testStag_zero {B : Op (Fin 2) (Fin 3)} (hB : read1 B = 0) :
    (testStag * B).trace = 0 := by
  unfold testStag
  simp only [add_mul, sub_mul, Matrix.trace_add, Matrix.trace_sub]
  rw [trace_word_strict_zero (by decide) (by decide) hB,
    trace_word_strict_zero (by decide) (by decide) hB,
    trace_word_strict_zero (by decide) (by decide) hB,
    trace_word_strict_zero (by decide) (by decide) hB]
  ring

private lemma embed_within0_w2 (h : 0 + 2 ≤ 3) (a b : Pauli) :
    Op.embed (within 0 h) (PauliWord.matrix ![a, b]) = word a b .I := by
  refine PauliWord.embed_matrix _ ![a, b] ![a, b, .I] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · exact absurd ⟨0, rfl⟩ hi
    · exact absurd ⟨1, rfl⟩ hi
    · rfl

private lemma embed_within1_w2 (h : 1 + 2 ≤ 3) (a b : Pauli) :
    Op.embed (within 1 h) (PauliWord.matrix ![a, b]) = word .I a b := by
  refine PauliWord.embed_matrix _ ![a, b] ![.I, a, b] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · rfl
    · exact absurd ⟨0, rfl⟩ hi
    · exact absurd ⟨1, rfl⟩ hi

private lemma growRight_w2 (Δ : ℝ) (p q : Pauli) :
    growRight (density Δ) (PauliWord.matrix ![p, q]) =
      ⁅word p q .I, word .I .X .X + word .I .Y .Y + (Δ : ℂ) • word .I .Z .Z⁆ := by
  have hbp (a : Pauli) : bondPair a = PauliWord.matrix ![a, a] :=
    congrArg PauliWord.matrix (funext fun i => by fin_cases i <;> rfl)
  change ⁅Op.embed (within 0 (by decide : 0 + 2 ≤ 3)) (PauliWord.matrix ![p, q]),
      Op.embed (within 1 (by decide : 1 + 2 ≤ 3)) (density Δ)⁆ = _
  unfold density
  simp only [hbp, Op.embed_add, Op.embed_smul, embed_within0_w2, embed_within1_w2]

private lemma growLeft_w2 (Δ : ℝ) (p q : Pauli) :
    growLeft (density Δ) (PauliWord.matrix ![p, q]) =
      ⁅word .X .X .I + word .Y .Y .I + (Δ : ℂ) • word .Z .Z .I, word .I p q⁆ := by
  have hbp (a : Pauli) : bondPair a = PauliWord.matrix ![a, a] :=
    congrArg PauliWord.matrix (funext fun i => by fin_cases i <;> rfl)
  change ⁅Op.embed (within 0 (by decide : 0 + 2 ≤ 3)) (density Δ),
      Op.embed (within 1 (by decide : 1 + 2 ≤ 3)) (PauliWord.matrix ![p, q])⁆ = _
  unfold density
  simp only [hbp, Op.embed_add, Op.embed_smul, embed_within0_w2, embed_within1_w2]

private lemma trace_testStag_grow_basis (Δ : ℝ) (p q : Pauli) :
    (testStag * (growRight (density Δ) (PauliWord.matrix ![p, q]) +
      growLeft (density Δ) (PauliWord.matrix ![p, q]))).trace = 0 := by
  rw [growRight_w2, growLeft_w2]
  unfold testStag
  simp only [Ring.lie_def, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    word_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, trace_word]
  cases p <;> cases q <;>
    (simp only [Pauli.phase, Pauli.combine, smul_eq_mul]; norm_num)

private lemma mem_span_pauli2 (A : Op (Fin 2) (Fin 2)) :
    A ∈ Submodule.span ℂ (Set.range (fun pq : Pauli × Pauli => PauliWord.matrix ![pq.1, pq.2])) := by
  have hmat (M : Matrix (Fin 2) (Fin 2) ℂ) :
      M = ((M 0 0 + M 1 1) / 2) • Pauli.I.matrix + ((M 0 1 + M 1 0) / 2) • Pauli.X.matrix +
        (Complex.I * (M 0 1 - M 1 0) / 2) • Pauli.Y.matrix + ((M 0 0 - M 1 1) / 2) • Pauli.Z.matrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pauli.matrix] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  have htensor (M N : Matrix (Fin 2) (Fin 2) ℂ) :
      Op.tensor ![M, N] ∈ Submodule.span ℂ
        (Set.range (fun pq : Pauli × Pauli => PauliWord.matrix ![pq.1, pq.2])) := by
    have hadd_l (X Y Z : Matrix (Fin 2) (Fin 2) ℂ) :
        Op.tensor ![X + Y, Z] = Op.tensor ![X, Z] + Op.tensor ![Y, Z] := by
      ext s t; simp [Op.tensor_apply, Fin.prod_univ_two, add_mul]
    have hsmul_l (c : ℂ) (X Z : Matrix (Fin 2) (Fin 2) ℂ) :
        Op.tensor ![c • X, Z] = c • Op.tensor ![X, Z] := by
      ext s t; simp [Op.tensor_apply, Fin.prod_univ_two, mul_assoc]
    have hadd_r (X Y Z : Matrix (Fin 2) (Fin 2) ℂ) :
        Op.tensor ![X, Y + Z] = Op.tensor ![X, Y] + Op.tensor ![X, Z] := by
      ext s t; simp [Op.tensor_apply, Fin.prod_univ_two, mul_add]
    have hsmul_r (c : ℂ) (X Z : Matrix (Fin 2) (Fin 2) ℂ) :
        Op.tensor ![X, c • Z] = c • Op.tensor ![X, Z] := by
      ext s t; simp [Op.tensor_apply, Fin.prod_univ_two]; ring
    have hpair (p q : Pauli) : Op.tensor ![p.matrix, q.matrix] ∈
        Submodule.span ℂ (Set.range (fun pq : Pauli × Pauli => PauliWord.matrix ![pq.1, pq.2])) := by
      apply Submodule.subset_span
      exact ⟨(p, q), by unfold PauliWord.matrix PauliString.toOp; rfl⟩
    have hright (p : Pauli) : Op.tensor ![p.matrix, N] ∈
        Submodule.span ℂ (Set.range (fun pq : Pauli × Pauli => PauliWord.matrix ![pq.1, pq.2])) := by
      rw [hmat N]
      simp only [hadd_r, hsmul_r]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (hpair p .I)) (Submodule.smul_mem _ _ (hpair p .X)))
        (Submodule.smul_mem _ _ (hpair p .Y))) (Submodule.smul_mem _ _ (hpair p .Z))
    rw [hmat M]
    simp only [hadd_l, hsmul_l]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hright .I)) (Submodule.smul_mem _ _ (hright .X)))
      (Submodule.smul_mem _ _ (hright .Y))) (Submodule.smul_mem _ _ (hright .Z))
  rw [← reconstruct (siteBasis two_pos) A]
  refine Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ ?_
  have hw : LocalCoordinates.word (siteBasis two_pos) w =
      Op.tensor ![siteBasis two_pos (w 0), siteBasis two_pos (w 1)] := by
    unfold LocalCoordinates.word
    congr 1; funext i; fin_cases i <;> rfl
  rw [hw]
  exact htensor _ _

private lemma trace_testStag_grow (Δ : ℝ) (A : Op (Fin 2) (Fin 2)) :
    (testStag * (growRight (density Δ) A + growLeft (density Δ) A)).trace = 0 := by
  induction mem_span_pauli2 A using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨p, q⟩, rfl⟩ := hx
    exact trace_testStag_grow_basis Δ p q
  | zero => simp [growRight, growLeft]
  | add x y _ _ hx hy =>
    simp only [growRight, growLeft, Op.embed_add, add_lie, lie_add] at hx hy ⊢
    have hsplit : testStag * ((⁅Op.embed (within 0 (by decide : 0 + 2 ≤ 3)) x,
          Op.embed (within 1 (by decide : 1 + 2 ≤ 3)) (density Δ)⁆ +
        ⁅Op.embed (within 0 (by decide : 0 + 2 ≤ 3)) y,
          Op.embed (within 1 (by decide : 1 + 2 ≤ 3)) (density Δ)⁆) +
        (⁅Op.embed (within 0 (by decide : 0 + 2 ≤ 3)) (density Δ),
          Op.embed (within 1 (by decide : 1 + 2 ≤ 3)) x⁆ +
        ⁅Op.embed (within 0 (by decide : 0 + 2 ≤ 3)) (density Δ),
          Op.embed (within 1 (by decide : 1 + 2 ≤ 3)) y⁆)) =
      testStag * (⁅Op.embed (within 0 (by decide : 0 + 2 ≤ 3)) x,
          Op.embed (within 1 (by decide : 1 + 2 ≤ 3)) (density Δ)⁆ +
        ⁅Op.embed (within 0 (by decide : 0 + 2 ≤ 3)) (density Δ),
          Op.embed (within 1 (by decide : 1 + 2 ≤ 3)) x⁆) +
      testStag * (⁅Op.embed (within 0 (by decide : 0 + 2 ≤ 3)) y,
          Op.embed (within 1 (by decide : 1 + 2 ≤ 3)) (density Δ)⁆ +
        ⁅Op.embed (within 0 (by decide : 0 + 2 ≤ 3)) (density Δ),
          Op.embed (within 1 (by decide : 1 + 2 ≤ 3)) y⁆) := by
      rw [← mul_add]; congr 1; abel
    rw [hsplit, Matrix.trace_add, hx, hy, add_zero]
  | smul c x _ hx =>
    simp only [growRight, growLeft, Op.embed_smul, smul_lie, lie_smul] at hx ⊢
    rw [← smul_add, Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

private lemma trace_testStag_base (Δ : ℝ) :
    (testStag * ⁅stagOp 3, string (density Δ) 1⁆).trace = 256 * (Δ : ℂ) := by
  have hbp (a : Pauli) : bondPair a = PauliWord.matrix ![a, a] :=
    congrArg PauliWord.matrix (funext fun i => by fin_cases i <;> rfl)
  have hstr : string (density Δ) 1 =
      ⁅Op.embed (within 0 (by decide : 0 + 2 ≤ 3)) (density Δ),
        Op.embed (within 1 (by decide : 1 + 2 ≤ 3)) (density Δ)⁆ := by
    simp [string, chain, bond]
  have hstag : stagOp 3 = word .Z .I .I - word .I .Z .I + word .I .I .Z := by
    unfold stagOp
    rw [Fin.sum_univ_three]
    have s0 : Op.site Pauli.Z.matrix (0 : Fin 3) = word .Z .I .I := by
      rw [Op.site, word, PauliWord.matrix, PauliString.toOp]; congr 1; funext i; fin_cases i <;> rfl
    have s1 : Op.site Pauli.Z.matrix (1 : Fin 3) = word .I .Z .I := by
      rw [Op.site, word, PauliWord.matrix, PauliString.toOp]; congr 1; funext i; fin_cases i <;> rfl
    have s2 : Op.site Pauli.Z.matrix (2 : Fin 3) = word .I .I .Z := by
      rw [Op.site, word, PauliWord.matrix, PauliString.toOp]; congr 1; funext i; fin_cases i <;> rfl
    rw [s0, s1, s2]
    simp [pow_zero, pow_one, sub_eq_add_neg]
  rw [hstr, hstag]
  unfold testStag density
  simp only [hbp, Op.embed_add, Op.embed_smul, embed_within0_w2, embed_within1_w2,
    Ring.lie_def, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    word_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, trace_word,
    Pauli.phase, Pauli.combine]
  simp only [smul_eq_mul]
  norm_num
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma stag_base_ne_zero {Δ : ℝ} (hΔ : Δ ≠ 0) :
    (stagInsertions (density Δ) (density_isStrictPart Δ) (density_injective hΔ)).base ≠ 0 := by
  let h := density Δ
  let T := altExtensions h (density_isStrictPart Δ) (density_injective hΔ)
  let F := stagInsertions h (density_isStrictPart Δ) (density_injective hΔ)
  have hcls : (T.corrections 0).mkQ (read1 ⁅stagOp 3, string h 1⁆) = F.base := by
    simpa [F, Extensions.Insertions.base, Fin.sum_univ_two] using
      stag_class h (density_isStrictPart Δ) (density_injective hΔ) 0
  intro hzero
  rw [← hcls] at hzero
  change Submodule.Quotient.mk _ = 0 at hzero
  rw [Submodule.Quotient.mk_eq_zero] at hzero
  obtain ⟨X, hX⟩ := hzero
  let A : Op (Fin 2) (Fin 2) := realize two_pos (fun _ : Fin 1 => X ()) 0
  have hreadA : read1 A = X := by
    funext _ m a b
    have := congrFun (congrFun (congrFun (congrFun (read_realize two_pos (fun _ : Fin 1 => X ())) 0) m) a) b
    exact this
  have hdiff : read1 (growRight h A + growLeft h A - ⁅stagOp 3, string h 1⁆) = 0 := by
    rw [map_sub, map_add,
      read1_growRight h (density_isStrictPart Δ) (density_injective hΔ),
      read1_growLeft h (density_isStrictPart Δ) (density_injective hΔ),
      hreadA, ← sub_eq_add_neg]
    exact sub_eq_zero.mpr hX
  have htr := trace_testStag_zero hdiff
  rw [mul_sub, Matrix.trace_sub, trace_testStag_grow Δ A, trace_testStag_base Δ, zero_sub,
    neg_eq_zero] at htr
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  exact mul_ne_zero (by norm_num) hΔc htr

private lemma stag_obstruction_ne_zero {Δ : ℝ} (hΔ : Δ ≠ 0) (n : ℕ) :
    ((altExtensions (density Δ) (density_isStrictPart Δ) (density_injective hΔ)).corrections n).mkQ
      (read1 ⁅stagOp (n + 3), string (density Δ) (n + 1)⁆) ≠ 0 := by
  let h := density Δ
  let T := altExtensions h (density_isStrictPart Δ) (density_injective hΔ)
  let F := stagInsertions h (density_isStrictPart Δ) (density_injective hΔ)
  intro zero
  rw [stag_class h (density_isStrictPart Δ) (density_injective hΔ) n] at zero
  have scaled := F.sum_obstruction n
  change (∑ s : Fin (n + 2), F.atOrder n s.val) = 0 at zero
  rw [zero, add_zero] at scaled
  have vanished : T.iteratedProlong n F.base = 0 := by
    have e : ((n + 2 : ℕ) : ℂ) • T.iteratedProlong n F.base = 0 := by
      rw [Nat.cast_smul_eq_nsmul]
      exact scaled.symm
    exact (smul_eq_zero.mp e).resolve_left (by exact_mod_cast (show n + 2 ≠ 0 by omega))
  exact stag_base_ne_zero hΔ (T.iteratedProlong_injective n (by rwa [map_zero]))



/-! ### Open-chain XXZ staggered-field Hamiltonian, commutator, and range reduction -/

private lemma openProductSum_eq_assembleOpen {N : ℕ} (h₂ : 2 ≤ N) (a : Pauli) :
    Chain.productSum .openFree N ![a.matrix, a.matrix] =
      assembleOpen h₂ (fun _ => bondPair a) := by
  classical
  unfold Chain.productSum assembleOpen
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Boundary.starts]
  let e : Fin (N - 2 + 1) ↪ Fin N := ⟨fun s => ⟨s.val, by omega⟩,
    fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hfilt : Finset.univ.filter (fun j : Fin N => j.val + 2 ≤ N) = Finset.univ.image e := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
    · rintro ⟨s, rfl⟩; change s.val + 2 ≤ N; omega
  rw [hfilt, Finset.sum_image e.injective.injOn]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← embed_bondPair h₂ (e s) a, shift_eq_within h₂ (e s) (by change s.val + 2 ≤ N; omega)]
  rfl

private lemma openXXZ_hamiltonian_eq {p : XXZ.Parameters} {hs : ℝ} {N : ℕ}
    (h₂ : 2 ≤ N) (hfield : ∀ j : Fin N, p.h N j = (-1) ^ j.val * hs) :
    XXZ.hamiltonian .openFree p N =
      assembleOpen h₂ (fun _ => density p.Δ) + stagField N hs := by
  unfold XXZ.hamiltonian stagField
  rw [openProductSum_eq_assembleOpen h₂ .X, openProductSum_eq_assembleOpen h₂ .Y,
    openProductSum_eq_assembleOpen h₂ .Z]
  have hsum : assembleOpen h₂ (fun _ => bondPair .X) + assembleOpen h₂ (fun _ => bondPair .Y) +
      (p.Δ : ℂ) • assembleOpen h₂ (fun _ => bondPair .Z) =
      assembleOpen h₂ (fun _ => density p.Δ) := by
    rw [← map_smul, ← map_add, ← map_add]
    rfl
  rw [hsum]
  congr 1
  have hstarts1 : Boundary.openFree.starts N 1 = Finset.univ := by
    ext j
    simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [hstarts1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hfield j]
  push_cast
  rfl

private lemma stagField_mem_rangeOpen_one (N : ℕ) (hs : ℝ) :
    stagField N hs ∈ Chain.rangeLE (Fin 2) .openFree N 1 := by
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  have hj : j.val + 1 ≤ N := by omega
  have hsite : Op.site Pauli.Z.matrix j =
      Op.embed (within j.val hj) (Op.site Pauli.Z.matrix (0 : Fin 1)) :=
    (embed_site_eq (within j.val hj) (0 : Fin 1) Pauli.Z.matrix).symm
  rw [hsite]
  exact embed_within_mem_rangeOpen le_rfl j.val hj _

private lemma openXXZ_hamiltonian_isHermitian (p : XXZ.Parameters) {N : ℕ} (h₂ : 2 ≤ N) :
    (XXZ.hamiltonian .openFree p N).IsHermitian := by
  unfold XXZ.hamiltonian
  have hprod (a : Pauli) :
      (Chain.productSum .openFree N ![a.matrix, a.matrix]).IsHermitian := by
    rw [Chain.productSum, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (Chain.productAt ![a.matrix, a.matrix] j).IsHermitian
    rw [← embed_bondPair h₂ j a]
    have hb : (bondPair a).IsHermitian := PauliString.toOp_isHermitian _
    rw [Matrix.IsHermitian, Op.embed_conjTranspose, hb.eq]
  have hZ : (∑ j ∈ Boundary.openFree.starts N 1,
      (p.h N j : ℂ) • Op.site Pauli.Z.matrix j).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsite : (Op.site Pauli.Z.matrix j).IsHermitian := by
      rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
      congr 1; funext k
      by_cases hk : k = j
      · subst hk; simp [(Pauli.matrix_isHermitian .Z).eq]
      · simp [Function.update_of_ne hk]
    rw [Matrix.conjTranspose_smul, hsite.eq, Complex.star_def, Complex.conj_ofReal]
  have hΔ : ((p.Δ : ℂ) • Chain.productSum .openFree N ![Pauli.matrix .Z, Pauli.matrix .Z]).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (hprod .Z).eq, Complex.star_def,
      Complex.conj_ofReal]
  exact (((hprod .X).add (hprod .Y)).add hΔ).add hZ

private lemma lie_stagField_embed_within {k N : ℕ} (s : ℕ) (hsk : s + k ≤ N) (hs : ℝ)
    (A : Op (Fin 2) (Fin k)) :
    ⁅stagField N hs, Op.embed (within s hsk) A⁆ =
      Op.embed (within s hsk) ((((-1 : ℂ) ^ s) * (hs : ℂ)) • ⁅stagOp k, A⁆) := by
  classical
  let e := within s hsk
  unfold stagField
  rw [sum_lie]
  have hsub : ∑ j : Fin N, ⁅(((-1 : ℂ) ^ j.val) * (hs : ℂ)) • Op.site Pauli.Z.matrix j, Op.embed e A⁆ =
      ∑ j ∈ Finset.univ.image e,
        ⁅(((-1 : ℂ) ^ j.val) * (hs : ℂ)) • Op.site Pauli.Z.matrix j, Op.embed e A⁆ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hmiss => ?_
    rw [smul_lie, (commute_site_embed e j
      (fun a ha => hmiss (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)) _ _).lie_eq,
      smul_zero]
  rw [hsub, Finset.sum_image e.injective.injOn, stagOp, sum_lie, Op.embed_smul, Op.embed_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_lie, smul_lie, Op.embed_smul, ← embed_site_eq e a,
    ← Results.XXZ.NoHigherLocalCharges.ZeroField.embed_lie, smul_smul]
  congr 1
  have hval : (e a).val = s + a.val := rfl
  rw [hval, pow_add]
  ring

private lemma openXXZ_lie_assembleOpen {p : XXZ.Parameters} {hs : ℝ}
    {n N : ℕ} (hN : n + 3 ≤ N) (hfield : ∀ j : Fin N, p.h N j = (-1) ^ j.val * hs)
    (A : OpenDensity N (n + 2)) :
    ⁅XXZ.hamiltonian .openFree p N, assembleOpen (by omega : n + 2 ≤ N) A⁆ =
      assembleOpen hN (fun r => growLeft (density p.Δ) (A ⟨r.val + 1, by omega⟩) -
        growRight (density p.Δ) (A ⟨r.val, by omega⟩)) +
      assembleOpen (by omega : n + 2 ≤ N) (fun s => internalBracket (density p.Δ) (A s) +
        (((-1 : ℂ) ^ s.val) * (hs : ℂ)) • ⁅stagOp (n + 2), A s⁆) := by
  let h := density p.Δ
  rw [openXXZ_hamiltonian_eq (by omega : 2 ≤ N) hfield, add_lie]
  change ⁅assembleOpen (by omega : 2 ≤ N) (fun _ => h),
      ∑ s : Fin (N - (n + 2) + 1), Op.embed (within s.val (by omega)) (A s)⁆ +
    ⁅stagField N hs,
      ∑ s : Fin (N - (n + 2) + 1), Op.embed (within s.val (by omega)) (A s)⁆ = _
  rw [lie_sum, lie_sum]
  simp_rw [lie_openEx_embed hN h, lie_stagField_embed_within]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsumL : (∑ s : Fin (N - (n + 2) + 1),
      if hsL : 1 ≤ s.val then
        Op.embed (within (s.val - 1) (by omega : (s.val - 1) + (n + 3) ≤ N)) (growLeft h (A s))
      else 0) =
      ∑ r : Fin (N - (n + 3) + 1),
        Op.embed (within r.val (by omega : r.val + (n + 3) ≤ N)) (growLeft h (A ⟨r.val + 1, by omega⟩)) := by
    classical
    let e : Fin (N - (n + 3) + 1) ↪ Fin (N - (n + 2) + 1) :=
      ⟨fun r => ⟨r.val + 1, by omega⟩, fun a b heq => Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
    · rw [Finset.sum_image e.injective.injOn]
      refine Finset.sum_congr rfl fun r _ => ?_
      have he : e r = ⟨r.val + 1, by omega⟩ := rfl
      rw [he]
      simp only [show 1 ≤ r.val + 1 by omega, dite_true, Nat.add_sub_cancel]
    · intro s _ hmiss
      have hs0 : ¬ (1 ≤ s.val) := by
        intro h1
        exact hmiss (Finset.mem_image.mpr ⟨⟨s.val - 1, by omega⟩, Finset.mem_univ _,
          Fin.ext (by change (s.val - 1) + 1 = s.val; omega)⟩)
      simp [hs0]
  have hsumR : (∑ s : Fin (N - (n + 2) + 1),
      if hsR : s.val + (n + 3) ≤ N then
        Op.embed (within s.val hsR) (growRight h (A s))
      else 0) =
      ∑ r : Fin (N - (n + 3) + 1),
        Op.embed (within r.val (by omega : r.val + (n + 3) ≤ N)) (growRight h (A ⟨r.val, by omega⟩)) := by
    classical
    let e : Fin (N - (n + 3) + 1) ↪ Fin (N - (n + 2) + 1) :=
      ⟨fun r => ⟨r.val, by omega⟩, fun a b heq => Fin.ext (by simpa using congrArg Fin.val heq)⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
    · rw [Finset.sum_image e.injective.injOn]
      refine Finset.sum_congr rfl fun r _ => ?_
      have he : e r = ⟨r.val, by omega⟩ := rfl
      rw [he]
      simp only [show r.val + (n + 3) ≤ N by omega, dite_true]
    · intro s _ hmiss
      have hsr : ¬ (s.val + (n + 3) ≤ N) := by
        intro h1
        exact hmiss (Finset.mem_image.mpr ⟨⟨s.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hsr]
  rw [hsumL, hsumR]
  unfold assembleOpen
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Op.embed_sub, Op.embed_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  abel

private lemma altExtensions_right_eq (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h)
    (n : ℕ) (X : SingleTable n) :
    (altExtensions h strict inj).right n X = (singleExtensions h strict inj).right n X := rfl

private lemma altExtensions_left_eq (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h)
    (n : ℕ) (X : SingleTable n) :
    (altExtensions h strict inj).left n X = -((singleExtensions h strict inj).left n X) := by
  funext _ m a b
  change (∑ c, (-(leftKernel two_pos h (m 0))) a c * X () (Fin.tail m) c b) =
    -(∑ c, leftKernel two_pos h (m 0) a c * X () (Fin.tail m) c b)
  simp [Matrix.neg_apply, Finset.sum_neg_distrib]

private lemma open_conserved_drop_staggered {p : XXZ.Parameters} {hs : ℝ}
    (hhs : hs ≠ 0) (hΔ : p.Δ ≠ 0) {n N : ℕ} (room : 2 * (n + 4) ≤ N)
    (hfield : ∀ j : Fin N, p.h N j = (-1) ^ j.val * hs)
    (Q : Op (Fin 2) (Fin N)) (localQ : Q ∈ Chain.rangeLE (Fin 2) .openFree N (n + 3))
    (conserved : ⁅XXZ.hamiltonian .openFree p N, Q⁆ = 0) :
    Q ∈ Chain.rangeLE (Fin 2) .openFree N (n + 2) := by
  let h := density p.Δ
  let strict := density_isStrictPart p.Δ
  let inj := density_injective hΔ
  let T := singleExtensions h strict inj
  let Talt := altExtensions h strict inj
  let fits : n + 3 ≤ N := by omega
  let small : n + 2 ≤ N := by omega
  let big : n + 4 ≤ N := by omega
  have hdetA : (couplings (xxzSpinParam p.Δ)).det ≠ 0 := by
    change (Complex.ofRealHom.mapMatrix (xxzSpinParam p.Δ).J).det ≠ 0
    rw [← RingHom.map_det, xxzSpinParam_det]
    exact Complex.ofReal_ne_zero.mpr hΔ
  have unique_pair : ∀ X Y : SingleTable 0,
      T.right 0 X = T.left 0 Y → ∃ c : ℂ, X = c • read1 h ∧ Y = c • read1 h := by
    have hsp := open_unique_pair_of_rank_or_det (p := xxzSpinParam p.Δ)
      (by simpa only [bondDensity_xxzSpinParam] using strict)
      (by simpa only [bondDensity_xxzSpinParam] using inj)
      (fun X Y hXY => eq_smul_pair_of_det hdetA X Y hXY)
    simpa only [bondDensity_xxzSpinParam] using hsp
  obtain ⟨A, rfl⟩ := (mem_rangeOpen_iff_assembleOpen (by omega) fits Q).mp localQ
  -- Order `n + 4` equation
  have hord4 : assembleOpen big (fun r => growLeft h (A ⟨r.val + 1, by omega⟩) -
      growRight h (A ⟨r.val, by omega⟩)) ∈ Chain.rangeLE (Fin 2) .openFree N (n + 3) := by
    rw [openXXZ_lie_assembleOpen big hfield A] at conserved
    have heq := eq_neg_of_add_eq_zero_left conserved
    rw [heq]
    exact Submodule.neg_mem _ (assembleOpen_mem_range fits _)
  have hstep4 : ∀ r : Fin (N - (n + 3) + 1 - 1),
      T.right (n + 1) (read1 (A ⟨r.val, by omega⟩)) =
      T.left (n + 1) (read1 (A ⟨r.val + 1, by omega⟩)) := by
    have hall := (assembleOpen_lower (n := n + 2) (by omega) _).mp hord4
    intro r
    have hr := hall ⟨r.val, by omega⟩
    rw [map_sub, read1_growLeft_single h strict inj, read1_growRight_single h strict inj,
      sub_eq_zero] at hr
    exact hr.symm
  obtain ⟨c, hc⟩ := chain_multiple h strict inj unique_pair (n + 1) (N - (n + 3) + 1)
    (by omega) (fun s => read1 (A s)) hstep4
  -- Subtract `c • assembleOpen fits (fun _ => string h (n + 1))`
  let B : OpenDensity N (n + 3) := A - c • (fun _ => string h (n + 1))
  have hBzero : ∀ s, read1 (B s) = 0 := by
    intro s
    change read1 (A s - c • string h (n + 1)) = 0
    rw [map_sub, map_smul, read1_string_eq_iterated h strict inj (n + 1), hc s, sub_self]
  have hBsmall : assembleOpen fits B ∈ Chain.rangeLE (Fin 2) .openFree N (n + 2) :=
    (assembleOpen_lower (n := n + 1) (by omega) B).mpr hBzero
  obtain ⟨D, hD⟩ := (mem_rangeOpen_iff_assembleOpen (by omega) small _).mp hBsmall
  let C := assembleOpen fits (fun _ => string h (n + 1))
  have hsplit : assembleOpen fits A = c • C + assembleOpen small D := by
    rw [hD]
    change assembleOpen fits A = c • assembleOpen fits _ + assembleOpen fits (A - _)
    rw [map_sub, map_smul, add_sub_cancel]
  -- Order `n + 3` equation
  let Wint : Op (Fin 2) (Fin (n + 3)) := internalBracket h (string h (n + 1))
  let Wstag : Op (Fin 2) (Fin (n + 3)) := ⁅stagOp (n + 3), string h (n + 1)⁆
  have hC_lie : ⁅XXZ.hamiltonian .openFree p N, C⁆ =
      assembleOpen fits (fun s => Wint + (((-1 : ℂ) ^ s.val) * (hs : ℂ)) • Wstag) := by
    unfold C
    rw [openXXZ_lie_assembleOpen big hfield]
    have hz : (fun _ : Fin (N - (n + 4) + 1) =>
        growLeft h (string h (n + 1)) - growRight h (string h (n + 1))) = 0 := by
      funext _; simp [string_left, string_right]
    rw [hz, map_zero, zero_add]
  have hord3 : assembleOpen fits (fun s =>
      (c • Wint + (c * ((-1 : ℂ) ^ s.val) * (hs : ℂ)) • Wstag) +
      (growLeft h (D ⟨s.val + 1, by omega⟩) - growRight h (D ⟨s.val, by omega⟩))) ∈
      Chain.rangeLE (Fin 2) .openFree N (n + 2) := by
    rw [hsplit, lie_add, lie_smul, hC_lie, openXXZ_lie_assembleOpen fits hfield D] at conserved
    have hsum : assembleOpen fits (fun s =>
          (c • Wint + (c * ((-1 : ℂ) ^ s.val) * (hs : ℂ)) • Wstag) +
          (growLeft h (D ⟨s.val + 1, by omega⟩) - growRight h (D ⟨s.val, by omega⟩))) +
        assembleOpen small (fun s => internalBracket h (D s) +
          (((-1 : ℂ) ^ s.val) * (hs : ℂ)) • ⁅stagOp (n + 2), D s⁆) = 0 := by
      have hm : c • assembleOpen fits (fun s => Wint + (((-1 : ℂ) ^ s.val) * (hs : ℂ)) • Wstag) +
          assembleOpen fits (fun s => growLeft h (D ⟨s.val + 1, by omega⟩) -
            growRight h (D ⟨s.val, by omega⟩)) =
        assembleOpen fits (fun s =>
          (c • Wint + (c * ((-1 : ℂ) ^ s.val) * (hs : ℂ)) • Wstag) +
          (growLeft h (D ⟨s.val + 1, by omega⟩) - growRight h (D ⟨s.val, by omega⟩))) := by
        rw [← map_smul, ← map_add]
        congr 1; funext s
        simp [smul_add, smul_smul, mul_assoc]
      rw [← hm, add_assoc]
      exact conserved
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact Submodule.neg_mem _ (assembleOpen_mem_range small _)
  have hEq3 : ∀ s : Fin (N - (n + 3) + 1),
      T.right n (read1 (D ⟨s.val, by omega⟩)) - T.left n (read1 (D ⟨s.val + 1, by omega⟩)) =
        c • read1 Wint + (c * ((-1 : ℂ) ^ s.val) * (hs : ℂ)) • read1 Wstag := by
    have hall := (assembleOpen_lower (n := n + 1) (by omega) _).mp hord3
    intro s
    have hs' := hall s
    rw [map_add, map_add, map_smul, map_smul, map_sub,
      read1_growLeft_single h strict inj, read1_growRight_single h strict inj] at hs'
    have h1 := eq_neg_of_add_eq_zero_left hs'
    rw [neg_sub] at h1
    exact h1.symm
  -- First differences `G s = read1 (D s) - read1 (D (s + 1))` cancel `c • read1 Wint`
  let G : Fin (N - (n + 3) + 1) → SingleTable n :=
    fun s => read1 (D ⟨s.val, by omega⟩) - read1 (D ⟨s.val + 1, by omega⟩)
  have hG : ∀ r : Fin (N - (n + 3)),
      T.right n (G ⟨r.val, by omega⟩) - T.left n (G ⟨r.val + 1, by omega⟩) =
        (2 * c * ((-1 : ℂ) ^ r.val) * (hs : ℂ)) • read1 Wstag := by
    intro r
    have h1 := hEq3 ⟨r.val, by omega⟩
    have h2 := hEq3 ⟨r.val + 1, by omega⟩
    have hsub := congrArg₂ (· - ·) h1 h2
    dsimp only at hsub
    have hlhs : (T.right n (read1 (D ⟨r.val, by omega⟩)) -
          T.left n (read1 (D ⟨r.val + 1, by omega⟩))) -
        (T.right n (read1 (D ⟨r.val + 1, by omega⟩)) -
          T.left n (read1 (D ⟨r.val + 1 + 1, by omega⟩))) =
        T.right n (G ⟨r.val, by omega⟩) - T.left n (G ⟨r.val + 1, by omega⟩) := by
      simp only [G, map_sub]; abel
    have hrhs : (c • read1 Wint + (c * ((-1 : ℂ) ^ r.val) * (hs : ℂ)) • read1 Wstag) -
        (c • read1 Wint + (c * ((-1 : ℂ) ^ (r.val + 1)) * (hs : ℂ)) • read1 Wstag) =
        (2 * c * ((-1 : ℂ) ^ r.val) * (hs : ℂ)) • read1 Wstag := by
      have hsc : (c * ((-1 : ℂ) ^ r.val) * (hs : ℂ)) - (c * ((-1 : ℂ) ^ (r.val + 1)) * (hs : ℂ)) =
          2 * c * ((-1 : ℂ) ^ r.val) * (hs : ℂ) := by
        rw [pow_succ]; ring
      rw [add_sub_add_left_eq_sub, ← sub_smul, hsc]
    rw [← hlhs, hsub, hrhs]
  -- Adjacent sums `X s = G s + G (s + 1)` cancel `Wstag`
  let X : Fin (N - (n + 3)) → SingleTable n :=
    fun s => G ⟨s.val, by omega⟩ + G ⟨s.val + 1, by omega⟩
  have hXstep : ∀ r : Fin (N - (n + 3) - 1),
      T.right n (X ⟨r.val, by omega⟩) = T.left n (X ⟨r.val + 1, by omega⟩) := by
    intro r
    have h1 := hG ⟨r.val, by omega⟩
    have h2 := hG ⟨r.val + 1, by omega⟩
    have hadd := congrArg₂ (· + ·) h1 h2
    dsimp only at hadd
    have hrhs : (2 * c * ((-1 : ℂ) ^ r.val) * (hs : ℂ)) • read1 Wstag +
        (2 * c * ((-1 : ℂ) ^ (r.val + 1)) * (hs : ℂ)) • read1 Wstag = 0 := by
      rw [← add_smul, show (2 * c * ((-1 : ℂ) ^ r.val) * (hs : ℂ)) +
          (2 * c * ((-1 : ℂ) ^ (r.val + 1)) * (hs : ℂ)) = 0 by rw [pow_succ]; ring, zero_smul]
    rw [hrhs] at hadd
    have hlhs : T.right n (X ⟨r.val, by omega⟩) - T.left n (X ⟨r.val + 1, by omega⟩) = 0 := by
      rw [← hadd]; simp only [X, map_add]; abel
    exact sub_eq_zero.mp hlhs
  obtain ⟨α, hα⟩ := chain_multiple h strict inj unique_pair n (N - (n + 3))
    (by omega) X hXstep
  -- Plug `G 1 = α • u - G 0` into `hG 0` to project into `Talt.corrections n`
  let u : SingleTable n := T.iterated (read1 h) n
  have hG1 : G ⟨1, by omega⟩ = α • u - G ⟨0, by omega⟩ := by
    have h0 := hα ⟨0, by omega⟩
    dsimp only [X, u] at h0 ⊢
    rw [← h0]; abel
  let G0' : SingleTable n := G ⟨0, by omega⟩ - (α / 2) • u
  have hdiff : Talt.difference n G0' = (2 * c * (hs : ℂ)) • read1 Wstag := by
    change Talt.right n G0' - Talt.left n G0' = _
    rw [altExtensions_right_eq, altExtensions_left_eq, sub_neg_eq_add]
    have hG0eq : T.right n (G ⟨0, by omega⟩) - T.left n (G ⟨1, by omega⟩) =
        (2 * c * (hs : ℂ)) • read1 Wstag := by
      have h0 := hG ⟨0, by omega⟩
      simpa only [Fin.val_zero, pow_zero, mul_one] using h0
    rw [hG1] at hG0eq
    rw [show T.left n (α • u - G ⟨0, by omega⟩) = α • T.left n u - T.left n (G ⟨0, by omega⟩) by
      rw [map_sub, map_smul]] at hG0eq
    have hru : T.right n u = T.left n u := iterated_right_eq_left h strict inj n
    have hcomb : T.right n G0' + T.left n G0' =
        T.right n (G ⟨0, by omega⟩) - (α • T.left n u - T.left n (G ⟨0, by omega⟩)) := by
      have hrG0 : T.right n G0' = T.right n (G ⟨0, by omega⟩) - (α / 2) • T.left n u := by
        change T.right n (G ⟨0, by omega⟩ - (α / 2) • u) = _
        rw [map_sub, map_smul, hru]
      have hlG0 : T.left n G0' = T.left n (G ⟨0, by omega⟩) - (α / 2) • T.left n u := by
        change T.left n (G ⟨0, by omega⟩ - (α / 2) • u) = _
        rw [map_sub, map_smul]
      rw [hrG0, hlG0]
      have hhalf : (α / 2) • T.left n u + (α / 2) • T.left n u = α • T.left n u := by
        rw [← add_smul, add_halves]
      calc T.right n (G ⟨0, by omega⟩) - (α / 2) • T.left n u +
            (T.left n (G ⟨0, by omega⟩) - (α / 2) • T.left n u)
          = T.right n (G ⟨0, by omega⟩) + T.left n (G ⟨0, by omega⟩) -
            ((α / 2) • T.left n u + (α / 2) • T.left n u) := by abel
        _ = T.right n (G ⟨0, by omega⟩) - (α • T.left n u - T.left n (G ⟨0, by omega⟩)) := by
            rw [hhalf]; abel
    rw [hcomb, hG0eq]
  have hquot : (Talt.corrections n).mkQ ((2 * c * (hs : ℂ)) • read1 Wstag) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨G0', hdiff⟩
  rw [map_smul] at hquot
  have hne : (Talt.corrections n).mkQ (read1 Wstag) ≠ 0 := stag_obstruction_ne_zero hΔ n
  have hzero : (2 : ℂ) * c * (hs : ℂ) = 0 := (smul_eq_zero.mp hquot).resolve_right hne
  have hhsC : (hs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhs
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hzero with h2c | hhs0
    · exact (mul_eq_zero.mp h2c).resolve_left (by norm_num)
    · exact (hhsC hhs0).elim
  rw [hsplit, hc0, zero_smul, zero_add]
  exact assembleOpen_mem_range small D

private lemma openXXZ_interactionRange {p : XXZ.Parameters} {hs : ℝ}
    (hfield : ∀ N, 0 < N → Even N → ∀ j : Fin N, p.h N j = (-1) ^ j.val * hs) :
    Lean4QIntegrability.NoHigherLocalCharges.IsInteractionRange
      ((XXZ.openFree.family p).restrict XXZ.staggeredFieldSizes) 2 := by
  refine ⟨⟨2, fun N hN h2 => ?_⟩, ?_⟩
  · have hE : Even N := hN.2
    rw [show ((XXZ.openFree.family p).restrict XXZ.staggeredFieldSizes).hamiltonian N hN =
        XXZ.hamiltonian .openFree p N from rfl,
      openXXZ_hamiltonian_eq h2 (hfield N (by omega) hE)]
    exact Submodule.add_mem _ (assembleOpen_mem_range h2 _)
      (Chain.rangeLE_mono (by decide : 1 ≤ 2) (stagField_mem_rangeOpen_one N hs))
  · rintro t ⟨M, ht⟩
    by_contra hlt
    let N := 2 * (M + 2)
    have hE : Even N := ⟨M + 2, by omega⟩
    have hN : N ∈ ((XXZ.openFree.family p).restrict XXZ.staggeredFieldSizes).sizes :=
      ⟨by change 1 ≤ N; omega, hE⟩
    have hmem1 : XXZ.hamiltonian .openFree p N ∈ Chain.rangeLE (Fin 2) .openFree N 1 :=
      Chain.rangeLE_mono (by omega : t ≤ 1) (ht N hN (by omega))
    let w : PauliWord N := fun i =>
      if i.val = 0 then .X else if i.val = 1 then .X else .I
    have hnot1 : ¬ w.Within 1 := by
      rintro (hid | ⟨s, inside⟩)
      · exact (by decide : Pauli.X ≠ .I) (by simpa [w] using hid ⟨0, by omega⟩)
      · have hw0ne : w ⟨0, by omega⟩ ≠ .I := by
          change (if (0 : ℕ) = 0 then Pauli.X else if (0 : ℕ) = 1 then Pauli.X else Pauli.I) ≠ .I
          decide
        have hw1ne : w ⟨1, by omega⟩ ≠ .I := by
          change (if (1 : ℕ) = 0 then Pauli.X else if (1 : ℕ) = 1 then Pauli.X else Pauli.I) ≠ .I
          decide
        obtain ⟨d0, hd0, e0⟩ := inside ⟨0, by omega⟩ hw0ne
        obtain ⟨d1, hd1, e1⟩ := inside ⟨1, by omega⟩ hw1ne
        have hd : d0 = d1 := by omega
        subst hd
        have h01 : (⟨0, by omega⟩ : Fin N) = ⟨1, by omega⟩ := e0.trans e1.symm
        have hval : (0 : ℕ) = 1 := congrArg Fin.val h01
        exact Nat.zero_ne_one hval
    have hw0 : w.coeff (XXZ.hamiltonian .openFree p N) = 0 :=
      PauliWord.coeff_eq_zero_of_not_within (rangeOpen_le_periodic hmem1) w hnot1
    rw [openXXZ_hamiltonian_eq (by omega : 2 ≤ N) (hfield N (by omega) hE),
      PauliWord.coeff_add] at hw0
    have hstag0 : w.coeff (stagField N hs) = 0 :=
      PauliWord.coeff_eq_zero_of_not_within (rangeOpen_le_periodic (stagField_mem_rangeOpen_one N hs)) w hnot1
    rw [hstag0, add_zero] at hw0
    have hex : w.coeff (assembleOpen (by omega : 2 ≤ N) (fun _ => density p.Δ)) = 1 := by
      change w.coeff (∑ s : Fin (N - 2 + 1), Op.embed (within s.val (by omega)) (density p.Δ)) = 1
      rw [PauliWord.coeff_sum, Finset.sum_eq_single ⟨0, by omega⟩]
      · have hpair (a : Pauli) :
            w.coeff (Op.embed (within 0 (by omega : 0 + 2 ≤ N)) (bondPair a)) =
              if a = .X then 1 else 0 := by
          have hemb : Op.embed (within 0 (by omega : 0 + 2 ≤ N)) (bondPair a) =
              PauliWord.matrix (fun i : Fin N => if i.val = 0 then a else if i.val = 1 then a else .I) := by
            have hw0v : (within 0 (by omega : 0 + 2 ≤ N) (0 : Fin 2)).val = 0 := rfl
            have hw1v : (within 0 (by omega : 0 + 2 ≤ N) (1 : Fin 2)).val = 1 := rfl
            refine PauliWord.embed_matrix _ (fun _ => a) _ (fun k => ?_) (fun i hi => ?_)
            · fin_cases k
              · simp [hw0v]
              · simp [hw1v]
            · have hne0 : i.val ≠ 0 := fun h0 => hi ⟨0, Fin.ext (by rw [hw0v, h0])⟩
              have hne1 : i.val ≠ 1 := fun h1 => hi ⟨1, Fin.ext (by rw [hw1v, h1])⟩
              simp [hne0, hne1]
          rw [hemb, PauliWord.coeff_matrix]
          by_cases ha : a = .X
          · subst ha
            simp [w]
          · simp only [ite_eq_right ha]
            refine ite_eq_right fun heq => ?_
            exact ha (by simpa [w] using (congrFun heq ⟨0, by omega⟩).symm)
        unfold density
        rw [Op.embed_add, Op.embed_add, Op.embed_smul, PauliWord.coeff_add, PauliWord.coeff_add,
          PauliWord.coeff_smul, hpair .X, hpair .Y, hpair .Z]
        simp
      · intro s _ hs0
        have hpos : 0 < s.val := Nat.pos_of_ne_zero fun h => hs0 (Fin.ext h)
        have hpair0 (a : Pauli) :
            w.coeff (Op.embed (within s.val (by omega : s.val + 2 ≤ N)) (bondPair a)) = 0 := by
          have hemb : Op.embed (within s.val (by omega : s.val + 2 ≤ N)) (bondPair a) =
              PauliWord.matrix (fun i : Fin N =>
                if i.val = s.val then a else if i.val = s.val + 1 then a else .I) := by
            have hw0v : (within s.val (by omega : s.val + 2 ≤ N) (0 : Fin 2)).val = s.val := by
              simp [within]
            have hw1v : (within s.val (by omega : s.val + 2 ≤ N) (1 : Fin 2)).val = s.val + 1 := by
              simp [within]
            refine PauliWord.embed_matrix _ (fun _ => a) _ (fun k => ?_) (fun i hi => ?_)
            · fin_cases k
              · simp [hw0v]
              · simp [hw1v]
            · have hne0 : i.val ≠ s.val := fun h0 => hi ⟨0, Fin.ext (by rw [hw0v, h0])⟩
              have hne1 : i.val ≠ s.val + 1 := fun h1 => hi ⟨1, Fin.ext (by rw [hw1v, h1])⟩
              simp [hne0, hne1]
          rw [hemb, PauliWord.coeff_matrix]
          refine ite_eq_right fun heq => ?_
          have h0 := congrFun heq ⟨0, by omega⟩
          have hsne0 : (0 : ℕ) ≠ s.val := by omega
          simp [w, hsne0] at h0
        unfold density
        rw [Op.embed_add, Op.embed_add, Op.embed_smul, PauliWord.coeff_add, PauliWord.coeff_add,
          PauliWord.coeff_smul, hpair0 .X, hpair0 .Y, hpair0 .Z]
        simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hex] at hw0
    exact one_ne_zero hw0

/-! ### Main theorem -/

private def openStagWitness : XXZ.Parameters :=
  { Δ := 1, h := fun _ j => (-1) ^ j.val * 1 }

private lemma openStagWitness_mem : XXZ.staggeredField openStagWitness :=
  ⟨1, by norm_num [openStagWitness], fun _ _ _ _ => rfl⟩

/-- The open staggered-field XXZ chain (`hs * Δ ≠ 0`) on even chain lengths has no local
conserved charges beyond its interaction range `2`. -/
public theorem openFreeStaggeredField :
    Tasks.XXZ.NoHigherLocalCharges.openFree.staggeredField where
  nonempty := ⟨openStagWitness, openStagWitness_mem⟩
  applicable p hp := by
    obtain ⟨hs, _, hfield⟩ := hp
    refine ⟨show 2 ≤ 2 by decide, fun m => ⟨2 * (m + 1), ⟨by change 1 ≤ 2 * (m + 1); omega,
      ⟨m + 1, by omega⟩⟩, by omega⟩, ?_, ⟨2, (openXXZ_interactionRange hfield).1⟩⟩
    intro N hN
    have h2 : 2 ≤ N := by
      rcases hN.2 with ⟨r, hr⟩
      have h1 : 1 ≤ N := hN.1
      omega
    exact openXXZ_hamiltonian_isHermitian p h2
  satisfies p hp := by
    obtain ⟨hs, hprod, hfield⟩ := hp
    have hhs : hs ≠ 0 := left_ne_zero_of_mul hprod
    have hΔ : p.Δ ≠ 0 := right_ne_zero_of_mul hprod
    refine ⟨2, openXXZ_interactionRange hfield, fun k hk => ⟨2 * (k + 2), fun N hN hbig Q hQ => ?_⟩⟩
    have hE : Even N := hN.2
    have hdrop : ∀ m, m + 2 ≤ k → 2 * (m + 3) ≤ N →
        Q ∈ Chain.rangeLE (Fin 2) .openFree N (m + 2) →
        Q ∈ Chain.rangeLE (Fin 2) .openFree N 2 := by
      intro m
      induction m with
      | zero => intro _ _ h; exact h
      | succ m ih =>
        intro hmk hroom hQ'
        have hstep := open_conserved_drop_staggered hhs hΔ (n := m) (by omega)
          (hfield N (by omega) hE) Q hQ' hQ.2.lie_eq
        exact ih (by omega) (by omega) hstep
    have hk_eq : k = (k - 2) + 2 := by omega
    exact hdrop (k - 2) (by omega) (by omega) (hk_eq ▸ hQ.1)

end Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges

