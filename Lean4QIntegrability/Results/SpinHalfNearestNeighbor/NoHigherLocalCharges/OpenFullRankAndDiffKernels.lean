module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges
import Lean4QIntegrability.Knowledge.Pauli.PauliAlgebra
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Uniaxial
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.FiniteReduction
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial.Bonds
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial.Torque
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralNonnormal
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Cofactor
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Gap
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.HokkyoDensity
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Injective
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.UniquePair
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField.Field
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Proof of `NoHigherLocalCharges` on open chains with free ends (`openFree`) for all four
Family IV subdomains of `SpinHalfNearestNeighbor`:

- `rankTwoDifferentKernels`
- `xyzNonzeroField`
- `xxzOffAxisField`
- `chiralFullRankNonaxial`

On an open chain of length `N`, the commutator of `hamiltonian .openFree p N` with any assembled
open density `assembleOpen hk A` splits into an exact open-window boundary difference at order
`k + 1` (with zero missing boundary terms) plus an internal + uniform-field bracket at order `k`.
Using the single-window extension structure `T` and `unique_pair` (`eq_smul_pair` or
`eq_smul_pair_of_det`), the leading equation forces `read1 (A s) = c • read1 (string h (n + 1))`
uniformly across all open windows `s`. Taking consecutive window differences at order `n + 3`
cancels the translation-invariant `c • W₀` term, solves the difference chain by `c' • iterated`,
and projects into `T.Obstruction n`. Injectivity of `T.iteratedProlong n` reduces the obstruction
to linear independence of `F_ex.base + F_field.base` and `mkQ (read1 (string h 1))` in
`T.Obstruction 0`, proved via the `(a, I, c)` cofactor gap when `J` is nonnormal (or rank two with
distinct null lines) and via `eq_smul_pair_of_det` plus trace orthogonality `tr(A⁻¹ · torque) = 0`
when `J` is invertible and normal with nonzero field torque. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Chain (offset shift)
open Subwindow (within)
open NestedBonds (chain chain_left Separated)
open PhysicalStrings (bond string string_zero string_left string_right inside inside_right
  inside_left inside_middle internal_string)
open Highest (read realize read_realize assemble_lower leftKernel rightKernel left_inverse
  right_inverse labels labels_eq)
open LocalCoordinates (Letter StrictIndex siteBasis siteBasis_unit coeff reconstruct)
open EndpointTables (Slice Layer extensions)
open XYZZeroField (couplings exchange bondDensity_eq bond_commutator triple triple_eq_iff
  axis_ne_I)
open XXZAxialField (fieldVector torque zeeman zeeman_commutator firstSite secondSite)
open ChiralFullRankAxial (crossMatrix torque_entry normal_localIdentity)
open RankTwoDifferentKernels (gap exists_gap_of_cofactor not_commute_cofactor
  adjacent_coeff_zero eq_smul_pair eq_smul_pair_of_det injectiveInteraction_of_rank
  hokkyoDensity_isStrictPart)
open ReshetikhinCondition (leftBond rightBond)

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

/-! ### Exact open-chain Hamiltonian commutator on assembled open densities -/

private noncomputable def siteField (p : Parameters) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ α : Fin 3, (p.b α : ℂ) • (axis α).matrix

private noncomputable def fieldOp (k : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) : Op (Fin 2) (Fin k) :=
  ∑ a : Fin k, Op.site M a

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

private lemma openHamiltonian_eq (p : Parameters) {N : ℕ} (h₂ : 2 ≤ N) :
    hamiltonian .openFree p N =
      assembleOpen h₂ (fun _ => bondDensity p) + fieldOp N (siteField p) := by
  classical
  unfold hamiltonian
  rw [dite_eq_left h₂]
  congr 1
  · unfold Chain.translationSum assembleOpen
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Boundary.starts]
    let e : Fin (N - 2 + 1) ↪ Fin N := ⟨fun s => ⟨s.val, by omega⟩,
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hfilt : Finset.univ.filter (fun j : Fin N => j.val + 2 ≤ N) = Finset.univ.image e := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
      · rintro ⟨s, rfl⟩; change s.val + 2 ≤ N; omega
    rw [hfilt, Finset.sum_image e.injective.injOn]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [shift_eq_within h₂ (e s) (by change s.val + 2 ≤ N; omega)]
    rfl
  · unfold fieldOp siteField
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hprod (M : Matrix (Fin 2) (Fin 2) ℂ) (s t : Fin N → Fin 2) :
        (∏ i ∈ Finset.univ.erase j, Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j M i (s i) (t i)) =
        ∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin 2) (Fin 2) ℂ) (s i) (t i) :=
      Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hadd (X Y : Matrix (Fin 2) (Fin 2) ℂ) : Op.site (X + Y) j = Op.site X j + Op.site Y j := by
      ext s t
      simp only [Op.site, Op.tensor_apply, Matrix.add_apply,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, hprod, add_mul]
    have hsmul (c : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
        Op.site ((c : ℂ) • X) j = (c : ℂ) • Op.site X j := by
      ext s t
      simp only [Op.site, Op.tensor_apply, Matrix.smul_apply, smul_eq_mul,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, hprod, mul_assoc]
    simp only [Fin.sum_univ_three, hadd, hsmul]

private lemma lie_fieldOp_embed {k N : ℕ} (e : Fin k ↪ Fin N) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Op (Fin 2) (Fin k)) :
    ⁅fieldOp N M, Op.embed e A⁆ = Op.embed e ⁅fieldOp k M, A⁆ := by
  classical
  unfold fieldOp
  rw [sum_lie, sum_lie, Op.embed_sum]
  have hsub : ∑ j : Fin N, ⁅Op.site M j, Op.embed e A⁆ =
      ∑ j ∈ Finset.univ.image e, ⁅Op.site M j, Op.embed e A⁆ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hmiss => ?_
    exact (commute_site_embed e j (fun a ha => hmiss (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)) _ _).lie_eq
  rw [hsub, Finset.sum_image e.injective.injOn]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← embed_site_eq e a M, ← Results.XXZ.NoHigherLocalCharges.ZeroField.embed_lie]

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

private lemma openHamiltonian_lie_assembleOpen (p : Parameters) {n N : ℕ} (hN : n + 3 ≤ N)
    (A : OpenDensity N (n + 2)) :
    ⁅hamiltonian .openFree p N, assembleOpen (by omega : n + 2 ≤ N) A⁆ =
      assembleOpen hN (fun r => growLeft (bondDensity p) (A ⟨r.val + 1, by omega⟩) -
        growRight (bondDensity p) (A ⟨r.val, by omega⟩)) +
      assembleOpen (by omega : n + 2 ≤ N) (fun s => internalBracket (bondDensity p) (A s) +
        ⁅fieldOp (n + 2) (siteField p), A s⁆) := by
  let h := bondDensity p
  rw [openHamiltonian_eq p (by omega : 2 ≤ N), add_lie]
  change ⁅assembleOpen (by omega : 2 ≤ N) (fun _ => h),
      ∑ s : Fin (N - (n + 2) + 1), Op.embed (within s.val (by omega)) (A s)⁆ +
    ⁅fieldOp N (siteField p),
      ∑ s : Fin (N - (n + 2) + 1), Op.embed (within s.val (by omega)) (A s)⁆ = _
  rw [lie_sum, lie_sum]
  simp_rw [lie_openEx_embed hN h, lie_fieldOp_embed]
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
      have hnot : ¬ (s.val + (n + 3) ≤ N) := by
        intro h1
        exact hmiss (Finset.mem_image.mpr ⟨⟨s.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]
  rw [hsumL, hsumR]
  simp only [assembleOpen, LinearMap.coe_mk, AddHom.coe_mk, Op.embed_sub, Op.embed_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

/-! ### Single-window extensions, chain uniqueness, and uniform-field insertions -/

private noncomputable def singleExtensions (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h) : Extensions SingleTable :=
  extensions (Equiv.refl Unit) (leftKernel two_pos h) (rightKernel two_pos h)
    (left_inverse two_pos strict inj) (right_inverse two_pos strict inj)

private lemma read1_growLeft {n : ℕ} (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h)
    (A : Op (Fin 2) (Fin (n + 2))) :
    read1 (growLeft h A) = (singleExtensions h strict inj).left n (read1 A) := by
  funext _ m a b
  exact Highest.left_coeff two_pos h A m a b

private lemma read1_growRight {n : ℕ} (h : Op (Fin 2) (Fin 2))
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
    rw [Extensions.iterated, ← ih, ← string_left h n, read1_growLeft]

private lemma iterated_right_eq_left (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h) (n : ℕ) :
    (singleExtensions h strict inj).right n ((singleExtensions h strict inj).iterated (read1 h) n) =
      (singleExtensions h strict inj).left n ((singleExtensions h strict inj).iterated (read1 h) n) := by
  rw [← read1_string_eq_iterated h strict inj n, ← read1_growRight, ← read1_growLeft,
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

private lemma mkQ_iterated_eq (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h) (n : ℕ) :
    ((singleExtensions h strict inj).corrections n).mkQ
        ((singleExtensions h strict inj).iterated (read1 h) (n + 1)) =
      (singleExtensions h strict inj).iteratedProlong n
        (((singleExtensions h strict inj).corrections 0).mkQ (read1 (string h 1))) := by
  induction n with
  | zero =>
    change ((singleExtensions h strict inj).corrections 0).mkQ
        ((singleExtensions h strict inj).iterated (read1 h) 1) =
      ((singleExtensions h strict inj).corrections 0).mkQ (read1 (string h 1))
    rw [read1_string_eq_iterated]
  | succ n ih =>
    rw [Extensions.iteratedProlong, LinearMap.comp_apply, ← ih, Extensions.iterated,
      Extensions.prolong_left]

/-! ### Uniform-field `Insertions` family and exchange `Insertions` family -/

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
    subst hs; simp [replaceChain, chain]
  | succ n ih =>
    by_cases hle : s ≤ n + 1
    · rw [replaceChain_right h g i (n + 1) s hle,
        ih s hs1 hle (sep.sub le_rfl (by omega))
          (fun a b ha hab hb => sepHG a b ha hab (by omega))]
      have hfar : ⁅h i, h (i + (n + 1) + 1)⁆ = 0 := sep i (i + (n + 1) + 1) le_rfl (by omega) (by omega)
      rw [lie_lie, hfar, lie_zero, sub_zero, replaceChain_right h g (i + 1) n (s - 1) (by omega),
        show i + (n + 1) + 1 = i + 1 + n + 1 by omega]
    · have hsn' : s = n + 2 := by omega
      subst hsn'
      have hnot : ¬ (n + 2 ≤ n + 1) := by omega
      simp only [replaceChain, hnot, ite_false]
      rw [chain_left i n (sep.sub le_rfl (by omega))]
      have hfar : ⁅h i, g (i + (n + 1) + 1)⁆ = 0 := sepHG i (i + (n + 1) + 1) le_rfl (by omega) (by omega)
      rw [lie_lie, hfar, lie_zero, sub_zero, show n + 2 - 1 = n + 1 by omega,
        show i + (n + 1) + 1 = i + 1 + n + 1 by omega]
      have hnot' : ¬ (n + 1 ≤ n) := by omega
      simp only [hnot', ite_false]

private lemma replaceChain_sum {A : Type*} [LieRing A] (h g : ℕ → A) (S : A) (i n : ℕ)
    (hderiv : ∀ s ≤ n, ⁅S, h (i + s)⁆ = g (i + s)) :
    ⁅S, chain h i n⁆ = ∑ s : Fin (n + 1), replaceChain h g i n s.val := by
  induction n with
  | zero => simpa [chain, replaceChain] using hderiv 0 le_rfl
  | succ n ih =>
    rw [chain, leibniz_lie, ih (fun s hs => hderiv s (by omega)),
      show i + n + 1 = i + (n + 1) by omega, hderiv (n + 1) le_rfl, sum_lie]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      simp [replaceChain, Nat.le_of_lt_succ s.isLt, Nat.add_assoc]
    · simp [replaceChain, Nat.add_assoc]

private noncomputable def fieldBond (h : Op (Fin 2) (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (k s : ℕ) : Op (Fin 2) (Fin k) :=
  if hs : s + 2 ≤ k then Op.embed (within s hs) ⁅Op.site M (0 : Fin 2) + Op.site M (1 : Fin 2), h⁆ else 0

private lemma lie_fieldOp_bond (h : Op (Fin 2) (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (k s : ℕ) (hs : s + 2 ≤ k) :
    ⁅fieldOp k M, bond h k s⁆ = fieldBond h M k s := by
  classical
  let e := within s hs
  unfold fieldOp bond fieldBond
  simp only [hs, dite_true, sum_lie]
  have hsub : ∑ a : Fin k, ⁅Op.site M a, Op.embed e h⁆ =
      ∑ a ∈ Finset.univ.image e, ⁅Op.site M a, Op.embed e h⁆ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ hmiss => ?_
    exact (commute_site_embed e a (fun b hb => hmiss (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)) _ _).lie_eq
  rw [hsub, Finset.sum_image e.injective.injOn, Fin.sum_univ_two,
    ← embed_site_eq e 0 M, ← embed_site_eq e 1 M, ← add_lie, ← Op.embed_add,
    ← Results.XXZ.NoHigherLocalCharges.ZeroField.embed_lie]

private noncomputable def fieldReplace (h : Op (Fin 2) (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (n s : ℕ) : Op (Fin 2) (Fin (n + 2)) :=
  replaceChain (bond h (n + 2)) (fieldBond h M (n + 2)) 0 n s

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

private lemma embed_fieldReplaceChain (h : Op (Fin 2) (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (p k m i n s : ℕ) (fit : p + k ≤ m) (hbound : i + (n + 2) ≤ k) :
    Op.embed (within p fit) (replaceChain (bond h k) (fieldBond h M k) i n s) =
      replaceChain (bond h m) (fieldBond h M m) (p + i) n s := by
  induction n generalizing s with
  | zero =>
    have h1 : i + 2 ≤ k := by omega
    have h2 : p + i + 2 ≤ m := by omega
    simp only [replaceChain, fieldBond, h1, h2, dite_true, embed_within_within]
  | succ n ih =>
    unfold replaceChain
    split_ifs with hs
    · rw [Results.XXZ.NoHigherLocalCharges.ZeroField.embed_lie, ih s (by omega)]
      have h1 : i + n + 1 + 2 ≤ k := by omega
      have h2 : p + i + n + 1 + 2 ≤ m := by omega
      simp only [bond, h1, h2, dite_true, embed_within_within,
        show p + (i + n + 1) = p + i + n + 1 by omega]
    · rw [Results.XXZ.NoHigherLocalCharges.ZeroField.embed_lie,
        embed_chain_within h p k m i n fit (by omega)]
      have h1 : i + n + 1 + 2 ≤ k := by omega
      have h2 : p + i + n + 1 + 2 ≤ m := by omega
      simp only [fieldBond, h1, h2, dite_true, embed_within_within,
        show p + (i + n + 1) = p + i + n + 1 by omega]

private lemma fieldReplace_sum (h : Op (Fin 2) (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    ⁅fieldOp (n + 2) M, string h n⁆ = ∑ s : Fin (n + 1), fieldReplace h M n s.val := by
  unfold string fieldReplace
  exact replaceChain_sum (bond h (n + 2)) (fieldBond h M (n + 2)) (fieldOp (n + 2) M) 0 n
    (fun s hs => by simpa only [Nat.zero_add] using lie_fieldOp_bond h M (n + 2) s (by omega))

private lemma fieldReplace_right (h : Op (Fin 2) (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (n s : ℕ) (hs : s ≤ n) :
    fieldReplace h M (n + 1) s = growRight h (fieldReplace h M n s) := by
  unfold fieldReplace growRight
  rw [replaceChain_right _ _ 0 n s hs,
    embed_fieldReplaceChain h M 0 (n + 2) (n + 3) 0 n s (by omega) (by omega)]
  simp only [Nat.zero_add, bond, show n + 1 + 2 ≤ n + 3 by omega, dite_true]

private lemma fieldReplace_left (h : Op (Fin 2) (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (n s : ℕ) (hs : s ≤ n) :
    fieldReplace h M (n + 1) (s + 1) = growLeft h (fieldReplace h M n s) := by
  unfold fieldReplace growLeft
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
  have sepHG : ∀ a b, 0 ≤ a → a + 2 ≤ b → b ≤ 0 + (n + 1) →
      ⁅bond h (n + 3) a, fieldBond h M (n + 3) b⁆ = 0 := by
    intro a b _ hab _
    unfold bond fieldBond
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
  rw [replaceChain_left _ _ 0 n (s + 1) (by omega) (by omega) sep sepHG,
    embed_fieldReplaceChain h M 1 (n + 2) (n + 3) 0 n s (by omega) (by omega)]
  simp only [Nat.add_zero, Nat.add_sub_cancel, bond, show 0 + 2 ≤ n + 3 by omega, dite_true]

private noncomputable def exInsertions (h : Op (Fin 2) (Fin 2))
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h) :
    (singleExtensions h strict inj).Insertions where
  value n s := read1 (inside h (n + 1) s)
  right n s before := by rw [inside_right h (n + 1) s before, read1_growRight]
  left n s after stop := by rw [inside_left h (n + 1) s after stop, read1_growLeft]
  middle := by
    rw [← map_add, inside_middle, map_add, read1_growRight, read1_growLeft]

private noncomputable def fieldInsertions (h : Op (Fin 2) (Fin 2))
    (M : Matrix (Fin 2) (Fin 2) ℂ)
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h) :
    (singleExtensions h strict inj).Insertions where
  value n s := read1 (fieldReplace h M (n + 1) s)
  right n s before := by rw [fieldReplace_right h M (n + 1) s (by omega), read1_growRight]
  left n s after stop := by rw [fieldReplace_left h M (n + 1) s stop, read1_growLeft]
  middle := by
    have hr := fieldReplace_right h M 1 1 le_rfl
    have hl := fieldReplace_left h M 1 0 (by omega)
    rw [← map_add]
    have hsum : fieldReplace h M 2 1 + fieldReplace h M 2 1 =
        growRight h (fieldReplace h M 1 1) + growLeft h (fieldReplace h M 1 0) := by
      conv_lhs => lhs; rw [hr]
      conv_lhs => rhs; rw [hl]
    rw [hsum, map_add, read1_growRight, read1_growLeft]

private lemma total_obstruction_prolong (h : Op (Fin 2) (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (strict : HokkyoNonintegrability.IsStrictPart h h)
    (inj : HokkyoNonintegrability.InjectiveInteraction h) (n : ℕ) :
    (2 : ℂ) • ((singleExtensions h strict inj).corrections n).mkQ
        (read1 (internalBracket h (string h (n + 1)) + ⁅fieldOp (n + 3) M, string h (n + 1)⁆)) =
      ((n + 2 : ℕ) : ℂ) • (singleExtensions h strict inj).iteratedProlong n
        (((singleExtensions h strict inj).corrections 0).mkQ
          (read1 (internalBracket h (string h 1) + ⁅fieldOp 3 M, string h 1⁆))) := by
  let T := singleExtensions h strict inj
  let Fe := exInsertions h strict inj
  let Ff := fieldInsertions h M strict inj
  have he_cls (m : ℕ) :
      (T.corrections m).mkQ (read1 (internalBracket h (string h (m + 1)))) =
        ∑ s : Fin (m + 2), Fe.atOrder m s.val := by
    rw [internal_string, map_sum, map_sum]; rfl
  have hf_cls (m : ℕ) :
      (T.corrections m).mkQ (read1 ⁅fieldOp (m + 3) M, string h (m + 1)⁆) =
        ∑ s : Fin (m + 2), Ff.atOrder m s.val := by
    rw [fieldReplace_sum, map_sum, map_sum]; rfl
  have he_base : (T.corrections 0).mkQ (read1 (internalBracket h (string h 1))) = Fe.base := by
    simpa [Extensions.Insertions.base, Fin.sum_univ_two] using he_cls 0
  have hf_base : (T.corrections 0).mkQ (read1 ⁅fieldOp 3 M, string h 1⁆) = Ff.base := by
    simpa [Extensions.Insertions.base, Fin.sum_univ_two] using hf_cls 0
  rw [map_add, map_add, map_add, map_add, he_cls n, hf_cls n, he_base, hf_base, map_add,
    smul_add, smul_add]
  have htwo (x : T.Obstruction n) : (2 : ℂ) • x = x + x := by rw [two_smul]
  rw [htwo, htwo, Fe.sum_obstruction n, Ff.sum_obstruction n, Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul]

/-! ### Linking `SingleTable` to strict Pauli tables and base-obstruction linear independence -/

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

private lemma gap_coeff_comm_bonds (A B : Op (Fin 2) (Fin 2)) (i j : Fin 3) :
    (gap i j).coeff ⁅leftBond A, rightBond B⁆ = 0 := by
  have hmemA : A ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix 2)) := by
    rw [PauliWord.span_all]; exact Submodule.mem_top
  have hmemB : B ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix 2)) := by
    rw [PauliWord.span_all]; exact Submodule.mem_top
  induction hmemA using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨u, rfl⟩ := hA
    induction hmemB using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨v, rfl⟩ := hB
      have hu : leftBond u.matrix = PauliWord.matrix ![u 0, u 1, .I] := by
        refine PauliWord.embed_matrix _ u ![u 0, u 1, .I] (fun k => by fin_cases k <;> rfl) ?_
        intro k hk; fin_cases k
        · exact absurd ⟨0, rfl⟩ hk
        · exact absurd ⟨1, rfl⟩ hk
        · rfl
      have hv : rightBond v.matrix = PauliWord.matrix ![.I, v 0, v 1] := by
        refine PauliWord.embed_matrix _ v ![.I, v 0, v 1] (fun k => by fin_cases k <;> rfl) ?_
        intro k hk; fin_cases k
        · rfl
        · exact absurd ⟨0, rfl⟩ hk
        · exact absurd ⟨1, rfl⟩ hk
      rw [hu, hv, Ring.lie_def, PauliWord.coeff_sub, PauliWord.matrix_mul, PauliWord.matrix_mul,
        PauliWord.coeff_smul, PauliWord.coeff_smul, PauliWord.coeff_matrix, PauliWord.coeff_matrix]
      have hcomb : PauliWord.combine ![u 0, u 1, .I] ![.I, v 0, v 1] = ![u 0, (u 1).combine (v 0), v 1] := by
        funext k; fin_cases k <;> simp [PauliWord.combine] <;> cases u 0 <;> cases v 1 <;> rfl
      have hcomb2 : PauliWord.combine ![.I, v 0, v 1] ![u 0, u 1, .I] = ![u 0, (v 0).combine (u 1), v 1] := by
        funext k; fin_cases k <;> simp [PauliWord.combine] <;> cases u 0 <;> cases v 1 <;> rfl
      rw [hcomb, hcomb2]
      by_cases hmid : (u 1).combine (v 0) = .I
      · have hsame : u 1 = v 0 := (Pauli.combine_eq_I _ _).mp hmid
        rw [hsame]
        have hph : PauliWord.phase ![u 0, v 0, .I] ![.I, v 0, v 1] =
            PauliWord.phase ![.I, v 0, v 1] ![u 0, v 0, .I] := by
          simp [PauliWord.phase, Fin.prod_univ_three]
          cases u 0 <;> cases v 0 <;> cases v 1 <;> rfl
        have hcm : (v 0).combine (v 0) = .I := (Pauli.combine_eq_I _ _).mpr rfl
        rw [hph, hcm, sub_self]
      · have hne1 : gap i j ≠ ![u 0, (u 1).combine (v 0), v 1] := fun eq =>
          hmid (by simpa [gap] using (congrFun eq 1).symm)
        have hmid2 : (v 0).combine (u 1) ≠ .I := fun h => hmid ((Pauli.combine_eq_I _ _).mpr ((Pauli.combine_eq_I _ _).mp h).symm)
        have hne2 : gap i j ≠ ![u 0, (v 0).combine (u 1), v 1] := fun eq =>
          hmid2 (by simpa [gap] using (congrFun eq 1).symm)
        simp [hne1, hne2]
    | zero => simp [rightBond]
    | add X Y _ _ hx hy =>
        have hr : rightBond (X + Y) = rightBond X + rightBond Y := Op.embed_add _ X Y
        rw [hr, lie_add, PauliWord.coeff_add, hx, hy, add_zero]
    | smul c X _ hx =>
        have hr : rightBond (c • X) = c • rightBond X := Op.embed_smul _ c X
        rw [hr, lie_smul, PauliWord.coeff_smul, hx, mul_zero]
  | zero => simp [leftBond]
  | add X Y _ _ hx hy =>
      have hl : leftBond (X + Y) = leftBond X + leftBond Y := Op.embed_add _ X Y
      rw [hl, add_lie, PauliWord.coeff_add, hx, hy, add_zero]
  | smul c X _ hx =>
      have hl : leftBond (c • X) = c • leftBond X := Op.embed_smul _ c X
      rw [hl, smul_lie, PauliWord.coeff_smul, hx, mul_zero]

private lemma fieldOp3_eq_sum (M : Matrix (Fin 2) (Fin 2) ℂ) :
    fieldOp 3 M = Op.site M (0 : Fin 3) + Op.site M (1 : Fin 3) + Op.site M (2 : Fin 3) := by
  simp [fieldOp, Fin.sum_univ_three, add_assoc]

private lemma lie_fieldOp3_leftBond (M : Matrix (Fin 2) (Fin 2) ℂ) (A : Op (Fin 2) (Fin 2)) :
    ⁅fieldOp 3 M, leftBond A⁆ =
      leftBond ⁅Op.site M (0 : Fin 2) + Op.site M (1 : Fin 2), A⁆ := by
  rw [fieldOp3_eq_sum, add_lie, add_lie]
  have h2 : ⁅Op.site M (2 : Fin 3), leftBond A⁆ = 0 :=
    (commute_site_embed _ (2 : Fin 3) (fun a => by fin_cases a <;> decide) M A).lie_eq
  rw [h2, add_zero]
  have h0 : Op.site M (0 : Fin 3) = leftBond (Op.site M (0 : Fin 2)) := by
    unfold leftBond; exact (embed_site_eq (shift 0 (by decide : 2 ≤ 3)) (0 : Fin 2) M).symm
  have h1 : Op.site M (1 : Fin 3) = leftBond (Op.site M (1 : Fin 2)) := by
    unfold leftBond; exact (embed_site_eq (shift 0 (by decide : 2 ≤ 3)) (1 : Fin 2) M).symm
  rw [h0, h1, ← add_lie]
  unfold leftBond
  rw [← Op.embed_add, ← Results.XXZ.NoHigherLocalCharges.ZeroField.embed_lie]

private lemma lie_fieldOp3_rightBond (M : Matrix (Fin 2) (Fin 2) ℂ) (A : Op (Fin 2) (Fin 2)) :
    ⁅fieldOp 3 M, rightBond A⁆ =
      rightBond ⁅Op.site M (0 : Fin 2) + Op.site M (1 : Fin 2), A⁆ := by
  rw [fieldOp3_eq_sum, add_lie, add_lie]
  have h0 : ⁅Op.site M (0 : Fin 3), rightBond A⁆ = 0 :=
    (commute_site_embed _ (0 : Fin 3) (fun a => by fin_cases a <;> decide) M A).lie_eq
  rw [h0, zero_add]
  have h1 : Op.site M (1 : Fin 3) = rightBond (Op.site M (0 : Fin 2)) := by
    unfold rightBond; exact (embed_site_eq (shift 1 (by decide : 2 ≤ 3)) (0 : Fin 2) M).symm
  have h2 : Op.site M (2 : Fin 3) = rightBond (Op.site M (1 : Fin 2)) := by
    unfold rightBond; exact (embed_site_eq (shift 1 (by decide : 2 ≤ 3)) (1 : Fin 2) M).symm
  rw [h1, h2, ← add_lie]
  unfold rightBond
  rw [← Op.embed_add, ← Results.XXZ.NoHigherLocalCharges.ZeroField.embed_lie]

private lemma siteField_two_eq (p : Parameters) :
    Op.site (siteField p) (0 : Fin 2) + Op.site (siteField p) (1 : Fin 2) =
      firstSite (zeeman (fieldVector p)) + secondSite (zeeman (fieldVector p)) := by
  have hze : zeeman (fieldVector p) = Op.site (siteField p) (0 : Fin 1) := by
    unfold zeeman fieldVector siteField
    ext s t
    simp [Op.site, Op.tensor_apply, Fin.sum_univ_three, PauliWord.matrix, PauliString.toOp]
  rw [hze]
  congr 1
  · unfold firstSite; exact (embed_site_eq (shift 0 (by decide : 1 ≤ 2)) (0 : Fin 1) (siteField p)).symm
  · unfold secondSite; exact (embed_site_eq (shift 1 (by decide : 1 ≤ 2)) (0 : Fin 1) (siteField p)).symm

private lemma growRight_eq_comm_bonds (h K : Op (Fin 2) (Fin 2)) :
    growRight h K = ⁅leftBond K, rightBond h⁆ := by
  unfold growRight leftBond rightBond
  congr 1 <;> (congr 1; ext i; fin_cases i <;> rfl)

private lemma growLeft_eq_comm_bonds (h K : Op (Fin 2) (Fin 2)) :
    growLeft h K = ⁅leftBond h, rightBond K⁆ := by
  unfold growLeft leftBond rightBond
  congr 1 <;> (congr 1; ext i; fin_cases i <;> rfl)

private lemma string1_eq_comm_bonds (h : Op (Fin 2) (Fin 2)) :
    string h 1 = ⁅leftBond h, rightBond h⁆ := by
  rw [← string_right h 0, string_zero, growRight_eq_comm_bonds]

private lemma internalBracket1_eq (h : Op (Fin 2) (Fin 2)) :
    internalBracket h (string h 1) = ⁅leftBond h + rightBond h, ⁅leftBond h, rightBond h⁆⁆ := by
  rw [string1_eq_comm_bonds, internalBracket, Fin.sum_univ_two, add_lie]
  congr 1
  · congr 1; congr 1; ext i; fin_cases i <;> rfl
  · congr 1; congr 1; ext i; fin_cases i <;> rfl

private lemma base_indep_of_cofactor {p : Parameters}
    (hstrict : HokkyoNonintegrability.IsStrictPart (bondDensity p) (bondDensity p))
    (hinj : HokkyoNonintegrability.InjectiveInteraction (bondDensity p))
    (hcof : ¬ Commute p.J p.J.adjugate.transpose)
    {a d : ℂ}
    (heq : a • ((singleExtensions (bondDensity p) hstrict hinj).corrections 0).mkQ
        (read1 (internalBracket (bondDensity p) (string (bondDensity p) 1) +
          ⁅fieldOp 3 (siteField p), string (bondDensity p) 1⁆)) =
      d • ((singleExtensions (bondDensity p) hstrict hinj).corrections 0).mkQ
        (read1 (string (bondDensity p) 1))) :
    a = 0 := by
  let h := bondDensity p
  let T := singleExtensions h hstrict hinj
  have hsub0 : (T.corrections 0).mkQ
      (read1 (a • (internalBracket h (string h 1) + ⁅fieldOp 3 (siteField p), string h 1⁆) -
        d • string h 1)) = 0 := by
    rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul]
    exact sub_eq_zero.mpr heq
  change Submodule.Quotient.mk _ = 0 at hsub0
  rw [Submodule.Quotient.mk_eq_zero] at hsub0
  obtain ⟨X, hX⟩ := hsub0
  let K : Op (Fin 2) (Fin 2) := realize two_pos (fun _ : Fin 1 => X ()) 0
  have hreadK : read1 K = X := by
    funext _ m x y
    exact congrFun (congrFun (congrFun (congrFun (read_realize two_pos (fun _ : Fin 1 => X ())) 0) m) x) y
  have hdiff0 : read1 (a • (internalBracket h (string h 1) + ⁅fieldOp 3 (siteField p), string h 1⁆) -
      d • string h 1 - (growRight h K - growLeft h K)) = 0 := by
    rw [map_sub, map_sub, map_sub, read1_growRight h hstrict hinj, read1_growLeft h hstrict hinj, hreadK]
    exact sub_eq_zero.mpr (by rw [← map_sub]; exact hX.symm)
  obtain ⟨i, j, hgap_ne⟩ := exists_gap_of_cofactor hcof
  have hgc := pauli_coeff_zero_of_read1_zero (b := .I) (axis_ne_I i) (axis_ne_I j) hdiff0
  change (gap i j).coeff _ = 0 at hgc
  rw [PauliWord.coeff_sub, PauliWord.coeff_sub, PauliWord.coeff_sub, PauliWord.coeff_smul,
    PauliWord.coeff_add, PauliWord.coeff_smul, growRight_eq_comm_bonds, growLeft_eq_comm_bonds,
    internalBracket1_eq, string1_eq_comm_bonds, gap_coeff_comm_bonds, gap_coeff_comm_bonds,
    gap_coeff_comm_bonds] at hgc
  have hfield_gap : (gap i j).coeff ⁅fieldOp 3 (siteField p), ⁅leftBond h, rightBond h⁆⁆ = 0 := by
    rw [leibniz_lie, lie_fieldOp3_leftBond, lie_fieldOp3_rightBond, PauliWord.coeff_add,
      gap_coeff_comm_bonds, gap_coeff_comm_bonds, add_zero]
  rw [hfield_gap, add_zero, mul_zero, sub_zero, sub_self, sub_zero] at hgc
  rw [← bondDensity_eq] at hgap_ne
  exact (mul_eq_zero.mp hgc).resolve_right hgap_ne

private lemma base_indep_of_normal_torque {p : Parameters}
    (hstrict : HokkyoNonintegrability.IsStrictPart (bondDensity p) (bondDensity p))
    (hinj : HokkyoNonintegrability.InjectiveInteraction (bondDensity p))
    (hdet : p.J.det ≠ 0) (hnorm : p.J * p.J.transpose = p.J.transpose * p.J)
    (htorque : Matrix.of (torque (fieldVector p) (couplings p)) ≠ 0)
    {a d : ℂ}
    (heq : a • ((singleExtensions (bondDensity p) hstrict hinj).corrections 0).mkQ
        (read1 (internalBracket (bondDensity p) (string (bondDensity p) 1) +
          ⁅fieldOp 3 (siteField p), string (bondDensity p) 1⁆)) =
      d • ((singleExtensions (bondDensity p) hstrict hinj).corrections 0).mkQ
        (read1 (string (bondDensity p) 1))) :
    a = 0 := by
  let h := bondDensity p
  let A := couplings p
  let D := Matrix.of (torque (fieldVector p) A)
  let T := singleExtensions h hstrict hinj
  have hsub0 : (T.corrections 0).mkQ
      (read1 (a • (internalBracket h (string h 1) + ⁅fieldOp 3 (siteField p), string h 1⁆) -
        d • string h 1)) = 0 := by
    rw [map_sub, map_smul, map_smul, map_sub, map_smul, map_smul]
    exact sub_eq_zero.mpr heq
  change Submodule.Quotient.mk _ = 0 at hsub0
  rw [Submodule.Quotient.mk_eq_zero] at hsub0
  obtain ⟨X, hX⟩ := hsub0
  let K : Op (Fin 2) (Fin 2) := realize two_pos (fun _ : Fin 1 => X ()) 0
  have hreadK : read1 K = X := by
    funext _ m x y
    exact congrFun (congrFun (congrFun (congrFun (read_realize two_pos (fun _ : Fin 1 => X ())) 0) m) x) y
  let Kmat := pauliTable2 K
  have hKeq : read1 K = read1 (exchange Kmat) := read1_eq_read1_exchange K
  have hdiff0 : read1 (a • (internalBracket h (string h 1) + ⁅fieldOp 3 (siteField p), string h 1⁆) -
      d • string h 1 - (growRight h (exchange Kmat) - growLeft h (exchange Kmat))) = 0 := by
    rw [map_sub, map_sub, map_sub, read1_growRight h hstrict hinj, read1_growLeft h hstrict hinj,
      ← hKeq, hreadK]
    exact sub_eq_zero.mpr (by rw [← map_sub]; exact hX.symm)
  have hnormC : Commute A A.transpose := by
    change A * A.transpose = A.transpose * A
    have htr : A.transpose = Complex.ofRealHom.mapMatrix p.J.transpose := rfl
    change Complex.ofRealHom.mapMatrix p.J * Complex.ofRealHom.mapMatrix p.J.transpose =
      Complex.ofRealHom.mapMatrix p.J.transpose * Complex.ofRealHom.mapMatrix p.J
    rw [← map_mul, ← map_mul, hnorm]
  have hloc : ∃ K0, ReshetikhinCondition.LocalIdentity (exchange A) K0 :=
    ⟨_, normal_localIdentity hnormC⟩
  obtain ⟨K0, hK0⟩ := hloc
  have hint_coeff (i e j : Fin 3) :
      PauliWord.coeff (![axis i, axis e, axis j] : PauliWord 3) (internalBracket h (string h 1)) = 0 := by
    rw [internalBracket1_eq]; dsimp only [h]; rw [bondDensity_eq]
    change PauliWord.coeff (![axis i, axis e, axis j] : PauliWord 3)
      ⁅leftBond (exchange A) + rightBond (exchange A), ⁅leftBond (exchange A), rightBond (exchange A)⁆⁆ = 0
    rw [show ⁅leftBond (exchange A) + rightBond (exchange A),
        ⁅leftBond (exchange A), rightBond (exchange A)⁆⁆ = rightBond K0 - leftBond K0 from hK0]
    have hmem : rightBond K0 - leftBond K0 ∈ Chain.rangeLE (Fin 2) .periodic 3 2 :=
      Submodule.sub_mem _
        (Chain.embed_shift_mem_rangeLE (by decide) le_rfl (Finset.mem_univ (1 : Fin 3)) K0)
        (Chain.embed_shift_mem_rangeLE (by decide) le_rfl (Finset.mem_univ (0 : Fin 3)) K0)
    apply PauliWord.coeff_eq_zero_of_not_within hmem
    rintro (hid | ⟨s, inside⟩)
    · exact axis_ne_I i (hid 0)
    · obtain ⟨a0, ha0, ea0⟩ := inside 0 (axis_ne_I i)
      obtain ⟨a1, ha1, ea1⟩ := inside 1 (axis_ne_I e)
      obtain ⟨a2, ha2, ea2⟩ := inside 2 (axis_ne_I j)
      have h01 : a0 ≠ a1 := fun he => (by decide : (0 : Fin 3) ≠ 1) (ea0.trans (he ▸ ea1.symm))
      have h02 : a0 ≠ a2 := fun he => (by decide : (0 : Fin 3) ≠ 2) (ea0.trans (he ▸ ea2.symm))
      have h12 : a1 ≠ a2 := fun he => (by decide : (1 : Fin 3) ≠ 2) (ea1.trans (he ▸ ea2.symm))
      omega
  have hfield_eq : ⁅fieldOp 3 (siteField p), string h 1⁆ =
      (2 * Complex.I) • (⁅leftBond (exchange D), rightBond (exchange A)⁆ +
        ⁅leftBond (exchange A), rightBond (exchange D)⁆) := by
    rw [string1_eq_comm_bonds, leibniz_lie, lie_fieldOp3_leftBond, lie_fieldOp3_rightBond,
      siteField_two_eq]
    dsimp only [h]; rw [bondDensity_eq, zeeman_commutator]
    change ⁅leftBond ((2 * Complex.I) • exchange D), rightBond (exchange A)⁆ +
        ⁅leftBond (exchange A), rightBond ((2 * Complex.I) • exchange D)⁆ = _
    simp only [leftBond, rightBond, Op.embed_smul, smul_lie, lie_smul, ← smul_add]
  have htriple (i e j : Fin 3) :
      triple (Kmat - (a * (2 * Complex.I)) • D + (d / 2) • A) A i e j =
        triple A (Kmat + (a * (2 * Complex.I)) • D - (d / 2) • A) i e j := by
    have hz := pauli_coeff_zero_of_read1_zero (b := axis e) (axis_ne_I i) (axis_ne_I j) hdiff0
    rw [PauliWord.coeff_sub, PauliWord.coeff_sub, PauliWord.coeff_sub, PauliWord.coeff_smul,
      PauliWord.coeff_add, PauliWord.coeff_smul, hint_coeff i e j, zero_add, hfield_eq,
      PauliWord.coeff_smul, PauliWord.coeff_add, string1_eq_comm_bonds, growRight_eq_comm_bonds,
      growLeft_eq_comm_bonds] at hz
    dsimp only [h] at hz
    rw [bondDensity_eq, bond_coefficient_three, bond_coefficient_three,
      bond_coefficient_three, bond_coefficient_three, bond_coefficient_three] at hz
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have hlin : (2 * Complex.I) * (a * ((2 * Complex.I) * (triple D A i e j + triple A D i e j)) -
        d * triple A A i e j - (triple Kmat A i e j - triple A Kmat i e j)) = 0 := by
      linear_combination hz
    have h0 := (mul_eq_zero.mp hlin).resolve_left h2i
    have htl_sub (M₁ M₂ N : Matrix (Fin 3) (Fin 3) ℂ) (r : ℂ) :
        triple (M₁ - r • M₂) N i e j = triple M₁ N i e j - r * triple M₂ N i e j := by
      fin_cases e <;> simp [triple, XYZZeroField.cross] <;> ring
    have htl_add (M₁ M₂ N : Matrix (Fin 3) (Fin 3) ℂ) (r : ℂ) :
        triple (M₁ + r • M₂) N i e j = triple M₁ N i e j + r * triple M₂ N i e j := by
      fin_cases e <;> simp [triple, XYZZeroField.cross] <;> ring
    have htr_add (N M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ) (r : ℂ) :
        triple N (M₁ + r • M₂) i e j = triple N M₁ i e j + r * triple N M₂ i e j := by
      fin_cases e <;> simp [triple, XYZZeroField.cross] <;> ring
    have htr_sub (N M₁ M₂ : Matrix (Fin 3) (Fin 3) ℂ) (r : ℂ) :
        triple N (M₁ - r • M₂) i e j = triple N M₁ i e j - r * triple N M₂ i e j := by
      fin_cases e <;> simp [triple, XYZZeroField.cross] <;> ring
    rw [htl_add, htl_sub, htr_sub, htr_add]
    linear_combination -h0
  have hdetA : A.det ≠ 0 := by
    change (Complex.ofRealHom.mapMatrix p.J).det ≠ 0
    rw [← RingHom.map_det]
    exact Complex.ofReal_ne_zero.mpr hdet
  obtain ⟨lam, hL, hR⟩ := eq_smul_pair_of_det hdetA _ _ htriple
  have hrel : (4 * Complex.I * a) • D - d • A = 0 := by
    have hsub := congrArg₂ (· - ·) hR hL
    rw [sub_self] at hsub
    have heq2 : (Kmat + (a * (2 * Complex.I)) • D - (d / 2) • A) -
        (Kmat - (a * (2 * Complex.I)) • D + (d / 2) • A) =
        (4 * Complex.I * a) • D - d • A := by
      ext u v; simp; ring
    rwa [heq2] at hsub
  -- Multiply by A⁻¹ on the left and take trace: tr(A⁻¹ D) = 0 while tr(A⁻¹ A) = 3
  have hAinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdetA)
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdetA)
  let Cb : Matrix (Fin 3) (Fin 3) ℂ := Complex.ofRealHom.mapMatrix (crossMatrix p.b)
  have hD_comm : D = Cb * A - A * Cb := by
    ext u v
    change torque (fieldVector p) A u v = _
    rw [torque_entry]
    change (Complex.ofRealHom.mapMatrix (crossMatrix p.b * p.J - p.J * crossMatrix p.b)) u v = _
    rw [map_sub, map_mul, map_mul]
    rfl
  have htrD : (A⁻¹ * D).trace = 0 := by
    rw [hD_comm, Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc A⁻¹ A Cb, hAinv, Matrix.one_mul,
      ← Matrix.mul_assoc A⁻¹ Cb A, Matrix.trace_mul_cycle, hAAinv, Matrix.one_mul, sub_self]
  have htr_rel := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (A⁻¹ * M).trace) hrel
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.mul_zero,
    Matrix.trace_zero, htrD, hAinv, smul_zero, zero_sub, Matrix.trace_one, Fintype.card_fin] at htr_rel
  have hd0 : d = 0 := by
    have : -(d * 3) = 0 := by simpa [smul_eq_mul] using htr_rel
    exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_right (by norm_num)
  rw [hd0, zero_smul, sub_zero] at hrel
  have h4ia0 : 4 * Complex.I * a = 0 := (smul_eq_zero.mp hrel).resolve_right htorque
  exact (mul_eq_zero.mp h4ia0).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)

/-! ### Open-chain drop theorem and interaction range -/

private lemma open_unique_pair_of_rank_or_det {p : Parameters}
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
    rw [map_sub, read1_growRight h hstrict hinj, read1_growLeft h hstrict hinj, ← hMX, ← hMY, hAX, hAY]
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

private lemma open_conserved_drop {p : Parameters}
    (hstrict : HokkyoNonintegrability.IsStrictPart (bondDensity p) (bondDensity p))
    (hinj : HokkyoNonintegrability.InjectiveInteraction (bondDensity p))
    (unique_pair : ∀ X Y : SingleTable 0,
      (singleExtensions (bondDensity p) hstrict hinj).right 0 X =
      (singleExtensions (bondDensity p) hstrict hinj).left 0 Y →
      ∃ c : ℂ, X = c • read1 (bondDensity p) ∧ Y = c • read1 (bondDensity p))
    (base_indep : ∀ a d : ℂ,
      a • ((singleExtensions (bondDensity p) hstrict hinj).corrections 0).mkQ
          (read1 (internalBracket (bondDensity p) (string (bondDensity p) 1) +
            ⁅fieldOp 3 (siteField p), string (bondDensity p) 1⁆)) =
        d • ((singleExtensions (bondDensity p) hstrict hinj).corrections 0).mkQ
          (read1 (string (bondDensity p) 1)) → a = 0)
    {n N : ℕ} (room : 2 * (n + 4) ≤ N)
    (Q : Op (Fin 2) (Fin N)) (localQ : Q ∈ Chain.rangeLE (Fin 2) .openFree N (n + 3))
    (conserved : ⁅hamiltonian .openFree p N, Q⁆ = 0) :
    Q ∈ Chain.rangeLE (Fin 2) .openFree N (n + 2) := by
  let h := bondDensity p
  let T := singleExtensions h hstrict hinj
  let fits : n + 3 ≤ N := by omega
  let small : n + 2 ≤ N := by omega
  let big : n + 4 ≤ N := by omega
  obtain ⟨A, rfl⟩ := (mem_rangeOpen_iff_assembleOpen (by omega) fits Q).mp localQ
  -- Order `n + 4` equation
  have hord4 : assembleOpen big (fun r => growLeft h (A ⟨r.val + 1, by omega⟩) -
      growRight h (A ⟨r.val, by omega⟩)) ∈ Chain.rangeLE (Fin 2) .openFree N (n + 3) := by
    rw [openHamiltonian_lie_assembleOpen p big A] at conserved
    have heq := eq_neg_of_add_eq_zero_left conserved
    rw [heq]
    exact Submodule.neg_mem _ (assembleOpen_mem_range fits _)
  have hstep4 : ∀ r : Fin (N - (n + 3) + 1 - 1),
      T.right (n + 1) (read1 (A ⟨r.val, by omega⟩)) =
      T.left (n + 1) (read1 (A ⟨r.val + 1, by omega⟩)) := by
    have hall := (assembleOpen_lower (n := n + 2) (by omega) _).mp hord4
    intro r
    have hr := hall ⟨r.val, by omega⟩
    rw [map_sub, read1_growLeft h hstrict hinj, read1_growRight h hstrict hinj, sub_eq_zero] at hr
    exact hr.symm
  obtain ⟨c, hc⟩ := chain_multiple h hstrict hinj unique_pair (n + 1) (N - (n + 3) + 1)
    (by omega) (fun s => read1 (A s)) hstep4
  -- Subtract `c • assembleOpen fits (fun _ => string h (n + 1))`
  let B : OpenDensity N (n + 3) := A - c • (fun _ => string h (n + 1))
  have hBzero : ∀ s, read1 (B s) = 0 := by
    intro s
    change read1 (A s - c • string h (n + 1)) = 0
    rw [map_sub, map_smul, read1_string_eq_iterated h hstrict hinj (n + 1), hc s, sub_self]
  have hBsmall : assembleOpen fits B ∈ Chain.rangeLE (Fin 2) .openFree N (n + 2) :=
    (assembleOpen_lower (n := n + 1) (by omega) B).mpr hBzero
  obtain ⟨D, hD⟩ := (mem_rangeOpen_iff_assembleOpen (by omega) small _).mp hBsmall
  let C := assembleOpen fits (fun _ => string h (n + 1))
  have hsplit : assembleOpen fits A = c • C + assembleOpen small D := by
    rw [hD]
    change assembleOpen fits A = c • assembleOpen fits _ + assembleOpen fits (A - _)
    rw [map_sub, map_smul, add_sub_cancel]
  -- Order `n + 3` equation
  let W0 : Op (Fin 2) (Fin (n + 3)) :=
    internalBracket h (string h (n + 1)) + ⁅fieldOp (n + 3) (siteField p), string h (n + 1)⁆
  have hC_lie : ⁅hamiltonian .openFree p N, C⁆ = assembleOpen fits (fun _ => W0) := by
    unfold C
    rw [openHamiltonian_lie_assembleOpen p big]
    have hz : (fun _ : Fin (N - (n + 4) + 1) =>
        growLeft h (string h (n + 1)) - growRight h (string h (n + 1))) = 0 := by
      funext _; simp [string_left, string_right]
    rw [hz, map_zero, zero_add]
  have hord3 : assembleOpen fits (fun s => c • W0 + (growLeft h (D ⟨s.val + 1, by omega⟩) -
      growRight h (D ⟨s.val, by omega⟩))) ∈ Chain.rangeLE (Fin 2) .openFree N (n + 2) := by
    rw [hsplit, lie_add, lie_smul, hC_lie, openHamiltonian_lie_assembleOpen p fits D] at conserved
    have hsum : assembleOpen fits (fun s => c • W0 + (growLeft h (D ⟨s.val + 1, by omega⟩) -
        growRight h (D ⟨s.val, by omega⟩))) +
      assembleOpen small (fun s => internalBracket h (D s) +
        ⁅fieldOp (n + 2) (siteField p), D s⁆) = 0 := by
      have hm : c • assembleOpen fits (fun _ => W0) +
          assembleOpen fits (fun s => growLeft h (D ⟨s.val + 1, by omega⟩) -
            growRight h (D ⟨s.val, by omega⟩)) =
        assembleOpen fits (fun s => c • W0 + (growLeft h (D ⟨s.val + 1, by omega⟩) -
          growRight h (D ⟨s.val, by omega⟩))) := by
        rw [← map_smul, ← map_add]; rfl
      rw [← hm, add_assoc]
      exact conserved
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact Submodule.neg_mem _ (assembleOpen_mem_range small _)
  have hEq3 : ∀ s : Fin (N - (n + 3) + 1),
      T.right n (read1 (D ⟨s.val, by omega⟩)) - T.left n (read1 (D ⟨s.val + 1, by omega⟩)) =
        c • read1 W0 := by
    have hall := (assembleOpen_lower (n := n + 1) (by omega) _).mp hord3
    intro s
    have hs := hall s
    rw [map_add, map_smul, map_sub, read1_growLeft h hstrict hinj, read1_growRight h hstrict hinj] at hs
    have : c • read1 W0 = T.right n (read1 (D ⟨s.val, by omega⟩)) -
        T.left n (read1 (D ⟨s.val + 1, by omega⟩)) := by
      have h1 := eq_neg_of_add_eq_zero_left hs
      rw [h1, neg_sub]
    exact this.symm
  -- Take consecutive differences `Δ s = read1 (D s) - read1 (D (s + 1))`
  let Δ : Fin (N - (n + 3) + 1) → SingleTable n :=
    fun s => read1 (D ⟨s.val, by omega⟩) - read1 (D ⟨s.val + 1, by omega⟩)
  have hΔstep : ∀ r : Fin (N - (n + 3) + 1 - 1),
      T.right n (Δ ⟨r.val, by omega⟩) = T.left n (Δ ⟨r.val + 1, by omega⟩) := by
    intro r
    have h1 := hEq3 ⟨r.val, by omega⟩
    have h2 := hEq3 ⟨r.val + 1, by omega⟩
    have hsub := congrArg₂ (· - ·) h1 h2
    dsimp only at hsub
    rw [sub_self] at hsub
    simp only [Δ, map_sub]
    exact sub_eq_zero.mp (by rw [← hsub]; abel)
  obtain ⟨c', hc'⟩ := chain_multiple h hstrict hinj unique_pair n (N - (n + 3) + 1)
    (by omega) Δ hΔstep
  -- Plug `Δ 0 = c' • iterated (read1 h) n` into `hEq3 0`
  have h0 := hEq3 ⟨0, by omega⟩
  have hΔ0 : read1 (D ⟨1, by omega⟩) = read1 (D ⟨0, by omega⟩) - c' • T.iterated (read1 h) n := by
    have hd := hc' ⟨0, by omega⟩
    dsimp only [Δ] at hd
    rw [← hd]; abel
  rw [hΔ0, map_sub, map_smul] at h0
  have hdiff_eq : T.difference n (read1 (D ⟨0, by omega⟩)) =
      c • read1 W0 - c' • T.iterated (read1 h) (n + 1) := by
    change T.right n _ - T.left n _ = _
    have hiter : T.left n (T.iterated (read1 h) n) = T.iterated (read1 h) (n + 1) := rfl
    rw [← hiter, ← h0]; abel
  -- Project into `T.Obstruction n`
  have hquot : (T.corrections n).mkQ (c • read1 W0 - c' • T.iterated (read1 h) (n + 1)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨read1 (D ⟨0, by omega⟩), hdiff_eq⟩
  rw [map_sub, map_smul, map_smul, sub_eq_zero] at hquot
  have h2 := congrArg (fun x => (2 : ℂ) • x) hquot
  rw [smul_comm (2 : ℂ) c, total_obstruction_prolong h (siteField p) hstrict hinj n,
    mkQ_iterated_eq h hstrict hinj n, ← smul_assoc (2 : ℂ) c',
    ← smul_assoc c ((n + 2 : ℕ) : ℂ),
    ← LinearMap.map_smul ((singleExtensions h hstrict hinj).iteratedProlong n),
    ← LinearMap.map_smul ((singleExtensions h hstrict hinj).iteratedProlong n)] at h2
  simp only [smul_eq_mul] at h2
  have h0eq := T.iteratedProlong_injective n h2
  have hcn0 : c * ((n + 2 : ℕ) : ℂ) = 0 := base_indep _ _ h0eq
  have hc0 : c = 0 := (mul_eq_zero.mp hcn0).resolve_right (by exact_mod_cast (show n + 2 ≠ 0 by omega))
  rw [hsplit, hc0, zero_smul, zero_add]
  exact assembleOpen_mem_range small D

private lemma open_interactionRange {p : Parameters} (hpos : 0 < p.J.rank) :
    Lean4QIntegrability.NoHigherLocalCharges.IsInteractionRange
      (SpinHalfNearestNeighbor.openFree.family p) 2 := by
  refine ⟨⟨0, fun N _ _ => hamiltonian_mem_rangeLE .openFree p N⟩, ?_⟩
  rintro t ⟨M, ht⟩
  by_contra hlt
  let N := max M 3
  have hN : N ∈ (SpinHalfNearestNeighbor.openFree.family p).sizes := by
    change 1 ≤ max M 3; omega
  have hmem1 : hamiltonian .openFree p N ∈ Chain.rangeLE (Fin 2) .openFree N 1 :=
    Chain.rangeLE_mono (by omega : t ≤ 1) (ht N hN (le_max_left M 3))
  obtain ⟨a, b, hab⟩ := rank_pos_iff_entry.mp hpos
  let w : PauliWord N := fun i =>
    if i.val = 0 then axis a else if i.val = 1 then axis b else .I
  have hnot1 : ¬ w.Within 1 := by
    rintro (hid | ⟨s, inside⟩)
    · exact axis_ne_I a (by simpa [w] using hid ⟨0, by omega⟩)
    · obtain ⟨d0, hd0, e0⟩ := inside ⟨0, by omega⟩ (by simpa [w] using axis_ne_I a)
      obtain ⟨d1, hd1, e1⟩ := inside ⟨1, by omega⟩ (by simpa [w] using axis_ne_I b)
      have : d0 = d1 := by omega
      have h01 : (⟨0, by omega⟩ : Fin N) = ⟨1, by omega⟩ := by rw [e0, this, ← e1]
      have := congrArg Fin.val h01; dsimp at this; omega
  have hw0 : w.coeff (hamiltonian .openFree p N) = 0 :=
    PauliWord.coeff_eq_zero_of_not_within hmem1 w hnot1
  rw [openHamiltonian_eq p (by omega : 2 ≤ N), PauliWord.coeff_add] at hw0
  have hfield0 : w.coeff (fieldOp N (siteField p)) = 0 := by
    have hfm : fieldOp N (siteField p) ∈ Chain.rangeLE (Fin 2) .openFree N 1 := by
      refine Submodule.sum_mem _ fun j _ => ?_
      have hj : j.val + 1 ≤ N := by omega
      have hsite : Op.site (siteField p) j =
          Op.embed (within j.val hj) (Op.site (siteField p) (0 : Fin 1)) :=
        (embed_site_eq (within j.val hj) (0 : Fin 1) (siteField p)).symm
      rw [hsite]
      exact embed_within_mem_rangeOpen le_rfl j.val hj _
    exact PauliWord.coeff_eq_zero_of_not_within hfm w hnot1
  rw [hfield0, add_zero] at hw0
  -- Evaluate `w.coeff (assembleOpen _ (fun _ => bondDensity p))` = `p.J a b`
  have hex : w.coeff (assembleOpen (by omega : 2 ≤ N) (fun _ => bondDensity p)) = (p.J a b : ℂ) := by
    change w.coeff (∑ s : Fin (N - 2 + 1), Op.embed (within s.val (by omega)) (bondDensity p)) = _
    rw [PauliWord.coeff_sum, Finset.sum_eq_single ⟨0, by omega⟩]
    · unfold bondDensity
      rw [Op.embed_sum]
      simp only [Op.embed_sum, Op.embed_smul, PauliWord.coeff_sum, PauliWord.coeff_smul]
      have hterm (u v : Fin 3) :
          w.coeff (Op.embed (within 0 (by omega : 0 + 2 ≤ N)) (PauliWord.matrix ![axis u, axis v])) =
            if a = u ∧ b = v then 1 else 0 := by
        have hemb : Op.embed (within 0 (by omega : 0 + 2 ≤ N)) (PauliWord.matrix ![axis u, axis v]) =
            PauliWord.matrix (fun i : Fin N => if i.val = 0 then axis u else if i.val = 1 then axis v else .I) := by
          refine PauliWord.embed_matrix _ ![axis u, axis v] _ (fun k => ?_) (fun i hi => ?_)
          · have hw0v : (within 0 (by omega : 0 + 2 ≤ N) (0 : Fin 2)).val = 0 := rfl
            have hw1v : (within 0 (by omega : 0 + 2 ≤ N) (1 : Fin 2)).val = 1 := rfl
            fin_cases k
            · simp [hw0v]
            · simp [hw1v]
          · have hw0v : (within 0 (by omega : 0 + 2 ≤ N) (0 : Fin 2)).val = 0 := rfl
            have hw1v : (within 0 (by omega : 0 + 2 ≤ N) (1 : Fin 2)).val = 1 := rfl
            have hi0 : i.val ≠ 0 := fun h => hi ⟨0, Fin.ext (by omega)⟩
            have hi1 : i.val ≠ 1 := fun h => hi ⟨1, Fin.ext (by omega)⟩
            simp [hi0, hi1]
        rw [hemb, PauliWord.coeff_matrix]
        by_cases h1 : a = u ∧ b = v
        · rcases h1 with ⟨rfl, rfl⟩; simp [w]
        · rw [ite_eq_right h1, ite_eq_right]
          intro heq
          apply h1
          have c0 := congrFun heq ⟨0, by omega⟩
          have c1 := congrFun heq ⟨1, by omega⟩
          simp only [w, ↓reduceIte, Nat.one_ne_zero] at c0 c1
          exact ⟨by fin_cases a <;> fin_cases u <;> simp_all [axis],
            by fin_cases b <;> fin_cases v <;> simp_all [axis]⟩
      simp_rw [hterm]
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three]
    · intro s _ hs
      have hspos : 1 ≤ s.val := by
        by_contra h0; exact hs (Fin.ext (by dsimp; omega))
      unfold bondDensity
      simp only [Op.embed_sum, Op.embed_smul, PauliWord.coeff_sum, PauliWord.coeff_smul]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      have hemb : Op.embed (within s.val (by omega : s.val + 2 ≤ N)) (PauliWord.matrix ![axis u, axis v]) =
          PauliWord.matrix (fun i : Fin N => if i.val = s.val then axis u else if i.val = s.val + 1 then axis v else .I) := by
        refine PauliWord.embed_matrix _ ![axis u, axis v] _ (fun k => ?_) (fun i hi => ?_)
        · fin_cases k <;> simp [within]
        · have hi0 : i.val ≠ s.val := fun h => hi ⟨0, Fin.ext (by simp [within, h])⟩
          have hi1 : i.val ≠ s.val + 1 := fun h => hi ⟨1, Fin.ext (by simp [within, h])⟩
          simp [hi0, hi1]
      rw [hemb, PauliWord.coeff_matrix, ite_eq_right, mul_zero]
      intro heq
      have c0 := congrFun heq ⟨0, by omega⟩
      simp only [w, ↓reduceIte, show (0 : ℕ) ≠ s.val by omega, show (0 : ℕ) ≠ s.val + 1 by omega] at c0
      exact axis_ne_I a c0
    · simp
  rw [hex] at hw0
  exact hab (Complex.ofReal_eq_zero.mp hw0)

private lemma open_satisfies_of_engine {p : Parameters} (hrank : 2 ≤ p.J.rank)
    (hpair : ∀ X Y : Matrix (Fin 3) (Fin 3) ℂ,
      (∀ i e j, triple X (couplings p) i e j = triple (couplings p) Y i e j) →
      ∃ c : ℂ, X = c • couplings p ∧ Y = c • couplings p)
    (hobs : ¬ Commute p.J p.J.adjugate.transpose ∨
      (p.J.det ≠ 0 ∧ p.J * p.J.transpose = p.J.transpose * p.J ∧
        Matrix.of (torque (fieldVector p) (couplings p)) ≠ 0)) :
    Lean4QIntegrability.NoHigherLocalCharges.Satisfies (SpinHalfNearestNeighbor.openFree.family p) := by
  have hstrict : HokkyoNonintegrability.IsStrictPart (bondDensity p) (bondDensity p) := by
    have h0 := hokkyoDensity_isStrictPart ⟨p.J, 0⟩
    have hz : XXZAxialField.zeeman (XXZAxialField.fieldVector (⟨p.J, 0⟩ : Parameters)) = 0 := by
      simp [XXZAxialField.zeeman, XXZAxialField.fieldVector]
    have hf : firstSite (0 : Op (Fin 2) (Fin 1)) = 0 := by
      ext s t; simp [firstSite, Op.embed_apply]
    have hbd : RankTwoDifferentKernels.hokkyoDensity ⟨p.J, 0⟩ = bondDensity p := by
      unfold RankTwoDifferentKernels.hokkyoDensity
      rw [hz, hf, add_zero]; rfl
    rwa [hbd] at h0
  have hinj : HokkyoNonintegrability.InjectiveInteraction (bondDensity p) :=
    injectiveInteraction_of_rank hrank
  have hup := open_unique_pair_of_rank_or_det hstrict hinj hpair
  have hindep : ∀ a d : ℂ,
      a • ((singleExtensions (bondDensity p) hstrict hinj).corrections 0).mkQ
          (read1 (internalBracket (bondDensity p) (string (bondDensity p) 1) +
            ⁅fieldOp 3 (siteField p), string (bondDensity p) 1⁆)) =
        d • ((singleExtensions (bondDensity p) hstrict hinj).corrections 0).mkQ
          (read1 (string (bondDensity p) 1)) → a = 0 := by
    intro a d heq
    rcases hobs with hcof | ⟨hdet, hnorm, htorq⟩
    · exact base_indep_of_cofactor hstrict hinj hcof heq
    · exact base_indep_of_normal_torque hstrict hinj hdet hnorm htorq heq
  refine ⟨2, open_interactionRange (by omega), fun k hk => ⟨2 * (k + 2), fun N _ hB Q hQ => ?_⟩⟩
  have hstep : ∀ m : ℕ, m + 2 ≤ k →
      Q ∈ Chain.rangeLE (Fin 2) .openFree N (m + 2) →
      Q ∈ Chain.rangeLE (Fin 2) .openFree N 2 := by
    intro m
    induction m with
    | zero => intro _ h; exact h
    | succ m ih =>
      intro hmk hQm
      exact ih (by omega) (open_conserved_drop hstrict hinj hup hindep (by omega) Q hQm hQ.2.lie_eq)
  have hk_eq : (k - 2) + 2 = k := by omega
  exact hstep (k - 2) (by omega) (hk_eq ▸ hQ.1)

/-! ### Four Family IV open-chain theorems -/

private lemma open_applicable (p : Parameters) :
    Lean4QIntegrability.NoHigherLocalCharges.Applicable
      (SpinHalfNearestNeighbor.openFree.family p) :=
  ⟨le_rfl, fun M => ⟨max 2 M, by change 1 ≤ max 2 M; omega, le_max_right 2 M⟩,
    fun N _ => hamiltonian_isHermitian .openFree p N,
    2, 0, fun N _ _ => hamiltonian_mem_rangeLE .openFree p N⟩

private lemma det_complex_of_real {p : Parameters} (hd : p.J.det ≠ 0) :
    (couplings p).det ≠ 0 := by
  change (Complex.ofRealHom.mapMatrix p.J).det ≠ 0
  rw [← RingHom.map_det]
  exact Complex.ofReal_ne_zero.mpr hd

/-- Open-chain `NoHigherLocalCharges` on `rankTwoDifferentKernels`. -/
public theorem openRankTwoDifferentKernels :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.openFree.rankTwoDifferentKernels where
  nonempty := by
    let p : Parameters := ⟨!![0, 1, 0; 0, 0, 1; 0, 0, 0], 0⟩
    refine ⟨p, rank_two_iff_minor_and_det.mpr ⟨⟨0, 1, 1, 2, by norm_num [p]⟩,
      by norm_num [p, Matrix.det_fin_three]⟩, ?_⟩
    intro same
    have zero : p.J.mulVec ![1, 0, 0] = 0 := by
      funext a; fin_cases a <;> norm_num [p, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have contra := congrFun ((same _).mp zero) 1
    norm_num [p, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at contra
  applicable p _ := open_applicable p
  satisfies p hp := open_satisfies_of_engine hp.1.ge
    (fun X Y h => eq_smul_pair hp X Y h)
    (Or.inl (not_commute_cofactor hp))

private lemma xyz_torque {p : Parameters} (hp : xyzNonzeroField p) :
    Matrix.of (torque (fieldVector p) (couplings p)) ≠ 0 := by
  classical
  intro zero
  let A := crossMatrix p.b
  have commute : A * p.J = p.J * A := by
    apply sub_eq_zero.mp
    ext i j
    apply Complex.ofReal_eq_zero.mp
    rw [← torque_entry]
    exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) zero
  have skew : star A = -A := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, crossMatrix]
  let herm := Matrix.isHermitian_iff_isSymm.mpr hp.1
  let frame := Unitary.conjStarAlgAut ℝ _ herm.eigenvectorUnitary
  have diag : frame.symm p.J = Matrix.diagonal herm.eigenvalues :=
    (congrArg frame.symm (diagonalize_real p herm)).trans (frame.symm_apply_apply _)
  have count : (Finset.univ.image herm.eigenvalues).card = (Finset.univ : Finset (Fin 3)).card := by
    rw [← roots_eq_image p herm]; exact hp.2.2.1
  have unique := Finset.card_image_iff.mp count
  let B := frame.symm A
  have eq : B * Matrix.diagonal herm.eigenvalues = Matrix.diagonal herm.eigenvalues * B := by
    simpa only [map_mul, diag, B] using congrArg frame.symm commute
  have skewB : star B = -B := by rw [← map_star, skew, map_neg]
  have vanishes : B = 0 := by
    ext i j
    by_cases same : i = j
    · subst j
      have entry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i i) skewB
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, star_trivial,
        Matrix.neg_apply] at entry
      rw [Matrix.zero_apply]
      linarith
    · have entry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) eq
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at entry
      have diff : herm.eigenvalues j - herm.eigenvalues i ≠ 0 :=
        sub_ne_zero.mpr (fun h => same (unique (Finset.mem_univ j) (Finset.mem_univ i) h).symm)
      have prod : B i j * (herm.eigenvalues j - herm.eigenvalues i) = 0 := by linarith
      exact (mul_eq_zero.mp prod).resolve_right diff
  have aZero : A = 0 := by
    have := congrArg frame vanishes
    simpa [B] using this
  apply hp.2.2.2
  funext i
  fin_cases i
  · have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 1) aZero; simpa [A, crossMatrix] using this
  · have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) aZero; simpa [A, crossMatrix] using this
  · have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 0) aZero; simpa [A, crossMatrix] using this

/-- Open-chain `NoHigherLocalCharges` on `xyzNonzeroField`. -/
public theorem openXYZNonzeroField :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.openFree.xyzNonzeroField where
  nonempty := by
    let p : Parameters := ⟨Matrix.diagonal ![1, 2, 3], ![1, 0, 0]⟩
    have hsym : p.J.IsSymm := Matrix.isSymm_diagonal _
    have hdet : p.J.det ≠ 0 := by simp [p, Matrix.det_diagonal, Fin.prod_univ_three]
    have hrank : p.J.rank = 3 := rank_three_iff_det_ne_zero.mpr hdet
    have hroots : p.J.charpoly.roots.toFinset.card = 3 := by
      have herm := Matrix.isHermitian_iff_isSymm.mpr hsym
      rw [roots_eq_image p herm]
      have hcard : (Finset.univ.image herm.eigenvalues).card = 3 := by
        -- Eigenvalues of diag(1,2,3) are {1,2,3}
        have hcp : p.J.charpoly = (Polynomial.X - Polynomial.C 1) *
            ((Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 3)) := by
          rw [Matrix.charpoly_diagonal]
          simp [Fin.prod_univ_three, mul_assoc]
        rw [← roots_eq_image p herm, hcp]
        have h1 : ((Polynomial.X - Polynomial.C (1 : ℝ)) *
            ((Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 3))).roots = {1, 2, 3} := by
          rw [Polynomial.roots_mul, Polynomial.roots_mul, Polynomial.roots_X_sub_C,
            Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
          · rfl
          · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero 2) (Polynomial.X_sub_C_ne_zero 3)
          · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
              (mul_ne_zero (Polynomial.X_sub_C_ne_zero 2) (Polynomial.X_sub_C_ne_zero 3))
        rw [h1]
        have hfin : ({1, 2, 3} : Multiset ℝ).toFinset = {1, 2, 3} := by simp
        rw [hfin, Finset.card_insert_of_notMem (by norm_num),
          Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
      exact hcard
    exact ⟨p, hsym, hrank, hroots, fun h => by have := congrFun h 0; norm_num [p] at this⟩
  applicable p _ := open_applicable p
  satisfies p hp := by
    have hdet : p.J.det ≠ 0 := rank_three_iff_det_ne_zero.mp hp.2.1
    exact open_satisfies_of_engine (by rw [hp.2.1]; decide)
      (fun X Y h => eq_smul_pair_of_det (det_complex_of_real hdet) X Y h)
      (Or.inr ⟨hdet, by rw [show p.J.transpose = p.J from hp.1], xyz_torque hp⟩)

private lemma field_cross_apply (b u : Fin 3 → ℝ) :
    (crossMatrix b).mulVec u = crossProduct b u := by
  funext i
  fin_cases i <;> simp [crossMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

private lemma offAxis_torque {p : Parameters} (hp : xxzOffAxisField p) :
    Matrix.of (torque (fieldVector p) (couplings p)) ≠ 0 := by
  obtain ⟨a, c, u, _, _, distinct, unit, shape⟩ :=
    (uniaxial_iff p).mp ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have off := (fieldOnSimpleAxis_iff_multiple p unit distinct shape).not.mp hp.2.2.2
  have nonzero : crossProduct p.b u ≠ 0 := by
    obtain ⟨i, j, neq⟩ := (not_multiple_iff_minor unit).mp off
    intro vanishes
    have rows := congrFun vanishes
    fin_cases i <;> fin_cases j <;> simp_all [cross_apply, funext_iff, Fin.forall_fin_succ] <;> grind
  intro zero
  have commute : crossMatrix p.b * p.J = p.J * crossMatrix p.b := by
    apply sub_eq_zero.mp
    ext i j
    apply Complex.ofReal_eq_zero.mp
    rw [← torque_entry]
    exact congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A i j) zero
  have parallel : p.J.mulVec u = c • u := by
    rw [shape, axialMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.vecMulVec_mulVec, unit, MulOpposite.op_one, one_smul]
    module
  have perpendicular : p.J.mulVec (crossProduct p.b u) = a • crossProduct p.b u := by
    rw [shape, axialMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.vecMulVec_mulVec, dot_cross_self]
    simp
  have eq := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A.mulVec u) commute
  simp only [← Matrix.mulVec_mulVec, parallel, Matrix.mulVec_smul, field_cross_apply,
    perpendicular] at eq
  have product : (c - a) • crossProduct p.b u = 0 := by rw [sub_smul, eq, sub_self]
  exact nonzero ((smul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr distinct.symm))

/-- Open-chain `NoHigherLocalCharges` on `xxzOffAxisField`. -/
public theorem openXXZOffAxisField :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.openFree.xxzOffAxisField where
  nonempty := by
    let u : Fin 3 → ℝ := Pi.single 2 1
    let p : Parameters := ⟨axialMatrix 1 2 u, Pi.single 0 1⟩
    have unit : dotProduct u u = 1 := by norm_num [u, dotProduct, Fin.sum_univ_three, Pi.single_apply]
    have dom := (uniaxial_iff p).mpr ⟨1, 2, u, by norm_num, by norm_num, by norm_num, unit, rfl⟩
    refine ⟨p, dom.1, dom.2.1, dom.2.2, ?_⟩
    intro aligned
    obtain ⟨t, ht⟩ := (fieldOnSimpleAxis_iff_multiple p unit (by norm_num : (1 : ℝ) ≠ 2) rfl).mp aligned
    have e := ht 0
    norm_num [p, u, Pi.single_apply] at e
  applicable p _ := open_applicable p
  satisfies p hp := by
    have hdet : p.J.det ≠ 0 := rank_three_iff_det_ne_zero.mp hp.2.1
    exact open_satisfies_of_engine (by rw [hp.2.1]; decide)
      (fun X Y h => eq_smul_pair_of_det (det_complex_of_real hdet) X Y h)
      (Or.inr ⟨hdet, by rw [show p.J.transpose = p.J from hp.1], offAxis_torque hp⟩)

private lemma axial_of_torque_zero {p : Parameters}
    (h : Matrix.of (torque (fieldVector p) (couplings p)) = 0) :
    (p.J - p.J.transpose).mulVec p.b = 0 := by
  have zero (i j : Fin 3) : (crossMatrix p.b * p.J - p.J * crossMatrix p.b) i j = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [← torque_entry]
    exact congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A i j) h
  funext i
  fin_cases i
  · have eq := sub_eq_zero.mpr ((zero 1 2).trans (zero 2 1).symm)
    simp [crossMatrix, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] at eq ⊢
    linear_combination eq
  · have eq := sub_eq_zero.mpr ((zero 2 0).trans (zero 0 2).symm)
    simp [crossMatrix, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] at eq ⊢
    linear_combination eq
  · have eq := sub_eq_zero.mpr ((zero 0 1).trans (zero 1 0).symm)
    simp [crossMatrix, Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, dotProduct, Fin.sum_univ_three] at eq ⊢
    linear_combination eq

/-- Open-chain `NoHigherLocalCharges` on `chiralFullRankNonaxial`. -/
public theorem openChiralFullRankNonaxial :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.openFree.chiralFullRankNonaxial where
  nonempty := by
    obtain ⟨p, hp, _⟩ := ChiralNonnormal.hokkyoClaim.nonempty
    exact ⟨p, hp⟩
  applicable p _ := open_applicable p
  satisfies p hp := by
    have hdet : p.J.det ≠ 0 := hp.2.1
    have hrank : 2 ≤ p.J.rank := by rw [rank_three_iff_det_ne_zero.mpr hdet]; decide
    apply open_satisfies_of_engine hrank
      (fun X Y h => eq_smul_pair_of_det (det_complex_of_real hdet) X Y h)
    by_cases hnorm : p.J * p.J.transpose = p.J.transpose * p.J
    · refine Or.inr ⟨hdet, hnorm, ?_⟩
      rcases hp.2.2 with hnn | hfield
      · exact (hnn hnorm).elim
      · exact fun h => hfield (axial_of_torque_zero h)
    · exact Or.inl (fun hc => hnorm ((ChiralNonnormal.commute_cofactor_iff p.J hdet).mp hc).eq)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
