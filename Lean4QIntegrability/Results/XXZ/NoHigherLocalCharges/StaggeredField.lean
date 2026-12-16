module

public import Lean4QIntegrability.Tasks.XXZ.NoHigherLocalCharges
import Lean4QIntegrability.Knowledge.Pauli.PauliAlgebra
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.XXZ.ParameterMap
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.FiniteReduction
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Applicable
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.HokkyoDensity
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Injective
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Unique
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Density
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Proof of `NoHigherLocalCharges` on the periodic staggered-field XXZ subdomain
`XXZ.staggeredField` (restricted to even chain lengths, `hs * Δ ≠ 0`).

On even rings `N ≥ max (2 k + 4) B₂`, the one-local staggered field does not change the leading
order-`(k + 1)` commutator equation of the invertible XXZ exchange (`Δ ≠ 0`), forcing the
top range-`k` part of any conserved charge into a scalar multiple `c • C^{(k)}` of the
nested XXZ bond sum. At order `k`, taking the alternating sum `∑_j (-1)^j` annihilates
the translation-invariant XXZ internal commutator and projects the staggered field commutator
into a signed extension quotient `T_alt` (with negated left kernel `-leftKernel`). An
explicit derivation-induced staggered `Insertions` family reduces the order-`k` obstruction
to the three-site base class, which is separated from `im(growRight + growLeft)` by the
strict three-site witness `X X Z + Y Y Z - Z X X - Z Y Y` (trace `256 Δ ≠ 0`), forcing
`c = 0` at every `k ≥ 3`. -/

namespace Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges

open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
open Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField
  (bondPair density embed_bondPair word word_mul)
open Chain (offset shift)
open Subwindow (within embed_within)
open NestedBonds (chain chain_left Separated)
open PhysicalStrings (bond string string_zero string_left string_right charge charge_lie top top_iterated)
open Highest (read realize read_realize assemble_lower leftKernel rightKernel left_inverse
  right_inverse physicalExtensions labels labels_eq next)
open LocalCoordinates (Letter StrictIndex siteBasis siteBasis_unit siteBasis_strict coeff reconstruct)
open EndpointTables (Slice Layer vertical horizontal extensions)

attribute [local instance] LieRing.ofAssociativeRing

private lemma two_pos : 0 < (2 : ℕ) := by decide

private lemma site_mem_rangeLE_one {N : ℕ} (j : Fin N) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.site M j ∈ Chain.rangeLE (Fin 2) .periodic N 1 := by
  have h1 : 1 ≤ N := Nat.pos_of_ne_zero (Fin.pos j |>.ne' |> fun h => by omega)
  have heq : Op.site M j = Op.embed (shift j h1) (Op.site M (0 : Fin 1)) := by
    ext s t
    simp only [Op.embed_apply, Op.site, Op.tensor_apply, Fin.prod_univ_one, Function.comp_apply]
    have h0 : shift j h1 0 = j := by ext; simp [Chain.shift_apply, Chain.offset, Nat.mod_eq_of_lt j.isLt]
    rw [h0]
    by_cases hall : ∀ i : Fin N, i ≠ j → s i = t i
    · have hc : ∀ i : Fin N, (∀ a : Fin 1, shift j h1 a ≠ i) → s i = t i :=
        fun i hi => hall i (fun h => hi 0 (h0.trans h.symm))
      rw [ite_eq_left hc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self]
      have hp : ∏ i ∈ Finset.univ.erase j,
          Function.update (fun _ : Fin N => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j M i (s i) (t i) = 1 :=
        Finset.prod_eq_one fun i hi => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
            hall i (Finset.ne_of_mem_erase hi), Matrix.one_apply_eq]
      rw [hp, mul_one]; rfl
    · push Not at hall
      obtain ⟨i, hij, hne⟩ := hall
      have hp : ∏ k : Fin N,
          Function.update (fun _ : Fin N => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j M k (s k) (t k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by
          rw [Function.update_of_ne hij, Matrix.one_apply_ne hne])
      have hnc : ¬ ∀ k : Fin N, (∀ a : Fin 1, shift j h1 a ≠ k) → s k = t k := by
        intro hc
        exact hne (hc i fun a ha => hij (by rw [Subsingleton.elim a 0, h0] at ha; exact ha.symm))
      rw [hp, ite_eq_right hnc]
  rw [heq]
  exact Chain.embed_shift_mem_rangeLE h1 le_rfl (Finset.mem_univ j) _

/-! ### Alternating signs and XXZ Hamiltonian decomposition -/

private lemma even_neg_one_pow_mod {N : ℕ} (hE : Even N) (m : ℕ) :
    ((-1 : ℂ) ^ (m % N)) = (-1 : ℂ) ^ m := by
  obtain ⟨r, rfl⟩ := hE
  have hdiv : m = (r + r) * (m / (r + r)) + m % (r + r) := (Nat.div_add_mod m (r + r)).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul]
  have hsq : (-1 : ℂ) ^ (r + r) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [hsq, one_pow, one_mul]

private lemma neg_one_pow_next {N : ℕ} (hE : Even N) (j : Fin N) :
    ((-1 : ℂ) ^ (next N j).val) = -((-1 : ℂ) ^ j.val) := by
  change (-1 : ℂ) ^ ((j.val + 1) % N) = -((-1 : ℂ) ^ j.val)
  rw [even_neg_one_pow_mod hE, pow_succ]
  ring

private lemma sum_neg_one_pow_even {N : ℕ} (hE : Even N) :
    (∑ j : Fin N, (-1 : ℂ) ^ j.val) = 0 := by
  obtain ⟨r, rfl⟩ := hE
  induction r with
  | zero => simp
  | succ r ih =>
    have hN : (r + 1) + (r + 1) = (r + r) + 1 + 1 := by omega
    rw [hN, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, zero_add]
    have heven : (-1 : ℂ) ^ (r + r) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [pow_succ, heven]
    ring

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

private lemma translationSum_density {N : ℕ} (h₂ : 2 ≤ N) (Δ : ℝ) :
    Chain.translationSum .periodic h₂ (density Δ) =
      Chain.productSum .periodic N ![Pauli.matrix .X, Pauli.matrix .X] +
      Chain.productSum .periodic N ![Pauli.matrix .Y, Pauli.matrix .Y] +
      (Δ : ℂ) • Chain.productSum .periodic N ![Pauli.matrix .Z, Pauli.matrix .Z] := by
  simp only [Chain.translationSum, density, Op.embed_add, Op.embed_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum, embed_bondPair h₂, Chain.productSum, Boundary.starts]

private lemma xxz_hamiltonian_eq {p : XXZ.Parameters} {hs : ℝ} {N : ℕ}
    (h₂ : 2 ≤ N) (hfield : ∀ j : Fin N, p.h N j = (-1) ^ j.val * hs) :
    XXZ.hamiltonian .periodic p N =
      Chain.translationSum .periodic h₂ (density p.Δ) + stagField N hs := by
  unfold XXZ.hamiltonian stagField
  rw [translationSum_density h₂ p.Δ]
  congr 1
  simp only [Boundary.starts]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hfield j]
  push_cast
  rfl

private lemma stagField_mem_rangeLE_one (N : ℕ) (hs : ℝ) :
    stagField N hs ∈ Chain.rangeLE (Fin 2) .periodic N 1 :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (site_mem_rangeLE_one j Pauli.Z.matrix)

private lemma xxz_hamiltonian_isHermitian (p : XXZ.Parameters) {N : ℕ} (h₂ : 2 ≤ N) :
    (XXZ.hamiltonian .periodic p N).IsHermitian := by
  unfold XXZ.hamiltonian
  have hprod (a : Pauli) :
      (Chain.productSum .periodic N ![a.matrix, a.matrix]).IsHermitian := by
    rw [Chain.productSum, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (Chain.productAt ![a.matrix, a.matrix] j).IsHermitian
    rw [← embed_bondPair h₂ j a]
    have hb : (bondPair a).IsHermitian := PauliString.toOp_isHermitian _
    rw [Matrix.IsHermitian, Op.embed_conjTranspose, hb.eq]
  have hZ : (∑ j ∈ Boundary.periodic.starts N 1, (p.h N j : ℂ) • Op.site Pauli.Z.matrix j).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsite : (Op.site Pauli.Z.matrix j).IsHermitian := by
      rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
      congr 1; funext k
      by_cases hk : k = j
      · subst hk; simp [(Pauli.matrix_isHermitian .Z).eq]
      · simp [Function.update_of_ne hk]
    rw [Matrix.conjTranspose_smul, hsite.eq, Complex.star_def, Complex.conj_ofReal]
  have hΔ : ((p.Δ : ℂ) • Chain.productSum .periodic N ![Pauli.matrix .Z, Pauli.matrix .Z]).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (hprod .Z).eq, Complex.star_def,
      Complex.conj_ofReal]
  exact (((hprod .X).add (hprod .Y)).add hΔ).add hZ

/-! ### Explicit commutator of the staggered field with assembled densities -/

private noncomputable def stagOp (k : ℕ) : Op (Fin 2) (Fin k) :=
  ∑ a : Fin k, ((-1 : ℂ) ^ a.val) • Op.site Pauli.Z.matrix a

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

private lemma lie_stagField_embed {k N : ℕ} (hk : k ≤ N) (hE : Even N) (hs : ℝ)
    (s : Fin N) (A : Op (Fin 2) (Fin k)) :
    ⁅stagField N hs, Op.embed (shift s hk) A⁆ =
      Op.embed (shift s hk) ((((-1 : ℂ) ^ s.val) * (hs : ℂ)) • ⁅stagOp k, A⁆) := by
  classical
  let e := shift s hk
  unfold stagField
  rw [sum_lie]
  have hsub : ∑ j : Fin N, ⁅(((-1 : ℂ) ^ j.val) * (hs : ℂ)) • Op.site Pauli.Z.matrix j, Op.embed e A⁆ =
      ∑ j ∈ Finset.univ.image e,
        ⁅(((-1 : ℂ) ^ j.val) * (hs : ℂ)) • Op.site Pauli.Z.matrix j, Op.embed e A⁆ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hmiss => ?_
    rw [smul_lie, (commute_site_embed e j (fun a ha => hmiss (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)) _ _).lie_eq,
      smul_zero]
  rw [hsub, Finset.sum_image e.injective.injOn, stagOp, sum_lie, Op.embed_smul, Op.embed_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_lie, smul_lie, Op.embed_smul, ← embed_site_eq e a,
    ← Results.XXZ.NoHigherLocalCharges.ZeroField.embed_lie, smul_smul]
  congr 1
  have hval : (e a).val = (s.val + a.val) % N := by
    simp [e, Chain.shift_apply, Chain.offset]
  rw [hval, even_neg_one_pow_mod hE, pow_add]
  ring

private lemma lie_stagField_assemble {k N : ℕ} (hk : k ≤ N) (hE : Even N) (hs : ℝ)
    (A : Density 2 N k) :
    ⁅stagField N hs, assemble hk A⁆ =
      assemble hk (fun s => (((-1 : ℂ) ^ s.val) * (hs : ℂ)) • ⁅stagOp k, A s⁆) := by
  change ⁅stagField N hs, ∑ s : Fin N, Op.embed (shift s hk) (A s)⁆ = _
  rw [lie_sum]
  simp_rw [lie_stagField_embed hk hE hs]
  rfl

/-! ### Signed extension quotient and alternating sum -/

private abbrev SingleTable := Layer Unit (Letter 2) (StrictIndex 2)

private noncomputable def read1 {n : ℕ} : Op (Fin 2) (Fin (n + 2)) →ₗ[ℂ] SingleTable n where
  toFun A _ m a b := coeff (siteBasis two_pos) (labels a m b) A
  map_add' X Y := by funext _ m a b; exact map_add (coeff (siteBasis two_pos) (labels a m b)) X Y
  map_smul' c X := by funext _ m a b; exact map_smul (coeff (siteBasis two_pos) (labels a m b)) c X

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

private noncomputable def altSum {k : ℕ} (N : ℕ) (A : Density 2 N k) : Op (Fin 2) (Fin k) :=
  ∑ j : Fin N, ((-1 : ℂ) ^ j.val) • A j

private lemma altSum_read {n N : ℕ} (A : Density 2 N (n + 2)) :
    read1 (altSum N A) = fun _ m a b => ∑ j : Fin N, ((-1 : ℂ) ^ j.val) * read two_pos A j m a b := by
  funext _ m a b
  change coeff (siteBasis two_pos) (labels a m b) (∑ j : Fin N, ((-1 : ℂ) ^ j.val) • A j) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

private lemma altSum_growLeft_next {n N : ℕ} (hE : Even N) (h : Op (Fin 2) (Fin 2))
    (D : Density 2 N (n + 2)) :
    altSum N (fun j => growLeft h (D (next N j))) = -growLeft h (altSum N D) := by
  unfold altSum
  have hlin : growLeft h (∑ j : Fin N, ((-1 : ℂ) ^ j.val) • D j) =
      ∑ j : Fin N, ((-1 : ℂ) ^ j.val) • growLeft h (D j) := by
    simp only [growLeft, Op.embed_sum, Op.embed_smul, lie_sum, lie_smul]
  rw [hlin, ← Finset.sum_neg_distrib]
  rw [← Equiv.sum_comp (next N) (fun j : Fin N => -(((-1 : ℂ) ^ j.val) • growLeft h (D j)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_one_pow_next hE j, neg_smul, neg_neg]

private lemma altSum_growRight {n N : ℕ} (h : Op (Fin 2) (Fin 2)) (D : Density 2 N (n + 2)) :
    altSum N (fun j => growRight h (D j)) = growRight h (altSum N D) := by
  unfold altSum
  simp only [growRight, Op.embed_sum, Op.embed_smul, sum_lie, smul_lie]

/-! ### Derivation-induced staggered `Insertions` family -/

private lemma embed_within_within {a b m k n : ℕ} (ha : a + m ≤ k) (hb : b + n ≤ m)
    (A : Op (Fin 2) (Fin n)) :
    Op.embed (within a ha) (Op.embed (within b hb) A) =
      Op.embed (within (a + b) (by omega : a + b + n ≤ k)) A := by
  rw [Op.embed_embed]
  congr 1
  ext i
  simp [within]
  omega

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

private lemma tensor_trace {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (Op.tensor M).trace = ∏ i : Fin n, (M i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Op.tensor_apply]
  exact (Fintype.prod_sum (fun (i : Fin n) (x : Fin 2) => M i x x)).symm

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

/-! ### Conserved-charge range reduction on even rings -/

private lemma conserved_drop_staggered {p : XXZ.Parameters} {hs : ℝ}
    (hhs : hs ≠ 0) (hΔ : p.Δ ≠ 0) {n N : ℕ} (hE : Even N) (room : 2 * (n + 4) ≤ N)
    (huniq : ∀ Q' : Op (Fin 2) (Fin N), Q' ∈ Chain.rangeLE (Fin 2) .periodic N 2 →
      ⁅Chain.translationSum .periodic (by omega : 2 ≤ N) (density p.Δ), Q'⁆ ∈
        Chain.rangeLE (Fin 2) .periodic N 2 →
      ∃ c : ℂ, Q' - c • Chain.translationSum .periodic (by omega : 2 ≤ N) (density p.Δ) ∈
        Chain.rangeLE (Fin 2) .periodic N 1)
    (hfield : ∀ j : Fin N, p.h N j = (-1) ^ j.val * hs)
    (Q : Op (Fin 2) (Fin N)) (localQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3))
    (conserved : ⁅XXZ.hamiltonian .periodic p N, Q⁆ = 0) :
    Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2) := by
  let h := density p.Δ
  let strict := density_isStrictPart p.Δ
  let inj := density_injective hΔ
  let T := physicalExtensions (h := h) N two_pos strict inj
  let Talt := altExtensions h strict inj
  let h₂ : 2 ≤ N := by omega
  let fits : n + 3 ≤ N := by omega
  let small : n + 2 ≤ N := by omega
  let H0 := Chain.translationSum .periodic h₂ h
  have hHam : XXZ.hamiltonian .periodic p N = H0 + stagField N hs :=
    xxz_hamiltonian_eq h₂ hfield
  rw [hHam] at conserved
  obtain ⟨A, rfl⟩ := (mem_range_iff_assemble (by omega) fits Q).mp localQ
  have hstagA : ⁅stagField N hs, assemble fits A⁆ ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3) := by
    rw [lie_stagField_assemble fits hE hs A]
    exact assemble_mem_range fits _
  have hbounded : ⁅H0, assemble fits A⁆ ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3) := by
    rw [add_lie] at conserved
    have heq : ⁅H0, assemble fits A⁆ = -⁅stagField N hs, assemble fits A⁆ :=
      eq_neg_of_add_eq_zero_left conserved
    rw [heq]
    exact Submodule.neg_mem _ hstagA
  have hlead := (FiniteReduction.leading_iff two_pos strict inj (n := n + 1) room A).mp hbounded
  have hunique : ∀ X : Highest 2 N 0, T.right 0 X = T.left 0 X → ∃ c : ℂ, X = c • top h two_pos 0 :=
    FiniteReduction.base_unique two_pos strict inj (by omega) huniq
  obtain ⟨c, hc⟩ := T.leading_multiple (top h two_pos 0) hunique (n + 1) (read two_pos A) hlead
  rw [← top_iterated h two_pos strict inj] at hc
  let B : Density 2 N (n + 3) := A - c • (fun _ => string h (n + 1))
  have topB : read two_pos B = 0 := by
    change read two_pos (A - _) = 0
    rw [map_sub, map_smul]
    exact sub_eq_zero.mpr hc
  have hsmall := (assemble_lower two_pos (n := n + 1) (by omega) B).mpr topB
  obtain ⟨D, hD⟩ := (mem_range_iff_assemble (by omega) small _).mp hsmall
  let C := charge h (n + 1) fits
  have hsplit : assemble fits A = c • C + assemble small D := by
    rw [hD]
    change assemble fits A = c • assemble fits _ + assemble fits (A - _)
    rw [map_sub, map_smul, add_sub_cancel]
  let W : Density 2 N (n + 3) := fun s =>
    c • internalBracket h (string h (n + 1)) +
      (c * ((-1 : ℂ) ^ s.val) * (hs : ℂ)) • ⁅stagOp (n + 3), string h (n + 1)⁆
  have hstagD : ⁅stagField N hs, assemble small D⁆ ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2) := by
    rw [lie_stagField_assemble small hE hs D]
    exact assemble_mem_range small _
  have hW_eq : assemble fits W = ⁅H0 + stagField N hs, c • C⁆ := by
    dsimp only [C]
    rw [add_lie, lie_smul, lie_smul, charge_lie h (n + 1) (by omega), charge,
      lie_stagField_assemble fits hE hs, ← map_smul, ← map_smul, ← map_add]
    congr 1
    funext s
    simp [W, smul_smul, mul_assoc]
  have hcancel_mem : assemble fits W + ⁅H0, assemble small D⁆ ∈
      Chain.rangeLE (Fin 2) .periodic N (n + 2) := by
    rw [hsplit, lie_add, ← hW_eq, add_lie] at conserved
    have hsum : (assemble fits W + ⁅H0, assemble small D⁆) + ⁅stagField N hs, assemble small D⁆ = 0 := by
      rw [add_assoc]; exact conserved
    have heq : assemble fits W + ⁅H0, assemble small D⁆ = -⁅stagField N hs, assemble small D⁆ :=
      eq_neg_of_add_eq_zero_left hsum
    rw [heq]
    exact Submodule.neg_mem _ hstagD
  have hcancel := (FiniteReduction.cancel_iff two_pos strict inj (n := n) (by omega) D W).mp hcancel_mem
  have halt_eq : Talt.difference n (read1 (altSum N D)) =
      (c * (hs : ℂ) * (N : ℂ)) • read1 ⁅stagOp (n + 3), string h (n + 1)⁆ := by
    have h1 : read1 (altSum N (fun s => growRight h (D s) - growLeft h (D (next N s)))) =
        read1 (altSum N W) := by
      rw [altSum_read, altSum_read]
      funext _ m a b
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      have hs_eq := congrFun (congrFun (congrFun (congrFun hcancel s) m) a) b
      have hread_sub : read two_pos (fun j => growRight h (D j) - growLeft h (D (next N j))) =
          T.difference n (read two_pos D) := by
        change read two_pos ((fun j => growRight h (D j)) - (fun j => growLeft h (D (next N j)))) = _
        rw [map_sub, Highest.read_right two_pos h D, Highest.read_left two_pos h D]
        rfl
      rw [hread_sub]
      exact hs_eq
    have hlhs : read1 (altSum N (fun s => growRight h (D s) - growLeft h (D (next N s)))) =
        Talt.difference n (read1 (altSum N D)) := by
      have hsub : altSum N (fun s => growRight h (D s) - growLeft h (D (next N s))) =
          altSum N (fun s => growRight h (D s)) - altSum N (fun s => growLeft h (D (next N s))) := by
        simp [altSum, smul_sub, Finset.sum_sub_distrib]
      rw [hsub, altSum_growRight, altSum_growLeft_next hE, sub_neg_eq_add, map_add,
        read1_growRight, read1_growLeft]
      change Talt.right n _ + -Talt.left n _ = Talt.right n _ - Talt.left n _
      rw [sub_eq_add_neg]
    have hrhs : altSum N W =
        (c * (hs : ℂ) * (N : ℂ)) • ⁅stagOp (n + 3), string h (n + 1)⁆ := by
      unfold altSum W
      simp only [smul_add, Finset.sum_add_distrib, smul_smul]
      have hconst : ∑ j : Fin N, (((-1 : ℂ) ^ j.val) * c) • internalBracket h (string h (n + 1)) = 0 := by
        rw [← Finset.sum_smul]
        have hs0 : ∑ j : Fin N, ((-1 : ℂ) ^ j.val) * c = 0 := by
          rw [← Finset.sum_mul, sum_neg_one_pow_even hE, zero_mul]
        rw [hs0, zero_smul]
      rw [hconst, zero_add, ← Finset.sum_smul]
      congr 1
      have hterm (j : Fin N) : (-1 : ℂ) ^ j.val * (c * (-1 : ℂ) ^ j.val * (hs : ℂ)) = c * (hs : ℂ) := by
        have hsq : (-1 : ℂ) ^ j.val * (-1 : ℂ) ^ j.val = 1 := by
          rw [← mul_pow]; norm_num
        calc
          (-1 : ℂ) ^ j.val * (c * (-1 : ℂ) ^ j.val * (hs : ℂ))
              = ((-1 : ℂ) ^ j.val * (-1 : ℂ) ^ j.val) * (c * (hs : ℂ)) := by ring
          _ = c * (hs : ℂ) := by rw [hsq, one_mul]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [← hlhs, h1, hrhs, map_smul]
  have hquot : (Talt.corrections n).mkQ ((c * (hs : ℂ) * (N : ℂ)) • read1 ⁅stagOp (n + 3), string h (n + 1)⁆) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨read1 (altSum N D), halt_eq⟩
  rw [map_smul] at hquot
  have hcoeff_zero : c * (hs : ℂ) * (N : ℂ) = 0 :=
    (smul_eq_zero.mp hquot).resolve_right (stag_obstruction_ne_zero hΔ n)
  have hhsN : (hs : ℂ) * (N : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hhs) (by exact_mod_cast (by omega : N ≠ 0))
  have hc0 : c = 0 := by
    have : c * ((hs : ℂ) * (N : ℂ)) = 0 := by rwa [← mul_assoc]
    exact (mul_eq_zero.mp this).resolve_right hhsN
  rw [hsplit, hc0, zero_smul, zero_add]
  exact assemble_mem_range small D

/-! ### Main theorem -/

private def stagWitness : XXZ.Parameters :=
  ⟨1, fun _ j => (-1) ^ j.val⟩

private lemma stagWitness_mem : XXZ.staggeredField stagWitness :=
  ⟨1, by norm_num [stagWitness], fun _ _ _ j => by simp [stagWitness]⟩

/-- Every periodic staggered-field XXZ chain (`hs * Δ ≠ 0`) on even chain lengths has no local
conserved quantity beyond interaction range `2`. -/
public theorem periodicStaggeredField :
    Tasks.XXZ.NoHigherLocalCharges.periodic.staggeredField where
  nonempty := ⟨stagWitness, stagWitness_mem⟩
  applicable p _ := by
    refine ⟨le_rfl, ?_, fun N hN => ?_, 2, 2, fun N hN h₂ => ?_⟩
    · intro M
      refine ⟨2 * (M + 1), ⟨by change 1 ≤ 2 * (M + 1); omega, ⟨M + 1, by ring⟩⟩, by omega⟩
    · have h1 : 1 ≤ N := hN.1
      obtain ⟨r, hr⟩ := hN.2
      exact xxz_hamiltonian_isHermitian p (by omega : 2 ≤ N)
    · change XXZ.hamiltonian .periodic p N ∈ Chain.rangeLE (Fin 2) .periodic N 2
      unfold XXZ.hamiltonian
      rw [← translationSum_density h₂ p.Δ]
      refine Submodule.add_mem _ (Chain.translationSum_mem_rangeLE h₂ le_rfl (density p.Δ)) ?_
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact Chain.rangeLE_mono (by decide : 1 ≤ 2) (site_mem_rangeLE_one j Pauli.Z.matrix)
  satisfies p hp := by
    obtain ⟨hs, hprod, hfield⟩ := hp
    have hhs : hs ≠ 0 := left_ne_zero_of_mul hprod
    have hΔ : p.Δ ≠ 0 := right_ne_zero_of_mul hprod
    refine ⟨2, ⟨?_, ?_⟩, ?_⟩
    · refine ⟨2, fun N _ h₂ => ?_⟩
      change XXZ.hamiltonian .periodic p N ∈ Chain.rangeLE (Fin 2) .periodic N 2
      unfold XXZ.hamiltonian
      rw [← translationSum_density h₂ p.Δ]
      refine Submodule.add_mem _ (Chain.translationSum_mem_rangeLE h₂ le_rfl (density p.Δ)) ?_
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact Chain.rangeLE_mono (by decide : 1 ≤ 2) (site_mem_rangeLE_one j Pauli.Z.matrix)
    · intro t ⟨M, ht⟩
      by_contra hlt
      have ht1 : t ≤ 1 := by omega
      let N := 2 * (max M 6)
      have hN : N ∈ (XXZ.periodic.family p |>.restrict XXZ.staggeredFieldSizes).sizes :=
        ⟨by change 1 ≤ N; omega, ⟨max M 6, by dsimp [N]; ring⟩⟩
      have hM : M ≤ N := by omega
      have h2 : 2 ≤ N := by omega
      have hmem1 : XXZ.hamiltonian .periodic p N ∈ Chain.rangeLE (Fin 2) .periodic N 1 :=
        Chain.rangeLE_mono ht1 (ht N hN hM)
      rw [xxz_hamiltonian_eq h2 (hfield N (by omega) hN.2)] at hmem1
      have h0mem1 : Chain.translationSum .periodic h2 (density p.Δ) ∈
          Chain.rangeLE (Fin 2) .periodic N 1 :=
        (Submodule.add_mem_iff_left _ (stagField_mem_rangeLE_one N hs)).mp hmem1
      have hnot1 : density p.Δ ∉ Chain.rangeLE (Fin 2) .periodic 2 1 :=
        density_not_range_one le_rfl (density_isStrictPart p.Δ) (density_injective hΔ)
      exact periodic_bond_sum_not_range_one two_pos hnot1 (by omega) h0mem1
    · intro k hk
      have happ := RankTwoDifferentKernels.applicable_of_det (p := xxzSpinParam p.Δ)
        (by rw [xxzSpinParam_det]; exact hΔ)
      obtain ⟨Buniq, -, hBuniq⟩ := twoLocalQuotient_iff happ
      refine ⟨max (2 * (k + 2)) Buniq, fun N hN hB Q hQ => ?_⟩
      have hN2 : 2 ≤ N := by omega
      have huniq : ∀ Q' : Op (Fin 2) (Fin N), Q' ∈ Chain.rangeLE (Fin 2) .periodic N 2 →
          ⁅Chain.translationSum .periodic hN2 (density p.Δ), Q'⁆ ∈
            Chain.rangeLE (Fin 2) .periodic N 2 →
          ∃ c : ℂ, Q' - c • Chain.translationSum .periodic hN2 (density p.Δ) ∈
            Chain.rangeLE (Fin 2) .periodic N 1 := by
        intro Q' hQ' hcomm'
        have hH0_eq : Chain.translationSum .periodic hN2 (density p.Δ) =
            SpinHalfNearestNeighbor.hamiltonian .periodic (xxzSpinParam p.Δ) N := by
          have hbd := (RankTwoDifferentKernels.hokkyoDensity_isBondDensity (xxzSpinParam p.Δ)).2 N hN2 hN2
          change Chain.translationSum .periodic hN2 (RankTwoDifferentKernels.hokkyoDensity (xxzSpinParam p.Δ)) =
            SpinHalfNearestNeighbor.hamiltonian .periodic (xxzSpinParam p.Δ) N at hbd
          rwa [hokkyoDensity_xxzSpinParam] at hbd
        rw [hH0_eq] at hcomm' ⊢
        obtain ⟨c, hc, -⟩ := (hBuniq N hN2 (le_trans (le_max_right _ _) hB) Q').mp ⟨hQ', hcomm'⟩
        exact ⟨c, hc⟩
      have hstep : ∀ m : ℕ, m + 2 ≤ k →
          Q ∈ Chain.rangeLE (Fin 2) .periodic N (m + 2) →
          Q ∈ Chain.rangeLE (Fin 2) .periodic N 2 := by
        intro m
        induction m with
        | zero => intro _ h; exact h
        | succ m ih =>
          intro hmk hQm
          have hdrop := conserved_drop_staggered hhs hΔ hN.2 (by omega) huniq
            (hfield N (by omega) hN.2) Q hQm hQ.2.lie_eq
          exact ih (by omega) hdrop
      have hk_eq : (k - 2) + 2 = k := by omega
      exact hstep (k - 2) (by omega) (hk_eq ▸ hQ.1)

end Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges
