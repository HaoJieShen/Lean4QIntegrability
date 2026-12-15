import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Lean4QIntegrability.Criteria.RegularTwoParameterRMatrix.Basic
import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Rational
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.ContinuousMap.Compact
open Lean4QIntegrability
open ReshetikhinCondition (leftBond rightBond leftBond_apply rightBond_apply)
open Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
noncomputable section
namespace ReviewChecks
variable {d : ℕ}

private abbrev Two (d : ℕ) := Op (Fin d) (Fin 2)
private abbrev Three (d : ℕ) := Op (Fin d) (Fin 3)
private abbrev flipTwo (d : ℕ) : Two d := swap 0 1

private def outside (A : Two d) : Three d :=
  Matrix.of fun s t => if s 1 = t 1 then A ![s 0, s 2] ![t 0, t 2] else 0

private theorem swapLeft {N : ℕ} (a b : Fin N) (A : Op (Fin d) (Fin N)) (s t : Fin N → Fin d) :
    (swap (B := Fin d) a b * A) s t = A (s ∘ Equiv.swap a b) t := by
  simp [Matrix.mul_apply, swap_apply, ite_mul]

private theorem swapRight {N : ℕ} (a b : Fin N) (A : Op (Fin d) (Fin N)) (s t : Fin N → Fin d) :
    (A * swap (B := Fin d) a b) s t = A s (t ∘ Equiv.swap a b) := by
  have inv (u : Fin N → Fin d) :
      u ∘ Equiv.swap a b = t ↔ t ∘ Equiv.swap a b = u := by
    constructor <;> intro h <;> subst_vars <;> simp [Function.comp_def]
  simp [Matrix.mul_apply, swap_apply, inv, mul_ite]

private theorem checkedEntry (A : Two d) (x y : Fin d) (t : Fin 2 → Fin d) :
    (flipTwo d * A) ![x,y] t = A ![y,x] t := by
  rw [flipTwo, swapLeft]
  have e : (![x,y] : Fin 2 → Fin d) ∘ Equiv.swap 0 1 = ![y,x] := by
    funext j
    fin_cases j <;> rfl
  rw [e]

private theorem reverseLeft (A B C : Two d) :
    swap (B := Fin d) (0 : Fin 3) 2 * (leftBond A * outside B * rightBond C) =
      rightBond (flipTwo d * A) * leftBond (flipTwo d * B) * rightBond (flipTwo d * C) := by
  have x : swap (B := Fin d) (0 : Fin 3) 2 * leftBond A = rightBond (flipTwo d * A) * swap (B := Fin d) (0 : Fin 3) 1 * swap (B := Fin d) (1 : Fin 3) 2 := by
    ext s t
    rw [swapLeft, swapRight, swapRight, leftBond_apply, rightBond_apply, checkedEntry]
    rfl
  have y : swap (B := Fin d) (1 : Fin 3) 2 * outside B = leftBond B * swap (B := Fin d) (1 : Fin 3) 2 := by
    ext s t
    rw [swapLeft, swapRight, leftBond_apply]
    rfl
  have z : swap (B := Fin d) (0 : Fin 3) 1 * leftBond B = leftBond (flipTwo d * B) := by
    ext s t
    rw [swapLeft, leftBond_apply, leftBond_apply, checkedEntry]
    rfl
  have w : swap (B := Fin d) (1 : Fin 3) 2 * rightBond C = rightBond (flipTwo d * C) := by
    ext s t
    rw [swapLeft, rightBond_apply, rightBond_apply, checkedEntry]
    rfl
  rw [← mul_assoc, ← mul_assoc, x, mul_assoc _ (swap (B := Fin d) (1 : Fin 3) 2), y,
    ← mul_assoc _ (leftBond B), mul_assoc _ (swap (B := Fin d) (0 : Fin 3) 1), z, mul_assoc, w]

private theorem reverseRight (A B C : Two d) :
    swap (B := Fin d) (0 : Fin 3) 2 * (rightBond C * outside B * leftBond A) =
      leftBond (flipTwo d * C) * rightBond (flipTwo d * B) * leftBond (flipTwo d * A) := by
  have x : swap (B := Fin d) (0 : Fin 3) 2 * rightBond C = leftBond (flipTwo d * C) * swap (B := Fin d) (1 : Fin 3) 2 * swap (B := Fin d) (0 : Fin 3) 1 := by
    ext s t
    rw [swapLeft, swapRight, swapRight, rightBond_apply, leftBond_apply, checkedEntry]
    rfl
  have y : swap (B := Fin d) (0 : Fin 3) 1 * outside B = rightBond B * swap (B := Fin d) (0 : Fin 3) 1 := by
    ext s t
    rw [swapLeft, swapRight, rightBond_apply]
    rfl
  have z : swap (B := Fin d) (1 : Fin 3) 2 * rightBond B = rightBond (flipTwo d * B) := by
    ext s t
    rw [swapLeft, rightBond_apply, rightBond_apply, checkedEntry]
    rfl
  have w : swap (B := Fin d) (0 : Fin 3) 1 * leftBond A = leftBond (flipTwo d * A) := by
    ext s t
    rw [swapLeft, leftBond_apply, leftBond_apply, checkedEntry]
    rfl
  rw [← mul_assoc, ← mul_assoc, x, mul_assoc _ (swap (B := Fin d) (0 : Fin 3) 1), y,
    ← mul_assoc _ (rightBond B), mul_assoc _ (swap (B := Fin d) (1 : Fin 3) 2), z, mul_assoc, w]

theorem braidIff (A B C : Two d) :
    leftBond A * outside B * rightBond C = rightBond C * outside B * leftBond A ↔
      rightBond (flipTwo d * A) * leftBond (flipTwo d * B) * rightBond (flipTwo d * C) =
      leftBond (flipTwo d * C) * rightBond (flipTwo d * B) * leftBond (flipTwo d * A) := by
  rw [← reverseLeft, ← reverseRight]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  have eq := congrArg (fun x : Three d => swap (B := Fin d) (0 : Fin 3) 2 * x) h
  simpa only [← mul_assoc, swap_mul_self, one_mul] using eq

end ReviewChecks

namespace ReviewChecks
def refApplicable : ChainFamily .periodic → Prop :=
  fun H : ChainFamily .periodic =>
  2 ≤ H.dim ∧
  (∀ B : ℕ, ∃ N : ℕ, N ∈ H.sizes ∧ B ≤ N) ∧
  (∃ a : Op (Fin H.dim) (Fin 2), Matrix.IsHermitian a ∧
    ∀ (N : ℕ) (hN : N ∈ H.sizes) (h2 : 2 ≤ N),
      Chain.translationSum .periodic h2 a = H.hamiltonian N hN) ∧
  (∀ h1 : 1 ∈ H.sizes, Matrix.IsHermitian (H.hamiltonian 1 h1))
def refProperty : ChainFamily .periodic → Prop :=
  fun H : ChainFamily .periodic => by
  classical
  let B := Fin H.dim
  let X := Fin 2 → B
  let E := Op B (Fin 2)
  let P : E := fun x y => if x 0 = y 1 ∧ x 1 = y 0 then 1 else 0
  let pos := fun r : ℝ => ∃ s : ℝ, s ≠ 0 ∧ r = s * s
  let sq := fun z : ℂ => z.re * z.re + z.im * z.im
  let inside := fun (r : ℝ) (z : ℂ) => pos (r * r - sq z)
  let diff := fun (R : ℂ → ℂ → E) (u v : ℂ) (A C : E) =>
    ∀ (x y : X) (e : ℝ), pos e → ∃ δ : ℝ, pos δ ∧
      ∀ p q : ℂ, let n := sq p + sq q
                 pos (δ * δ - n) → pos n →
                   pos (e * e * n - sq (R (u+p) (v+q) x y - R u v x y - p * A x y - q * C x y))
  let pair := fun (i j : Fin 3) (hne : i ≠ j) =>
    (⟨fun k => if k = 0 then i else j, by
       intro a b hab
       fin_cases a <;> fin_cases b <;> simp_all⟩ : Fin 2 ↪ Fin 3)
  let h := fun A : E => (-Complex.I) • (P * A)
  let put := fun (a b : B) (k : Fin 2) => if k = 0 then a else b
  let strict := fun (a : E) (x y : X) =>
    a x y - (if x 1 = y 1 then (∑ k : B, a (put (x 0) k) (put (y 0) k)) / (H.dim : ℂ) else 0)
          - (if x 0 = y 0 then (∑ k : B, a (put k (x 1)) (put k (y 1))) / (H.dim : ℂ) else 0)
          + (if x = y then (∑ k : X, a k k) / (H.dim : ℂ)^2 else 0)
  exact ∃ ρ : ℝ, pos ρ ∧ ∃ R : ℂ → ℂ → E,
    (∀ (u v : ℂ), inside ρ u → inside ρ v → ∃ A C : E, diff R u v A C) ∧
    (∀ z : ℂ, inside ρ z → R z z = P) ∧
    (∀ u v w : ℂ, inside ρ u → inside ρ v → inside ρ w →
      let L := Op.embed (pair 0 1 (by decide)) (R u v)
      let M := Op.embed (pair 0 2 (by decide)) (R u w)
      let K := Op.embed (pair 1 2 (by decide)) (R v w)
      L * M * K = K * M * L) ∧
    (∀ t : ℝ, inside ρ (t : ℂ) → ∀ A C : E, diff R t t A C → Matrix.IsHermitian (h A)) ∧
    (∃ A C : E, diff R 0 0 A C ∧
      (Matrix.IsHermitian (h A) ∧ ∀ (N : ℕ) (hN : N ∈ H.sizes) (h2 : 2 ≤ N),
        Chain.translationSum .periodic h2 (h A) = H.hamiltonian N hN) ∧
      ∃ x y : X, strict (h A) x y ≠ 0)
end ReviewChecks

namespace ReviewChecks
theorem applicableIff (H : ChainFamily .periodic) :
    RegularTwoParameterRMatrix.criterion.applicable H ↔ refApplicable H :=
  ⟨fun ⟨⟨d,u,g⟩,s⟩ => ⟨d,u,g,s⟩, fun ⟨d,u,g,s⟩ => ⟨⟨d,u,g⟩,s⟩⟩
end ReviewChecks

open Complex Metric Filter Topology
namespace ReviewChecks
variable {c u : ℂ} {r : ℝ}

private abbrev Circ (c : ℂ) (r : ℝ) := C(↥(sphere c r), ℂ)

private def extendCirc (F : Circ c r) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ sphere c r then F ⟨z,hz⟩ else 0

private theorem extendOn (F : Circ c r) {z : ℂ} (hz : z ∈ sphere c r) :
    extendCirc F z = F ⟨z,hz⟩ := by simp only [extendCirc, hz, dite_true]

private theorem circInt (hr : 0 < r) (F : Circ c r) : CircleIntegrable (extendCirc F) c r := by
  apply ContinuousOn.circleIntegrable'
  rw [abs_of_pos hr, continuousOn_iff_continuous_domRestrict]
  have e : (sphere c r).domRestrict (extendCirc F) = F := by
    funext z
    exact extendOn F z.property
  rw [e]
  exact F.continuous

private def mean (c : ℂ) (hr : 0 < r) : Circ c r →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun F => (2 * Real.pi * I)⁻¹ • ∮ z in C(c,r), extendCirc F z
      map_add' := by
        intro F G
        rw [← smul_add, ← circleIntegral.integral_add (circInt hr F) (circInt hr G)]
        congr 1
        apply circleIntegral.integral_congr hr.le
        intro z hz
        simp only [extendOn _ hz, ContinuousMap.add_apply]
      map_smul' := by
        intro a F
        simp only [RingHom.id_apply]
        rw [smul_comm a, ← circleIntegral.integral_smul a]
        congr 1
        apply circleIntegral.integral_congr hr.le
        intro z hz
        simp only [extendOn _ hz, ContinuousMap.smul_apply] } r
    (by
      intro F
      apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le
      intro z hz
      rw [extendOn F hz]
      exact F.norm_coe_le_norm _)

private def coord (c : ℂ) (r : ℝ) : Circ c r := ⟨Subtype.val, continuous_subtype_val⟩

private def kernel (c : ℂ) (r : ℝ) (u : ℂ) : Circ c r :=
  Ring.inverse (coord c r - u • (1 : Circ c r))

private theorem offCircle (hu : u ∈ ball c r) (z : sphere c r) : (z : ℂ) - u ≠ 0 := by
  intro h
  have he := mem_sphere.mp z.property
  rw [sub_eq_zero.mp h] at he
  exact (mem_ball.mp hu).ne he

private theorem unitDen (hu : u ∈ ball c r) : IsUnit (coord c r - u • (1 : Circ c r)) := by
  let V : Circ c r := ⟨fun z => ((z : ℂ) - u)⁻¹,
    (continuous_subtype_val.sub continuous_const).inv₀ (offCircle hu)⟩
  have e : (coord c r - u • (1 : Circ c r)) * V = 1 := by
    ext z
    change ((z : ℂ) - u * 1) * ((z : ℂ) - u)⁻¹ = 1
    rw [mul_one, mul_inv_cancel₀ (offCircle hu z)]
  exact ⟨⟨_, V, e, (mul_comm _ _).trans e⟩, rfl⟩

private theorem kernelAt (c : ℂ) (hr : 0 < r) : AnalyticAt ℂ (kernel c r) c := by
  have h : AnalyticAt ℂ (fun u : ℂ => coord c r - u • (1 : Circ c r)) c :=
    analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  have hu := unitDen (mem_ball_self (x := c) hr)
  have hi : AnalyticAt ℂ Ring.inverse (coord c r - c • (1 : Circ c r)) :=
    analyticAt_inverse hu.unit
  exact hi.comp (f := fun u : ℂ => coord c r - u • (1 : Circ c r)) h

private theorem kernelValue (hu : u ∈ ball c r) (z : sphere c r) :
    kernel c r u z = ((z : ℂ) - u)⁻¹ := by
  have e := congrArg (fun F : Circ c r => F z)
    (Ring.mul_inverse_cancel _ (unitDen hu))
  apply Eq.symm
  apply inv_eq_of_mul_eq_one_right
  change ((z : ℂ) - u * 1) * kernel c r u z = 1 at e
  rwa [mul_one] at e

private theorem meanValue (hr : 0 < r) (hu : u ∈ ball c r) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (closedBall c r)) {F : Circ c r} (h : ∀ z, F z = f z) :
    mean c hr (kernel c r u * F) = f u := by
  change (2 * Real.pi * I)⁻¹ • (∮ z in C(c,r), extendCirc (kernel c r u * F) z) = f u
  have E : Set.EqOn (extendCirc (kernel c r u * F)) (fun z => (z - u)⁻¹ • f z) (sphere c r) := by
    intro z hz
    rw [extendOn _ hz, ContinuousMap.mul_apply, kernelValue hu, h]
    rfl
  rw [circleIntegral.integral_congr hr.le E, hd.circleIntegral_sub_inv_smul hu,
    inv_smul_smul₀ (by simp [Real.pi_ne_zero])]

private def integrateSecond {b : ℂ} {s : ℝ} (hs : 0 < s)
    (F : C(↥(sphere c r), Circ b s)) : Circ b s →L[ℂ] Circ c r :=
  LinearMap.mkContinuous
    { toFun := fun k => ⟨fun z => mean b hs (k * F z),
        (mean b hs).continuous.comp (continuous_const.mul F.continuous)⟩
      map_add' := by
        intro k l
        ext z
        change mean b hs ((k + l) * F z) = mean b hs (k * F z) + mean b hs (l * F z)
        rw [add_mul, map_add]
      map_smul' := by
        intro a k
        ext z
        change mean b hs ((a • k) * F z) = a • mean b hs (k * F z)
        rw [smul_mul_assoc, map_smul] }
    (‖mean b hs‖ * ‖F‖)
    (by
      intro k
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro z
      calc
        ‖mean b hs (k * F z)‖ ≤ ‖mean b hs‖ * ‖k * F z‖ := (mean b hs).le_opNorm _
        _ ≤ ‖mean b hs‖ * (‖k‖ * ‖F‖) := by
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
            (F.norm_coe_le_norm z) (norm_nonneg k))
        _ = _ := by ring)

-- Two applications of Cauchy's formula give joint analyticity. Each variable
-- occurs in its own analytic kernel, with the boundary values of f fixed.
private theorem bidisc {f : ℂ × ℂ → ℂ} {D : Set ℂ} (ho : IsOpen D)
    (hd : ∀ p ∈ D ×ˢ D, DifferentiableAt ℂ f p) : AnalyticOnNhd ℂ f (D ×ˢ D) := by
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  obtain ⟨r, hr, hR⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (show a ∈ D from ha))
  obtain ⟨s, hs, hS⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (show b ∈ D from hb))
  let F : C(↥(sphere a r) × ↥(sphere b s), ℂ) :=
    ⟨fun z => f (z.1,z.2), by
      apply continuous_iff_continuousAt.mpr
      intro z
      exact (hd (z.1,z.2) ⟨hR (sphere_subset_closedBall z.1.property),
        hS (sphere_subset_closedBall z.2.property)⟩).continuousAt.comp
          (f := fun z : ↥(sphere a r) × ↥(sphere b s) => ((z.1 : ℂ),(z.2 : ℂ)))
          (by fun_prop)⟩
  let T := integrateSecond hs F.curry
  have K : AnalyticAt ℂ (fun p : ℂ × ℂ => kernel a r p.1) (a,b) :=
    (kernelAt a hr).comp (x := (a,b)) (f := Prod.fst) analyticAt_fst
  have L : AnalyticAt ℂ (fun p : ℂ × ℂ => kernel b s p.2) (a,b) :=
    (kernelAt b hs).comp (x := (a,b)) (f := Prod.snd) analyticAt_snd
  have G := K.mul ((T.analyticAt _).comp L)
  apply (((mean a hr).analyticAt _).comp G).congr
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds
    (show (a,b) ∈ ball a r ×ˢ ball b s from ⟨mem_ball_self hr, mem_ball_self hs⟩)] with p hp
  refine meanValue hr hp.1 (f := fun z => f (z,p.2)) ?_ ?_
  · intro z hz
    exact ((hd (z,p.2) ⟨hR hz,hS (ball_subset_closedBall hp.2)⟩).comp z
      (f := fun x => (x,p.2)) (by fun_prop)).differentiableWithinAt
  · intro z
    refine meanValue hs hp.2 (f := fun w => f (z,w)) ?_ (F := F.curry z) (fun _ => rfl)
    intro w hw
    exact ((hd (z,w) ⟨hR (sphere_subset_closedBall z.property),hS hw⟩).comp w
      (f := fun y => ((z : ℂ),y)) (by fun_prop)).differentiableWithinAt

end ReviewChecks

namespace ReviewChecks
open Metric RegularTwoParameterRMatrix
open scoped Matrix.Norms.Operator
variable {d : ℕ}


private def pos (r : ℝ) := ∃ s : ℝ, s ≠ 0 ∧ r = s * s
private def sq (z : ℂ) := z.re * z.re + z.im * z.im
private def inside (r : ℝ) (z : ℂ) := pos (r * r - sq z)

private theorem posIff (r : ℝ) : pos r ↔ 0 < r := by
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact mul_self_pos.mpr hs
  · intro h
    exact ⟨_, Real.sqrt_ne_zero'.mpr h, (Real.mul_self_sqrt h.le).symm⟩

private theorem sqNorm (z : ℂ) : sq z = ‖z‖^2 := (Complex.sq_norm z).symm

private theorem insideIff {r : ℝ} (hr : 0 < r) (z : ℂ) : inside r z ↔ z ∈ ball 0 r := by
  rw [inside, posIff, sqNorm, sub_pos, ← pow_two, mem_ball, dist_zero_right]
  exact sq_lt_sq₀ (norm_nonneg _) hr.le

private def diff1 (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) (a b : ℂ) :=
  ∀ e : ℝ, pos e → ∃ δ : ℝ, pos δ ∧
    ∀ p q : ℂ, let n := sq p + sq q
               pos (δ * δ - n) → pos n →
                 pos (e * e * n - sq (f (z.1+p,z.2+q) - f z - p * a - q * b))

private def slope (a b : ℂ) : (ℂ × ℂ) →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight a + (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight b

private theorem sizeBounds (p q : ℂ) :
    ‖(p,q)‖^2 ≤ ‖p‖^2 + ‖q‖^2 ∧ ‖p‖^2 + ‖q‖^2 ≤ 2 * ‖(p,q)‖^2 := by
  rw [Prod.norm_def]
  rcases le_total ‖p‖ ‖q‖ with h|h
  · rw [max_eq_right h]
    constructor <;> nlinarith [norm_nonneg p]
  · rw [max_eq_left h]
    constructor <;> nlinarith [norm_nonneg q]

private theorem diff1Iff (f : ℂ × ℂ → ℂ) (z : ℂ × ℂ) (a b : ℂ) :
    diff1 f z a b ↔ HasFDerivAt f (slope a b) z := by
  simp only [diff1, posIff, sqNorm, sub_pos, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff, Metric.eventually_nhds_iff, dist_zero_right]
  have sub (p q : ℂ) : f (z + (p,q)) - f z - slope a b (p,q) =
      f (z.1+p,z.2+q) - f z - p * a - q * b := by
    rw [sub_sub _ (p * a) (q * b)]
    rfl
  constructor
  · intro h e he
    obtain ⟨δ,hδ,hd⟩ := h (e/2) (by positivity)
    refine ⟨δ/2, by positivity, ?_⟩
    rintro ⟨p,q⟩ hpq
    by_cases hz : (p,q) = (0 : ℂ × ℂ)
    · simp [hz]
    have hn := norm_pos_iff.mpr hz
    obtain ⟨h₁,h₂⟩ := sizeBounds p q
    have hlt := hd p q (by nlinarith) (by nlinarith)
    rw [sub]
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg e), sq_nonneg (e * ‖(p,q)‖)]
  · intro h e he
    obtain ⟨δ,hδ,hd⟩ := h (show 0 < e/2 by positivity)
    refine ⟨δ,hδ,?_⟩
    intro p q hpq hn
    obtain ⟨h₁,_⟩ := sizeBounds p q
    have hle := @hd (p,q) (by nlinarith)
    rw [sub] at hle
    have hl := pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg e), mul_pos (sq_pos_of_pos he) hn]

private abbrev X (d : ℕ) := Fin 2 → Fin d
private abbrev Raw (d : ℕ) := ℂ → ℂ → Two d
private def entry (x y : X d) : Two d →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A x y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def asMatrix : (X d → X d → ℂ) →L[ℂ] Two d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => Matrix.of f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private def cell (R : Raw d) (x y : X d) (z : ℂ × ℂ) := R z.1 z.2 x y
private def diff (R : Raw d) (u v : ℂ) (A B : Two d) :=
  ∀ x y, diff1 (cell R x y) (u,v) (A x y) (B x y)

private theorem fromAnalytic (R : Raw d) (u v : ℂ)
    (an : AnalyticAt ℂ (Function.uncurry R) (u,v)) :
    ∃ A B, diff R u v A B := by
  let D := fun x y => fderiv ℂ (cell R x y) (u,v)
  refine ⟨Matrix.of fun x y => D x y (1,0), Matrix.of fun x y => D x y (0,1), ?_⟩
  intro x y
  have he : AnalyticAt ℂ (cell R x y) (u,v) := ((entry x y).analyticAt _).comp an
  have e : slope (D x y (1,0)) (D x y (0,1)) = D x y := by
    apply ContinuousLinearMap.ext
    intro p
    change p.1 • D x y (1,0) + p.2 • D x y (0,1) = _
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  rw [diff1Iff, Matrix.of_apply, Matrix.of_apply, e]
  exact he.differentiableAt.hasFDerivAt

private theorem toAnalytic {R : Raw d} {r : ℝ} (hr : 0 < r)
    (hd : ∀ u v, inside r u → inside r v → ∃ A B, diff R u v A B) :
    AnalyticOnNhd ℂ (Function.uncurry R) (ball 0 r ×ˢ ball 0 r) := by
  intro z hz
  have h : AnalyticAt ℂ (fun p : ℂ × ℂ => fun x y => cell R x y p) z := by
    apply analyticAt_pi_iff.mpr
    intro x
    apply analyticAt_pi_iff.mpr
    intro y
    refine bidisc isOpen_ball ?_ z hz
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    obtain ⟨A,B,h⟩ := hd u v ((insideIff hr _).mpr hu) ((insideIff hr _).mpr hv)
    exact ((diff1Iff _ _ _ _).mp (h x y)).differentiableAt
  exact (asMatrix.analyticAt _).comp h

private theorem firstPartial {R : Raw d} {t : ℂ} {A B : Two d}
    (an : AnalyticAt ℂ (Function.uncurry R) (t,t)) (h : diff R t t A B) :
    HasDerivAt (fun z => R z t) A t := by
  have ht := (hasDerivAt_id' t).prodMk (hasDerivAt_const t t)
  have f : DifferentiableAt ℂ (fun z => R z t) t :=
    an.differentiableAt.comp t (f := fun z => (z,t)) ht.differentiableAt
  suffices deriv (fun z => R z t) t = A by rw [← this]; exact f.hasDerivAt
  ext x y
  have h₁ := (entry x y).hasFDerivAt.comp_hasDerivAt t f.hasDerivAt
  have h₂ := ((diff1Iff _ _ _ _).mp (h x y)).comp_hasDerivAt t (f := fun z => (z,t)) ht
  have e : deriv (fun z => R z t) t x y = slope (A x y) (B x y) (1,0) := h₁.unique h₂
  simpa [slope] using e

open GeneralizedReshetikhinCondition (strictPart)
open ReshetikhinCondition (IsBondDensity)

private def perm (d : ℕ) : Two d :=
  Matrix.of fun x y => if x 0 = y 1 ∧ x 1 = y 0 then 1 else 0

private theorem permEq : perm d = flipTwo d := by
  ext s t
  rw [perm, Matrix.of_apply, flipTwo, swap_apply]
  have e : s ∘ Equiv.swap 0 1 = t ↔ s 0 = t 1 ∧ s 1 = t 0 := by
    constructor
    · exact fun h => ⟨congrFun h 1, congrFun h 0⟩
    · intro h
      funext i
      fin_cases i
      · exact h.2
      · exact h.1
  simp only [e]

private def pair (i j : Fin 3) (hne : i ≠ j) : Fin 2 ↪ Fin 3 :=
  ⟨fun k => if k = 0 then i else j, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

private theorem outerEq (A : Two d) : Op.embed (pair 0 2 (by decide)) A = outside A := by
  ext s t
  have off : (∀ i, (∀ a, pair 0 2 (by decide) a ≠ i) → s i = t i) ↔ s 1 = t 1 := by
    constructor
    · exact fun h => h 1 (by decide)
    · intro h i hi
      fin_cases i
      · exact absurd rfl (hi 0)
      · exact h
      · exact absurd rfl (hi 1)
  have on (u : Fin 3 → Fin d) : u ∘ pair 0 2 (by decide) = ![u 0,u 2] := by
    funext a
    fin_cases a <;> rfl
  rw [Op.embed_apply, on, on]
  simp only [off, outside, Matrix.of_apply]

private def put (a b : Fin d) (k : Fin 2) := if k = 0 then a else b

private def strict (a : Two d) (x y : X d) :=
  a x y - (if x 1 = y 1 then (∑ k, a (put (x 0) k) (put (y 0) k)) / (d : ℂ) else 0)
        - (if x 0 = y 0 then (∑ k, a (put k (x 1)) (put k (y 1))) / (d : ℂ) else 0)
        + (if x = y then (∑ k, a k k) / (d : ℂ)^2 else 0)

private theorem strictIff (a : Two d) : (∃ x y, strict a x y ≠ 0) ↔ strictPart a ≠ 0 := by
  have putEq (s t : Fin d) : put s t = ![s,t] := by
    funext i
    fin_cases i <;> rfl
  have e (x y : X d) : strict a x y = strictPart a x y := by
    simp [strict, strictPart, putEq, Op.site, Op.tensor_apply, Fin.prod_univ_two,
      Matrix.one_apply, Matrix.trace, div_eq_mul_inv, mul_comm, ite_mul, mul_ite]
  constructor
  · rintro ⟨x,y,h⟩ he
    exact h ((e x y).trans (congrFun₂ he x y))
  · intro hn
    by_contra! h
    apply hn
    ext x y
    rw [← e, h]
    rfl

private def checkR (R : Raw d) : Checked d := fun p => flipTwo d * R p.1 p.2
private def localH (A : Two d) := (-Complex.I) • (perm d * A)

private def rawProperty (H : ChainFamily .periodic) : Prop :=
  ∃ ρ : ℝ, pos ρ ∧ ∃ R : Raw H.dim,
    (∀ u v, inside ρ u → inside ρ v → ∃ A B, diff R u v A B) ∧
    (∀ z, inside ρ z → R z z = perm H.dim) ∧
    (∀ u v w, inside ρ u → inside ρ v → inside ρ w →
      let L := Op.embed (pair 0 1 (by decide)) (R u v)
      let M := Op.embed (pair 0 2 (by decide)) (R u w)
      let K := Op.embed (pair 1 2 (by decide)) (R v w)
      L * M * K = K * M * L) ∧
    (∀ t : ℝ, inside ρ t → ∀ A B, diff R t t A B → (localH A).IsHermitian) ∧
    (∃ A B, diff R 0 0 A B ∧ IsBondDensity H (localH A) ∧ ∃ x y, strict (localH A) x y ≠ 0)

private theorem ybeIff (R : Raw d) (u v w : ℂ) :
    (let L := Op.embed (pair 0 1 (by decide)) (R u v)
     let M := Op.embed (pair 0 2 (by decide)) (R u w)
     let K := Op.embed (pair 1 2 (by decide)) (R v w)
     L * M * K = K * M * L) ↔ Braid (checkR R) u v w := by
  have l : pair 0 1 (by decide) = Chain.shift 0 (by decide) := by
    ext i
    fin_cases i <;> rfl
  have k : pair 1 2 (by decide) = Chain.shift 1 (by decide) := by
    ext i
    fin_cases i <;> rfl
  simp only [outerEq, l, k]
  exact braidIff _ _ _

private theorem flipFlip (A : Two d) : flipTwo d * (flipTwo d * A) = A := by
  rw [← mul_assoc, flipTwo, swap_mul_self, one_mul]

private theorem recover {R : Raw d} {t : ℝ} {A B : Two d}
    (an : AnalyticAt ℂ (Function.uncurry R) (t,t)) (h : diff R t t A B) :
    density (checkR R) t = localH A := by
  have e := ((firstPartial an h).const_mul (flipTwo d)).deriv
  unfold density checkR localH
  rw [permEq]
  exact congrArg (fun M : Two d => (-Complex.I) • M) e

private theorem realInside {r : ℝ} (hr : 0 < r) (t : ℝ) :
    inside r (t : ℂ) ↔ t ∈ Set.Ioo (-r) r := by
  rw [insideIff hr, mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  rfl

theorem propertyIff (H : ChainFamily .periodic) :
    RegularTwoParameterRMatrix.criterion.property H ↔ refProperty H := by
  change Satisfies H ↔ rawProperty H
  constructor
  · rintro ⟨r, hr, C, ha, hz, hy, ht, hg, hs⟩
    let R : Raw H.dim := fun u v => flipTwo H.dim * C (u,v)
    have inv : checkR R = C := funext fun p => flipFlip (C p)
    have an : AnalyticOnNhd ℂ (Function.uncurry R) (ball 0 r ×ˢ ball 0 r) :=
      fun z h => (analyticAt_const (v := flipTwo H.dim)).mul (ha z h)
    refine ⟨r, (posIff _).mpr hr, R, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v hu hv
      exact fromAnalytic R u v (an (u,v)
        ⟨(insideIff hr u).mp hu,(insideIff hr v).mp hv⟩)
    · intro z h
      rw [permEq]
      exact (congrArg (flipTwo H.dim * ·) (hz z ((insideIff hr _).mp h))).trans (mul_one _)
    · intro u v w hu hv hw
      apply (ybeIff R u v w).mpr
      rw [inv]
      exact hy u ((insideIff hr _).mp hu) v ((insideIff hr _).mp hv) w ((insideIff hr _).mp hw)
    · intro t h A B hD
      have m := (insideIff hr _).mp h
      rw [← recover (t := t) (an (t,t) ⟨m,m⟩) hD, inv]
      exact ht t ((realInside hr t).mp h)
    · have h := an (0,0) ⟨mem_ball_self hr,mem_ball_self hr⟩
      obtain ⟨A,B,hD⟩ := fromAnalytic R 0 0 h
      refine ⟨A,B,hD,?_⟩
      have e : density C 0 = localH A := by
        rw [← inv]
        apply recover <;> simpa
      rw [strictIff, ← e]
      exact ⟨hg,hs⟩
  · rintro ⟨r, hp, R, hd, hz, hy, ht, A, B, hD, hg, hs⟩
    have hr := (posIff _).mp hp
    have an := toAnalytic hr hd
    refine ⟨r,hr,checkR R,?_,?_,?_,?_,?_⟩
    · intro z h
      exact (analyticAt_const (v := flipTwo H.dim)).mul (an z h)
    · intro z h
      rw [checkR, hz z ((insideIff hr _).mpr h), permEq, flipTwo, swap_mul_self]
    · intro u hu v hv w hw
      exact (ybeIff R u v w).mp (hy u v w ((insideIff hr _).mpr hu)
        ((insideIff hr _).mpr hv) ((insideIff hr _).mpr hw))
    · intro t h
      have hi := (realInside hr t).mpr h
      have m := (insideIff hr _).mp hi
      obtain ⟨X,Y,Hd⟩ := hd t t hi hi
      rw [recover (t := t) (an (t,t) ⟨m,m⟩) Hd]
      exact ht t hi X Y Hd
    · have e : density (checkR R) 0 = localH A := by
        apply recover (B := B)
        · apply an
          simp [hr]
        · simpa using hD
      rw [e]
      exact ⟨hg,(strictIff _).mp hs⟩

end ReviewChecks
