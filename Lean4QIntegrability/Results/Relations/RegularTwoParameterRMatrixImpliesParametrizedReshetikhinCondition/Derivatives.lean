module

public import Lean4QIntegrability.Results.Relations.RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition.Algebra
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition

open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

section
variable {M : Type} [NormedRing M] [NormedAlgebra ℂ M]
variable {t : ℂ} {f g : ℂ → M} {x y a b m n : M}

/-- A value and two derivatives, with a local representative of the first derivative. -/
private def Second (t : ℂ) (f : ℂ → M) (x a m : M) : Prop :=
  f t = x ∧ ∃ p : ℂ → M, p t = a ∧ (∀ᶠ z in 𝓝 t, HasDerivAt f (p z) z) ∧ HasDerivAt p m t

private theorem Second.add (hf : Second t f x a m) (hg : Second t g y b n) :
    Second t (fun z => f z + g z) (x + y) (a + b) (m + n) := by
  obtain ⟨rfl, p, rfl, hp, dp⟩ := hf
  obtain ⟨rfl, q, rfl, hq, dq⟩ := hg
  exact ⟨rfl, fun z => p z + q z, rfl,
    (hp.and hq).mono fun _ h => h.1.fun_add h.2, dp.fun_add dq⟩

private theorem Second.mul (hf : Second t f x a m) (hg : Second t g y b n) :
    Second t (fun z => f z * g z) (x * y) (a * y + x * b)
      (m * y + (a * b + a * b) + x * n) := by
  obtain ⟨rfl, p, rfl, hp, dp⟩ := hf
  obtain ⟨rfl, q, rfl, hq, dq⟩ := hg
  refine ⟨rfl, fun z => p z * g z + f z * q z, rfl,
    (hp.and hq).mono fun _ h => h.1.fun_mul h.2, ?_⟩
  simpa only [add_assoc] using
    (dp.fun_mul hq.self_of_nhds).fun_add (hp.self_of_nhds.fun_mul dq)

private theorem Second.eq (hf : Second t f x a m) (hg : Second t g y b n)
    (e : f =ᶠ[𝓝 t] g) : a = b ∧ m = n := by
  obtain ⟨_, p, rfl, hp, dp⟩ := hf
  obtain ⟨_, q, rfl, hq, dq⟩ := hg
  have he : p =ᶠ[𝓝 t] q := by
    filter_upwards [hp, hq, e.deriv] with z h k l
    exact h.deriv.symm.trans (l.trans k.deriv)
  exact ⟨he.self_of_nhds, dp.unique (dq.congr_of_eventuallyEq he)⟩

private theorem jets_of_eq {l r dl dr X Y : ℂ → M} {U V W Z : M}
    (hl : Second t l 1 x U) (hr : Second t r 1 y V)
    (hdl : Second t dl x U W) (hdr : Second t dr y V Z)
    (hx : Second t X x a m) (hy : Second t Y y b n)
    (h : ∀ᶠ z in 𝓝 t, Y z * (l z * r z) + dl z * r z =
      l z * dr z + (l z * r z) * X z) :
    Jets x y a b m n U V W Z := by
  have e := ((hy.mul (hl.mul hr)).add (hdl.mul hr)).eq
    ((hl.mul hdr).add ((hl.mul hr).mul hx)) h
  simpa only [one_mul, mul_one, Jets] using e

end

open RegularTwoParameterRMatrix
open ReshetikhinCondition (leftBond rightBond)

variable {d : ℕ} {t : ℂ} {C : Checked d}

private theorem embed_deriv (e : Fin 2 ↪ Fin 3) {f : ℂ → Two d} {x : Two d}
    (h : HasDerivAt f x t) : HasDerivAt (fun z => Op.embed e (f z)) (Op.embed e x) t :=
  (Op.embedLinear (B := Fin d) e).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

private theorem embedded (e : Fin 2 ↪ Fin 3) {f : ℂ → Two d} (h : AnalyticAt ℂ f t) :
    Second t (fun z => Op.embed e (f z)) (Op.embed e (f t)) (Op.embed e (deriv f t))
      (Op.embed e (deriv (deriv f) t)) :=
  ⟨rfl, fun z => Op.embed e (deriv f z), rfl,
    h.eventually_analyticAt.mono fun _ ha => embed_deriv e ha.differentiableAt.hasDerivAt,
    embed_deriv e h.deriv.differentiableAt.hasDerivAt⟩

private noncomputable def slice (C : Checked d) (w : ℂ) (u : ℂ) := C (u, w)

private noncomputable def diagonal (C : Checked d) (v : ℂ) := deriv (slice C v) v

private theorem slice_analytic {v : ℂ} (h : AnalyticAt ℂ C (v, t)) :
    AnalyticAt ℂ (slice C t) v :=
  h.comp (f := fun u : ℂ => (u, t)) (analyticAt_id.prod analyticAt_const)

private noncomputable def evaluation {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ((ℂ × ℂ) →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E (1, 0)

private theorem diagonal_analytic (h : AnalyticAt ℂ C (t, t)) :
    AnalyticAt ℂ (diagonal C) t := by
  let ev := evaluation (E := Two d)
  have diag : AnalyticAt ℂ (fun z : ℂ => (z, z)) t := analyticAt_id.prod analyticAt_id
  refine ((ev.analyticAt _).comp (h.fderiv.comp (f := fun z : ℂ => (z, z)) diag)).congr ?_
  filter_upwards [diag.continuousAt.eventually h.eventually_analyticAt] with v hv
  have p : HasDerivAt (fun u : ℂ => (u, v)) (1, 0) v :=
    (hasDerivAt_id' v).prodMk (hasDerivAt_const v v)
  exact (hv.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun u : ℂ => (u, v)) v p).deriv.symm

private theorem sutherland {v w : ℂ}
    (hv : AnalyticAt ℂ C (v, v)) (hw : AnalyticAt ℂ C (v, w))
    (reg : C (v, v) = 1) (braid : ∀ᶠ u in 𝓝 v, Braid C u v w) :
    rightBond (diagonal C v) * (leftBond (slice C w v) * rightBond (slice C w v)) +
      leftBond (deriv (slice C w) v) * rightBond (slice C w v) =
    leftBond (slice C w v) * rightBond (deriv (slice C w) v) +
      (leftBond (slice C w v) * rightBond (slice C w v)) * leftBond (diagonal C v) := by
  let l := Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3)
  let r := Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3)
  have dv := (slice_analytic hv).differentiableAt.hasDerivAt
  have dw := (slice_analytic hw).differentiableAt.hasDerivAt
  have lhs := ((embed_deriv r dv).fun_mul (embed_deriv l dw)).mul_const (rightBond (C (v, w)))
  have rhs := ((embed_deriv r dw).const_mul (leftBond (C (v, w)))).fun_mul (embed_deriv l dv)
  have e := lhs.unique (rhs.congr_of_eventuallyEq braid)
  simpa only [diagonal, slice, leftBond, rightBond, l, r, reg, Op.embed_one,
    one_mul, mul_one, add_mul, mul_assoc] using! e

variable {ρ : ℝ} (ha : AnalyticOnNhd ℂ C (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ))
    (reg : ∀ z ∈ Metric.ball 0 ρ, C (z, z) = 1)
    (braid : ∀ u ∈ Metric.ball 0 ρ, ∀ v ∈ Metric.ball 0 ρ, ∀ w ∈ Metric.ball 0 ρ, Braid C u v w)

include ha reg braid in
private theorem complex_identity (i : Fin d) (ht : t ∈ Metric.ball 0 ρ) :
    ∃ K, ParametrizedReshetikhinCondition.LocalIdentity
      ((-Complex.I) • diagonal C t) ((-Complex.I) • deriv (diagonal C) t) K := by
  let F := slice C t
  have hf : AnalyticAt ℂ F t := slice_analytic (ha _ ⟨ht, ht⟩)
  have hd := diagonal_analytic (ha (t, t) ⟨ht, ht⟩)
  let l := Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3)
  let r := Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3)
  have hl := embedded l hf
  have hr := embedded r hf
  have hF : F t = 1 := reg t ht
  rw [hF, Op.embed_one] at hl hr
  refine identity_of_jets i (diagonal C t) (deriv (diagonal C) t)
    (deriv (deriv (diagonal C)) t) (deriv (deriv F) t) (deriv (deriv (deriv F)) t) ?_
  have e : ∀ᶠ v in 𝓝 t,
      rightBond (diagonal C v) * (leftBond (F v) * rightBond (F v)) +
        leftBond (deriv F v) * rightBond (F v) =
      leftBond (F v) * rightBond (deriv F v) +
        (leftBond (F v) * rightBond (F v)) * leftBond (diagonal C v) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ht] with v hv
    exact sutherland (ha _ ⟨hv, hv⟩) (ha _ ⟨hv, ht⟩) (reg v hv)
      (by filter_upwards [Metric.isOpen_ball.mem_nhds hv] with u hu using braid u hu v hv t ht)
  exact jets_of_eq hl hr (embedded l hf.deriv) (embedded r hf.deriv)
    (embedded l hd) (embedded r hd) e

private theorem in_disc {s : ℝ} (hs : s ∈ Set.Ioo (-ρ) ρ) :
    (s : ℂ) ∈ Metric.ball 0 ρ := by
  simpa [Metric.mem_ball, abs_lt] using hs

include ha in
theorem smooth : ContDiffOn ℝ ∞ (density C) (Set.Ioo (-ρ) ρ) := by
  intro s hs
  have h := diagonal_analytic (ha (s, s) ⟨in_disc hs, in_disc hs⟩)
  have a : AnalyticAt ℝ (fun u : ℝ => diagonal C u) s :=
    (h.restrictScalars (𝕜 := ℝ)).comp (f := Complex.ofRealCLM) (Complex.ofRealCLM.analyticAt s)
  exact (analyticAt_const (v := -Complex.I) |>.fun_smul a).contDiffAt.contDiffWithinAt

include ha reg braid in
theorem local_identity (i : Fin d) {s : ℝ} (hs : s ∈ Set.Ioo (-ρ) ρ) :
    ∃ K, ParametrizedReshetikhinCondition.LocalIdentity (density C s) (deriv (density C) s) K := by
  have h := diagonal_analytic (ha (s, s) ⟨in_disc hs, in_disc hs⟩)
  have dh : HasDerivAt (fun v : ℝ => diagonal C v) (deriv (diagonal C) s) s := by
    have e := h.differentiableAt.hasDerivAt.scomp s (h := Complex.ofRealCLM)
      Complex.ofRealCLM.hasDerivAt
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using! e
  have dd : HasDerivAt (density C) ((-Complex.I) • deriv (diagonal C) s) s :=
    dh.const_smul (-Complex.I)
  erw [dd.deriv]
  exact complex_identity ha reg braid i (in_disc hs)

end Lean4QIntegrability.Results.Relations.RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition
