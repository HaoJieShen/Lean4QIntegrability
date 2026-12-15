module

public import Lean4QIntegrability.Tasks.Relations.RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition
import Lean4QIntegrability.Results.Relations.RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition.Derivatives
import Mathlib.Analysis.Calculus.ContDiff.Comp

namespace Lean4QIntegrability.Results.Relations.RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition

open RegularTwoParameterRMatrix
open scoped ContDiff Matrix.Norms.Elementwise

-- The criterion uses the matrix operator norm for products. The target uses the
-- entrywise norm. Both induce the same topology, so the identity is continuous.
private theorem change_norm {d : ℕ} {f : ℝ → Op (Fin d) (Fin 2)} {s : Set ℝ}
    (h : @ContDiffOn ℝ _ ℝ _ _ (Op (Fin d) (Fin 2)) Matrix.linftyOpNormedAddCommGroup
      Matrix.linftyOpNormedSpace ∞ f s) : ContDiffOn ℝ ∞ f s := by
  let e := ContinuousLinearMap.id ℝ (Op (Fin d) (Fin 2))
  have he := @ContinuousLinearMap.contDiff ℝ _ (Op (Fin d) (Fin 2)) _
    Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
    Matrix.normedAddCommGroup Matrix.normedSpace ∞ e
  exact @ContDiff.comp_contDiffOn ℝ ℝ _ _ _ _ _ Matrix.linftyOpNormedAddCommGroup
    Matrix.linftyOpNormedSpace Matrix.normedAddCommGroup Matrix.normedSpace ∞ s _ f he h

/-- The same radius and density work, with a difference witness at each real parameter. -/
public theorem periodic : Tasks.Relations.RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition.periodic := by
  rintro H _ ⟨scope, _⟩ ⟨ρ, pos, C, ha, reg, braid, herm, anchor, _⟩
  have dim : 2 ≤ H.dim := scope.1
  exact ⟨scope, ρ, pos, density C, change_norm (smooth ha), herm, anchor,
    fun _ ht => local_identity ha reg braid ⟨0, by omega⟩ ht⟩

end Lean4QIntegrability.Results.Relations.RegularTwoParameterRMatrixImpliesParametrizedReshetikhinCondition
