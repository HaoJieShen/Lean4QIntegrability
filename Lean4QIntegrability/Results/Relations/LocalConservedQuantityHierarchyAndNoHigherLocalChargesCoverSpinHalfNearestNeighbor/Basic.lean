module

public import Lean4QIntegrability.Tasks.Relations.LocalConservedQuantityHierarchyAndNoHigherLocalChargesCoverSpinHalfNearestNeighbor
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.Classification.Periodic

namespace Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyAndNoHigherLocalChargesCoverSpinHalfNearestNeighbor

open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.Classification

/-- On a ring, every chain of the uniform nearest-neighbor spin-half model either admits a
hierarchy of commuting local conserved quantities or has no local conserved quantity beyond
its interaction range. Every parameter choice lies in one of the seventeen leaf subdomains,
and on each leaf one of the two criteria applies and holds. -/
public theorem periodic :
    Tasks.Relations.LocalConservedQuantityHierarchyAndNoHigherLocalChargesCoverSpinHalfNearestNeighbor.periodic where
  -- The full parameter space is nonempty: take zero exchange and zero field.
  nonempty := ⟨_, ⟨0, 0⟩, trivial, rfl⟩
  covered := by
    rintro H ⟨p, -, rfl⟩
    -- Step 1: the leaf that contains the parameters.
    have inside := classify_contains p
    -- Step 2: the criterion that applies and holds throughout that leaf.
    have claim := domain_claim (classify p)
    refine ⟨(classify p).outcome.criterion, ?_, claim.applicable p inside, claim.satisfies p inside⟩
    cases (classify p).outcome <;> simp [Outcome.criterion]

end Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyAndNoHigherLocalChargesCoverSpinHalfNearestNeighbor
