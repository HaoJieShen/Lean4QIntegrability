module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.OpenIsingMixed

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

/-- An open-chain mixed-field Ising chain has no commuting hierarchy of conserved charges of
strictly increasing exact ranges. -/
public theorem openIsingMixed :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.openFree.isingMixed :=
  Claim.excludeOn NoHigherLocalCharges.openIsingMixed
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree.symm
    (fun _ _ => trivial) NoHigherLocalCharges.openIsingMixed.applicable

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
