module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.OpenPlanarInPlane

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

/-- An open-chain rank-two symmetric XY chain with a nonzero in-plane field has no commuting
hierarchy of conserved charges of strictly increasing exact ranges. -/
public theorem openXYInPlaneComponent :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.openFree.xyInPlaneComponent :=
  Claim.excludeOn NoHigherLocalCharges.openXYInPlaneComponent
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree.symm
    (fun _ _ => trivial) NoHigherLocalCharges.openXYInPlaneComponent.applicable

/-- An open-chain planar rank-two chiral chain with a nonzero in-plane field has no commuting
hierarchy of conserved charges of strictly increasing exact ranges. -/
public theorem openChiralRankTwoInPlaneField :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.openFree.chiralRankTwoInPlaneField :=
  Claim.excludeOn NoHigherLocalCharges.openChiralRankTwoInPlaneField
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree.symm
    (fun _ _ => trivial) NoHigherLocalCharges.openChiralRankTwoInPlaneField.applicable

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
