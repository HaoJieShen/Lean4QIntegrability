module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.OpenFullRankAndDiffKernels

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

/-- An open-chain rank-two distinct-kernel spin-1/2 chain has no commuting hierarchy of
conserved charges of strictly increasing exact ranges. -/
public theorem openRankTwoDifferentKernels :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.openFree.rankTwoDifferentKernels :=
  Claim.excludeOn NoHigherLocalCharges.openRankTwoDifferentKernels
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree.symm
    (fun _ _ => trivial) NoHigherLocalCharges.openRankTwoDifferentKernels.applicable

/-- An open-chain simple-spectrum XYZ chain in a nonzero uniform field has no commuting hierarchy
of conserved charges of strictly increasing exact ranges. -/
public theorem openXYZNonzeroField :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.openFree.xyzNonzeroField :=
  Claim.excludeOn NoHigherLocalCharges.openXYZNonzeroField
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree.symm
    (fun _ _ => trivial) NoHigherLocalCharges.openXYZNonzeroField.applicable

/-- An open-chain XXZ chain in an off-axis uniform field has no commuting hierarchy of conserved
charges of strictly increasing exact ranges. -/
public theorem openXXZOffAxisField :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.openFree.xxzOffAxisField :=
  Claim.excludeOn NoHigherLocalCharges.openXXZOffAxisField
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree.symm
    (fun _ _ => trivial) NoHigherLocalCharges.openXXZOffAxisField.applicable

/-- An open-chain invertible nonaxial chiral chain has no commuting hierarchy of conserved
charges of strictly increasing exact ranges. -/
public theorem openChiralFullRankNonaxial :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.openFree.chiralFullRankNonaxial :=
  Claim.excludeOn NoHigherLocalCharges.openChiralFullRankNonaxial
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree.symm
    (fun _ _ => trivial) NoHigherLocalCharges.openChiralFullRankNonaxial.applicable

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
