module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenFreeFermion

/-! Failure of `NoHigherLocalCharges` on the open free-end `isingTransverse`, `xyNormalField`,
and `chiralPlanarNormalField` subdomains of `SpinHalfNearestNeighbor`, derived immediately from
their open-chain Majorana hierarchies via
`LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree`. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

public theorem openFreeIsingTransverse :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.openFree.isingTransverse :=
  Claim.excludeOn LocalConservedQuantityHierarchy.openFreeIsingTransverse
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree
    (fun _ _ => trivial)
    fun p hp => LocalConservedQuantityHierarchy.openFreeIsingTransverse.applicable p hp

public theorem openFreeXYNormalField :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.openFree.xyNormalField :=
  Claim.excludeOn LocalConservedQuantityHierarchy.openFreeXYNormalField
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree
    (fun _ _ => trivial)
    fun p hp => LocalConservedQuantityHierarchy.openFreeXYNormalField.applicable p hp

public theorem openFreeChiralPlanarNormalField :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.openFree.chiralPlanarNormalField :=
  Claim.excludeOn LocalConservedQuantityHierarchy.openFreeChiralPlanarNormalField
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree
    (fun _ _ => trivial)
    fun p hp => LocalConservedQuantityHierarchy.openFreeChiralPlanarNormalField.applicable p hp

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
