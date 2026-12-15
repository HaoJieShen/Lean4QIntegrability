module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.NoHigherLocalCharges
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.OpenFree

/-! The free-end hierarchy and absence criteria have the same applicability predicate. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges

public theorem openFreeFreeSpins :
    Tasks.SpinOneNearestNeighbor.NoHigherLocalCharges.openFree.freeSpins :=
  Claim.excludeOn LocalConservedQuantityHierarchy.openFreeFreeSpins
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree
    (fun _ _ => trivial)
    fun p hp => LocalConservedQuantityHierarchy.openFreeFreeSpins.applicable p hp

public theorem openFreeRankOneCommonProjector :
    Tasks.SpinOneNearestNeighbor.NoHigherLocalCharges.openFree.rankOneCommonProjector :=
  Claim.excludeOn LocalConservedQuantityHierarchy.openFreeRankOneCommonProjector
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree
    (fun _ _ => trivial)
    fun p hp => LocalConservedQuantityHierarchy.openFreeRankOneCommonProjector.applicable p hp

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges
