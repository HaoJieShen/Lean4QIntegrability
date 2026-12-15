module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.NoHigherLocalCharges
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic

/-! The two criteria share their scope. The commuting hierarchy in each subdomain
therefore rules out the absence of higher charges by the verified periodic exclusion. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges

/-- Independent spins admit conserved strings of arbitrarily high fixed range. -/
public theorem periodicFreeSpins :
    Tasks.SpinOneNearestNeighbor.NoHigherLocalCharges.periodic.freeSpins :=
  Claim.excludeOn LocalConservedQuantityHierarchy.periodicFreeSpins
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic
    (fun _ _ => trivial)
    fun p hp => LocalConservedQuantityHierarchy.periodicFreeSpins.applicable p hp

/-- A conserved sector projector gives charges beyond the interaction range. -/
public theorem periodicRankOneCommonProjector :
    Tasks.SpinOneNearestNeighbor.NoHigherLocalCharges.periodic.rankOneCommonProjector :=
  Claim.excludeOn LocalConservedQuantityHierarchy.periodicRankOneCommonProjector
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic
    (fun _ _ => trivial)
    fun p hp => LocalConservedQuantityHierarchy.periodicRankOneCommonProjector.applicable p hp

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges
