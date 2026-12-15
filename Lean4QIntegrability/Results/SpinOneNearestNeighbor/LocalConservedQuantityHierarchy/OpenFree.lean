module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic

/-! Products on the first k sites fit without wrapping. The range lower bound
persists under restriction to open intervals, and there is no closing bond. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy

public theorem openFreeFreeSpins :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.openFree.freeSpins :=
  hierarchyFreeSpins .openFree

public theorem openFreeRankOneCommonProjector :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.openFree.rankOneCommonProjector :=
  hierarchyRankOneCommonProjector .openFree

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
