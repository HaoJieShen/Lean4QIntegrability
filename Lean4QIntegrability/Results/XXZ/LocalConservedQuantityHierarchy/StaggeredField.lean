module

public import Lean4QIntegrability.Tasks.XXZ.LocalConservedQuantityHierarchy
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.StaggeredField

namespace Lean4QIntegrability.Results.XXZ.LocalConservedQuantityHierarchy

/-- A periodic staggered-field XXZ chain (`hs * Δ ≠ 0`) on even chain lengths has no commuting
hierarchy of conserved charges of strictly increasing exact ranges. -/
public theorem periodicStaggeredField :
    Tasks.XXZ.LocalConservedQuantityHierarchy.periodic.staggeredField :=
  Claim.excludeOn NoHigherLocalCharges.periodicStaggeredField
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic.symm
    (fun _ _ => trivial) NoHigherLocalCharges.periodicStaggeredField.applicable

end Lean4QIntegrability.Results.XXZ.LocalConservedQuantityHierarchy
