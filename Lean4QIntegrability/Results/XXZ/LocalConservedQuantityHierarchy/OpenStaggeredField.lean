module

public import Lean4QIntegrability.Tasks.XXZ.LocalConservedQuantityHierarchy
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.OpenStaggeredField

namespace Lean4QIntegrability.Results.XXZ.LocalConservedQuantityHierarchy

/-- An open staggered-field XXZ chain (`hs * Δ ≠ 0`) on even chain lengths has no commuting
hierarchy of conserved charges of strictly increasing exact ranges. -/
public theorem openFreeStaggeredField :
    Tasks.XXZ.LocalConservedQuantityHierarchy.openFree.staggeredField :=
  Claim.excludeOn NoHigherLocalCharges.openFreeStaggeredField
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree.symm
    (fun _ _ => trivial) NoHigherLocalCharges.openFreeStaggeredField.applicable

end Lean4QIntegrability.Results.XXZ.LocalConservedQuantityHierarchy
