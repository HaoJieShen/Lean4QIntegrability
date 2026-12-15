module

public import Lean4QIntegrability.Tasks.Specializations.XXZ

namespace Lean4QIntegrability.Results.XXZ.Specializations

open Lean4QIntegrability.XXZ

/-- The open free-end XX chain is the zero-field family at anisotropy `0`. -/
public theorem openFreeXXToZeroField :
    Tasks.Specializations.XXZ.openFree.xx_to_XXZ_zeroField :=
  Model.Specializes.of_subset
    ⟨⟨0, fun _ _ => 0⟩, fun _ _ => rfl, rfl⟩
    fun _ => xx_zeroField

/-- The open free-end XXX chain is the zero-field family at anisotropy `1`. -/
public theorem openFreeXXXToZeroField :
    Tasks.Specializations.XXZ.openFree.xxx_to_XXZ_zeroField :=
  Model.Specializes.of_subset
    ⟨⟨1, fun _ _ => 0⟩, fun _ _ => rfl, rfl⟩
    fun _ => xxx_zeroField

/-- The open free-end easy-plane XXZ chain is a subset of the zero-field family. -/
public theorem openFreeZeroFieldEasyPlaneToZeroField :
    Tasks.Specializations.XXZ.openFree.zeroFieldEasyPlane_to_XXZ_zeroField :=
  Model.Specializes.of_subset
    ⟨⟨0, fun _ _ => 0⟩, xx_zeroFieldEasyPlane ⟨fun _ _ => rfl, rfl⟩⟩
    fun _ => zeroFieldEasyPlane_zeroField

end Lean4QIntegrability.Results.XXZ.Specializations
