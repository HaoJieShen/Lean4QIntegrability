module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Periodic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Applicable
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField

/-! Every full-rank periodic spin-1/2 chain lies in the scope of `HokkyoNonintegrability`
by `RankTwoDifferentKernels.applicable_of_det`. On the four full-rank integrable subdomains,
the already-verified failures of `NoHigherLocalCharges` therefore refute the Hokkyo criterion
directly through `HokkyoNonintegrabilityImpliesNoHigherLocalCharges.periodic`. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.HokkyoNonintegrability

open Lean4QIntegrability.SpinHalfNearestNeighbor
open NoHigherLocalCharges.RankTwoDifferentKernels (applicable_of_det)
/-- Helper: combine full-rank Hokkyo applicability with a verified failure of
`NoHigherLocalCharges` on the same periodic subdomain. -/
private theorem mkFullRankFails {P : Parameters → Prop}
    (det_ne : ∀ p, P p → p.J.det ≠ 0)
    (hNoHi : FailsClaim SpinHalfNearestNeighbor.periodic
      Lean4QIntegrability.NoHigherLocalCharges.periodic P) :
    FailsClaim SpinHalfNearestNeighbor.periodic
      Lean4QIntegrability.HokkyoNonintegrability.criterion P where
  nonempty := hNoHi.nonempty
  applicable p hp := applicable_of_det (det_ne p hp)
  satisfies p hp hok :=
    hNoHi.satisfies p hp
      (Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.periodic
        (SpinHalfNearestNeighbor.periodic.family p) trivial
        (applicable_of_det (det_ne p hp))
        hok).2

public theorem periodicXXX :
    Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability.periodic.xxx :=
  mkFullRankFails (fun _ hp => rank_three_iff_det_ne_zero.mp hp.2.1)
    NoHigherLocalCharges.periodicXXX

public theorem periodicXXZAxialField :
    Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability.periodic.xxzAxialField :=
  mkFullRankFails (fun _ hp => rank_three_iff_det_ne_zero.mp hp.2.1)
    NoHigherLocalCharges.periodicXXZAxialField

public theorem periodicXYZZeroField :
    Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability.periodic.xyzZeroField :=
  mkFullRankFails (fun _ hp => rank_three_iff_det_ne_zero.mp hp.2.1)
    NoHigherLocalCharges.periodicXYZZeroField

public theorem periodicChiralFullRankAxial :
    Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability.periodic.chiralFullRankAxial :=
  mkFullRankFails (fun _ hp => hp.2.1)
    NoHigherLocalCharges.periodicChiralFullRankAxial

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.HokkyoNonintegrability
