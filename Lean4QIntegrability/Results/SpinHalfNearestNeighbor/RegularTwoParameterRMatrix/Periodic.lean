module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.Density
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable.StrictPart
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.ZeroCorrection
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open ReshetikhinFamily
open NotApplicable (strictPart_eq_bondDensity bondDensity_eq_zero_of_freeSpins)

private theorem applicable (p : Parameters) : Applicable (periodic.family p) :=
  ⟨⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
    fieldBondDensity p, fieldBondDensity_isBondDensity p⟩, fun h => False.elim (by
      change 2 ≤ 1 at h
      omega)⟩

public theorem periodicXXX :
    Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodic.xxx where
  nonempty := GeneralizedReshetikhinCondition.periodicXXX.nonempty
  applicable p _ := applicable p
  satisfies (p : Parameters) hp := by
    obtain ⟨J, _, hJ⟩ := (full_rank_scalar_iff p).mp hp
    refine ⟨1, one_pos, witness p J, fun z _ => analytic _ _ z, fun z _ => regular _ _ z,
      fun u _ v _ w _ => dressed_braid J (axisMatrix p.b) u v w,
      fun t _ => hermitian p J hJ t, ?_, ?_⟩
    · erw [anchor p J hJ]
      exact fieldBondDensity_isBondDensity p
    · obtain ⟨h, hd, hn⟩ := (GeneralizedReshetikhinCondition.periodicXXX.applicable p hp).2.2.2
      change GeneralizedReshetikhinCondition.strictPart (density (witness p J) 0) ≠ 0
      erw [anchor p J hJ, strictPart_eq_bondDensity p (fieldBondDensity_isBondDensity p),
        ← strictPart_eq_bondDensity p hd]
      exact hn

public theorem periodicFreeSpins :
    Tasks.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix.periodic.freeSpins where
  nonempty := ⟨⟨0, 0⟩, rfl⟩
  applicable p _ := applicable p
  satisfies (p : Parameters) hp := by
    rintro ⟨_, _, _, _, _, _, _, hd, hn⟩
    exact hn ((strictPart_eq_bondDensity p hd).trans (bondDensity_eq_zero_of_freeSpins hp))

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.RegularTwoParameterRMatrix
