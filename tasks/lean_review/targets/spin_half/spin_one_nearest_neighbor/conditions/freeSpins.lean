import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∀ i j : Fin 8, p.K i j = 0

theorem equivalent (p : Parameters) : freeSpins p ↔ reference p := by
  unfold freeSpins reference
  exact ⟨fun h i j => by simp [h], fun h => Matrix.ext h⟩

end ReviewChecks
