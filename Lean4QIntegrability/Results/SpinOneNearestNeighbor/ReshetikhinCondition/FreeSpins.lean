module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.ReshetikhinCondition
import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum

/-! Place the full spin-one potential at the source of a directed bond. Its
periodic translates count each site once, including on the two-site ring. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity leftBond rightBond of_commuting)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site)

private theorem generates {p : Parameters} (hp : freeSpins p) :
    IsBondDensity (periodic.family p) (Op.site (potential p) (0 : Fin 2)) := by
  have herm : (potential p).IsHermitian := by
    rw [Matrix.IsHermitian, potential, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Matrix.conjTranspose_smul, (generator_isHermitian i).eq,
        Complex.star_def, Complex.conj_ofReal]
  constructor
  · change (Op.site (potential p) (0 : Fin 2)).IsHermitian
    rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
    congr 1
    funext i
    by_cases h : i = 0 <;> simp [Function.update, h, herm.eq]
  · intro N _ hN
    change Chain.translationSum .periodic hN (Op.site (potential p) 0) =
      hamiltonian .periodic p N
    have hb : bondDensity p = 0 := by simp [bondDensity, show p.K = 0 from hp]
    simp [hamiltonian, hN, hb, Chain.translationSum, Boundary.starts,
      Op.embed_zero, embed_site, Chain.shift_apply, Chain.offset_zero]

private theorem adjacent (V : Spin.Mat 2) :
    Commute (leftBond (Op.site V 0)) (rightBond (Op.site V 0)) := by
  rw [leftBond, rightBond, embed_site, embed_site, Chain.shift_apply, Chain.shift_apply,
    Fin.val_zero, Chain.offset_zero, Chain.offset_zero]
  rw [Commute, SemiconjBy, Op.site, Op.site, Op.tensor_mul, Op.tensor_mul]
  congr 1
  funext j
  by_cases h : j = 0
  · subst j
    simp [Function.update]
  · simp [Function.update, h]

public theorem periodicFreeSpins :
    Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.freeSpins where
  nonempty := ⟨⟨0, 0⟩, rfl⟩
  applicable (p : Parameters) hp :=
    ⟨show 2 ≤ 3 by decide, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      Op.site (potential p) 0, generates hp⟩
  satisfies (p : Parameters) hp := of_commuting (generates hp) (adjacent (potential p))

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
