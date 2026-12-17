module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Basic
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Charges
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralPlanarNormalField.Charges
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.TensorRows
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.WindowCoefficient

/-! Inverse problem for the planar range-three witness. The same sum of
`ZXY - YXZ` works for the whole YZ plane. We recover that plane from the
commutator, allowing an arbitrary real exchange and field at the outset.
This concerns one fixed charge, not all witnesses of the criterion. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity

open Lean4QIntegrability.SpinHalfNearestNeighbor
open LocalConservedQuantityHierarchy.IsingTransverse (axisCharge chargeDensity ends)
open LocalConservedQuantityHierarchy.ChiralPlanarNormalField (axisCharge_commute_planar)
open NoHigherLocalCharges.PlanarInPlane
open NoHigherLocalCharges.RankTwoDifferentKernels (coeff_translationSum_window)
open Chain (offset)

variable {N : ℕ}

private theorem list_three (s : Fin N) (x y z : Pauli) :
    placedList s [x,y,z] = placed s (![x,y,z] : PauliWord 3) := by
  rw [placedList_eq]
  apply congrArg (placed s)
  funext i
  fin_cases i <;> rfl

private theorem triple (size : 6 ≤ N) (s : Fin N) (x y z : Pauli)
    (hx : x ≠ .I) (hz : z ≠ .I) :
    listCoeff (axisCharge N 2 (by omega)) s [x,y,z] =
      (if x = .Z ∧ y = .X ∧ z = .Y then (1 : ℂ) else 0) -
      (if x = .Y ∧ y = .X ∧ z = .Z then (1 : ℂ) else 0) := by
  have eq (a b : Pauli) :
      (![x,y,z] : PauliWord 3) = ends 2 a b ↔ x = a ∧ y = .X ∧ z = b := by
    refine ⟨fun e => ⟨congrFun e 0, congrFun e 1, congrFun e 2⟩, ?_⟩
    rintro ⟨rfl, rfl, rfl⟩
    funext i
    fin_cases i <;> rfl
  rw [listCoeff, list_three, axisCharge, coeff_translationSum_window (m := 2) size s _ hx hz,
    chargeDensity, PauliWord.coeff_sub, PauliWord.coeff_matrix, PauliWord.coeff_matrix]
  simp only [eq]

private theorem table (size : 6 ≤ N) (s : Fin N) (a : Pauli) :
    endpointTable (axisCharge N 2 (by omega)) s [a] =
      if a = .X then -crossTable .X else 0 := by
  ext i j
  change listCoeff _ s [axis i, a, axis j] = _
  rw [triple size s _ _ _ (NoHigherLocalCharges.XYZZeroField.axis_ne_I i)
    (NoHigherLocalCharges.XYZZeroField.axis_ne_I j)]
  by_cases h : a = .X
  · subst a
    fin_cases i <;> fin_cases j <;> simp [axis, crossTable]
  · simp [h]

/-- A four-site obstruction. Even just keeping the commutator within range
three forces both the first row and the first column of the exchange to vanish. -/
public theorem planar_exchange_of_bounded_commutator (size : 8 ≤ N) (p : Parameters)
    (bounded : ⁅hamiltonian .periodic p N, axisCharge N 2 (by omega)⁆ ∈
      Chain.rangeLE (Fin 2) .periodic N 3) :
    (∀ i, p.J 0 i = 0) ∧ (∀ i, p.J i 0 = 0) := by
  have : NeZero N := ⟨by omega⟩
  have localQ : axisCharge N 2 (by omega) ∈ Chain.rangeLE (Fin 2) .periodic N 3 :=
    Chain.translationSum_mem_rangeLE _ le_rfl _
  have rows (x y : Pauli) := extension_rows_of_bounded_commutator (n := 0)
    size p localQ bounded 0 x y [] rfl
  have xy := rows .X .Y
  have yx := rows .Y .X
  simp only [List.nil_append, table (by omega : 6 ≤ N), ↓reduceIte] at xy yx
  constructor
  · intro i
    have h := congrFun (congrFun xy 1) i
    simpa [Matrix.mul_apply, Fin.sum_univ_three, crossTable] using h.symm
  · intro i
    have h := congrFun (congrFun yx i) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_three, crossTable] using h

private noncomputable def fieldRow (Q : Op (Fin 2) (Fin N)) (s : Fin N) (z a : Pauli) : ℂ :=
  ∑ i : Fin 3, (placedList s [.X,.X,z]).response (placed (offset s i.val) ![a]) Q

private theorem field_row (size : 6 ≤ N) (Q : Op (Fin 2) (Fin N)) (s : Fin N) (z a : Pauli) :
    fieldRow Q s z a =
      (Pauli.X.phase a - a.phase .X) * listCoeff Q s [Pauli.X.combine a,.X,z] +
      (Pauli.X.phase a - a.phase .X) * listCoeff Q s [.X,Pauli.X.combine a,z] +
      (z.phase a - a.phase z) * listCoeff Q s [.X,.X,z.combine a] := by
  rw [fieldRow, Fin.sum_univ_three]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (field_list_response Q s .X a [] [.X,z] (by simp; omega))
    (field_list_response Q s .X a [.X] [z] (by simp; omega)))
    (field_list_response Q s z a [.X,.X] [] (by simp; omega))

private theorem field_constraints (size : 8 ≤ N) (p : Parameters)
    (row : ∀ i, p.J 0 i = 0) (col : ∀ i, p.J i 0 = 0)
    (comm : Commute (hamiltonian .periodic p N) (axisCharge N 2 (by omega))) :
    p.b = ![p.b 0, 0, 0] := by
  have : NeZero N := ⟨by omega⟩
  let Q := axisCharge N 2 (by omega)
  have localQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N 3 :=
    Chain.translationSum_mem_rangeLE _ le_rfl _
  let q : Parameters := ⟨p.J, ![p.b 0, 0, 0]⟩
  have ref : Commute (hamiltonian .periodic q N) Q :=
    axisCharge_commute_planar le_rfl (by omega) _ q _ row col rfl
  -- Subtract the planar reference, leaving just the two transverse fields.
  have probe (z : Pauli) (hz : z ≠ .I) :
      (p.b 1 : ℂ) * fieldRow Q 0 z .Y + (p.b 2 : ℂ) * fieldRow Q 0 z .Z = 0 := by
    have test (r : Parameters) (hc : Commute (hamiltonian .periodic r N) Q) :=
      maximal_window (n := 1) (by omega) r ⟨localQ, hc⟩ 0 ![.X,.X,z] (by simp) hz
    have same := add_left_cancel ((test p comm).trans (test q ref).symm)
    rw [← list_three] at same
    change (∑ a, (p.b a : ℂ) * fieldRow Q 0 z (axis a)) =
      ∑ a, (q.b a : ℂ) * fieldRow Q 0 z (axis a) at same
    simpa [Fin.sum_univ_three, q, axis, add_assoc] using same
  have y := probe .Y (by decide)
  have z := probe .Z (by decide)
  have coeff := triple (by omega : 6 ≤ N) 0
  simp [field_row (by omega : 6 ≤ N), Pauli.phase, Pauli.combine, Q, coeff,
    sub_neg_eq_add, ← two_mul, Complex.I_ne_zero] at y z
  funext i
  fin_cases i <;> simp [y, z]

/-- The planar density `ZXY - YXZ` summed around a ring is conserved exactly
for exchange in the YZ plane and field along X. No rank hypothesis is needed. -/
public theorem planar_charge_commute_iff (size : 8 ≤ N) (p : Parameters) :
    Commute (hamiltonian .periodic p N) (axisCharge N 2 (by omega)) ↔
      (∀ i, p.J 0 i = 0) ∧ (∀ i, p.J i 0 = 0) ∧ p.b = ![p.b 0, 0, 0] := by
  have : NeZero N := ⟨by omega⟩
  constructor
  · intro comm
    obtain ⟨row, col⟩ := planar_exchange_of_bounded_commutator size p
      (by rw [comm.lie_eq]; exact Submodule.zero_mem _)
    exact ⟨row, col, field_constraints size p row col comm⟩
  · rintro ⟨row, col, field⟩
    exact axisCharge_commute_planar le_rfl (by omega) _ p _ row col field

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ThreeLocalConservedQuantity
