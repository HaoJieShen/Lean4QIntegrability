import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => let X := Spin.sx 2; let Y := Spin.sy 2; let Z := Spin.sz 2; let T : Fin 8 → Spin.Mat 2 := ![X, Y, Z, X^2 - Y^2, (3 : ℂ) • (Z^2) - (2 : ℂ) • (1 : Spin.Mat 2), X*Y + Y*X, Y*Z + Z*Y, Z*X + X*Z]; let V : Spin.Mat 2 := ∑ a : Fin 8, (p.v a : ℂ) • T a; (∀ i j : Fin 8, p.K i j = p.K j i) ∧ (∀ i j : Fin 8, (3 ≤ i.val ∨ 3 ≤ j.val) → p.K i j = 0) ∧ ∃ (n : Fin 3 → ℝ) (c : ℝ), (∑ i : Fin 3, (n i)^2) = 1 ∧ c ≠ 0 ∧ (∀ i j : Fin 3, p.K (i.castLE (by decide : 3 ≤ 8)) (j.castLE (by decide : 3 ≤ 8)) = c * n i * n j) ∧ ∃ P : Spin.Mat 2, P.IsHermitian ∧ P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧ Commute P ((n 0 : ℂ) • X + (n 1 : ℂ) • Y + (n 2 : ℂ) • Z) ∧ Commute P V

/-- The potential that the reference spells out is the potential of the model. -/
theorem spelled_potential (p : Parameters) :
    (∑ a : Fin 8, (p.v a : ℂ) • (![Spin.sx 2, Spin.sy 2, Spin.sz 2, Spin.sx 2 ^ 2 - Spin.sy 2 ^ 2,
      (3 : ℂ) • (Spin.sz 2 ^ 2) - (2 : ℂ) • (1 : Spin.Mat 2),
      Spin.sx 2 * Spin.sy 2 + Spin.sy 2 * Spin.sx 2,
      Spin.sy 2 * Spin.sz 2 + Spin.sz 2 * Spin.sy 2,
      Spin.sz 2 * Spin.sx 2 + Spin.sx 2 * Spin.sz 2] : Fin 8 → Spin.Mat 2) a) = potential p := by
  rw [potential, Fin.sum_univ_eight, Fin.sum_univ_eight, quadrupole_xx_yy, quadrupole_zz,
    quadrupole_xy]
  simp [generator]

/-- An axis without quadrupole components combines the three dipoles. -/
theorem axis_of_dipole (n : Fin 8 → ℝ) (hn : ∀ a : Fin 8, 3 ≤ a.val → n a = 0) :
    axis n = (n 0 : ℂ) • Spin.sx 2 + (n 1 : ℂ) • Spin.sy 2 + (n 2 : ℂ) • Spin.sz 2 := by
  have h3 := hn 3 (by decide)
  have h4 := hn 4 (by decide)
  have h5 := hn 5 (by decide)
  have h6 := hn 6 (by decide)
  have h7 := hn 7 (by decide)
  simp [axis, Fin.sum_univ_eight, h3, h4, h5, h6, h7, generator]

theorem equivalent (p : Parameters) : rankOneCommonProjector p ↔ reference p := by
  have h38 : 3 ≤ 8 := by decide
  have c0 : Fin.castLE h38 (0 : Fin 3) = 0 := rfl
  have c1 : Fin.castLE h38 (1 : Fin 3) = 1 := rfl
  have c2 : Fin.castLE h38 (2 : Fin 3) = 2 := rfl
  have cmk : ∀ (a : Fin 8) (ha : a.val < 3), Fin.castLE h38 (⟨a.val, ha⟩ : Fin 3) = a :=
    fun a ha => Fin.ext rfl
  simp only [reference]
  rw [spelled_potential]
  constructor
  · rintro ⟨c, n, hc, hn, hsum, hK, P, hP, hPP, hP0, hP1, hax, hpot⟩
    refine ⟨fun a b => by rw [hK, hK]; ring, fun a b hab => ?_,
      fun i => n (i.castLE h38), c, ?_, hc, fun i j => hK _ _, P, hP, hPP, hP0, hP1, ?_, hpot⟩
    · rcases hab with h | h
      · rw [hK, hn a h]; ring
      · rw [hK, hn b h]; ring
    · rw [← hsum, Fin.sum_univ_eight, Fin.sum_univ_three]
      beta_reduce
      rw [c0, c1, c2, hn 3 (by decide), hn 4 (by decide), hn 5 (by decide), hn 6 (by decide),
        hn 7 (by decide)]
      ring
    · rw [axis_of_dipole n hn] at hax
      simpa [c0, c1, c2] using hax
  · rintro ⟨hsym, hzero, n, c, hsum, hc, hK, P, hP, hPP, hP0, hP1, hax, hpot⟩
    let m : Fin 8 → ℝ := fun a => if h : a.val < 3 then n ⟨a.val, h⟩ else 0
    have hm : ∀ a : Fin 8, 3 ≤ a.val → m a = 0 := fun a h => dite_eq_right (by omega)
    have hm' : ∀ (a : Fin 8) (ha : a.val < 3), m a = n ⟨a.val, ha⟩ :=
      fun a ha => dite_eq_left ha
    refine ⟨c, m, hc, hm, ?_, fun a b => ?_, P, hP, hPP, hP0, hP1, ?_, hpot⟩
    · rw [← hsum, Fin.sum_univ_eight, Fin.sum_univ_three, hm 3 (by decide), hm 4 (by decide),
        hm 5 (by decide), hm 6 (by decide), hm 7 (by decide), hm' 0 (by decide),
        hm' 1 (by decide), hm' 2 (by decide)]
      norm_num
    · by_cases ha : a.val < 3
      · by_cases hb : b.val < 3
        · have := hK ⟨a.val, ha⟩ ⟨b.val, hb⟩
          rw [cmk a ha, cmk b hb] at this
          rw [hm' a ha, hm' b hb]
          exact this
        · rw [hzero a b (Or.inr (by omega)), hm b (by omega)]; ring
      · rw [hzero a b (Or.inl (by omega)), hm a (by omega)]; ring
    · rw [axis_of_dipole m hm, hm' 0 (by decide), hm' 1 (by decide), hm' 2 (by decide)]
      exact hax

end ReviewChecks
