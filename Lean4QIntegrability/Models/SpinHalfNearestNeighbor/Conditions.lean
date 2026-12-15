module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor

/-- The full parameter space. -/
def all (_ : Parameters) : Prop := True

def symmetricExchange (p : Parameters) : Prop := p.J.IsSymm
def nonsymmetricExchange (p : Parameters) : Prop := ¬ symmetricExchange p

def freeSpins (p : Parameters) : Prop := p.J = 0

/-- At rank one the image of J is the exchange axis. -/
def fieldInImage (p : Parameters) : Prop := ∃ v, p.J.mulVec v = p.b

/-- Euclidean orthogonality to every vector in the image of J. -/
def fieldPerpImage (p : Parameters) : Prop := ∀ v, dotProduct (p.J.mulVec v) p.b = 0

def isingLongitudinal (p : Parameters) : Prop :=
  symmetricExchange p ∧ p.J.rank = 1 ∧ fieldInImage p

def isingTransverse (p : Parameters) : Prop :=
  symmetricExchange p ∧ p.J.rank = 1 ∧ fieldPerpImage p ∧ p.b ≠ 0

def isingMixed (p : Parameters) : Prop :=
  symmetricExchange p ∧ p.J.rank = 1 ∧ ¬ fieldInImage p ∧ ¬ fieldPerpImage p

def xyNormalField (p : Parameters) : Prop :=
  symmetricExchange p ∧ p.J.rank = 2 ∧ p.J.mulVec p.b = 0

def xyInPlaneComponent (p : Parameters) : Prop :=
  symmetricExchange p ∧ p.J.rank = 2 ∧ p.J.mulVec p.b ≠ 0

/-- Count distinct real roots of the characteristic polynomial, retaining their signs. -/
noncomputable def distinctEigenvalues (p : Parameters) : ℕ :=
  p.J.charpoly.roots.toFinset.card

/-- In the symmetric two-eigenvalue case this tests membership in the simple eigenvalue's
line. The eigenvector equation also admits the zero field. -/
def fieldOnSimpleAxis (p : Parameters) : Prop :=
  ∃ μ : ℝ, p.J.charpoly.rootMultiplicity μ = 1 ∧ p.J.mulVec p.b = μ • p.b

def xxx (p : Parameters) : Prop :=
  symmetricExchange p ∧ p.J.rank = 3 ∧ distinctEigenvalues p = 1

def xxzAxialField (p : Parameters) : Prop :=
  symmetricExchange p ∧ p.J.rank = 3 ∧ distinctEigenvalues p = 2 ∧ fieldOnSimpleAxis p

def xxzOffAxisField (p : Parameters) : Prop :=
  symmetricExchange p ∧ p.J.rank = 3 ∧ distinctEigenvalues p = 2 ∧ ¬ fieldOnSimpleAxis p

def xyzZeroField (p : Parameters) : Prop :=
  symmetricExchange p ∧ p.J.rank = 3 ∧ distinctEigenvalues p = 3 ∧ p.b = 0

def xyzNonzeroField (p : Parameters) : Prop :=
  symmetricExchange p ∧ p.J.rank = 3 ∧ distinctEigenvalues p = 3 ∧ p.b ≠ 0

def chiralFullRankAxial (p : Parameters) : Prop :=
  nonsymmetricExchange p ∧ p.J.det ≠ 0 ∧
    p.J * p.J.transpose = p.J.transpose * p.J ∧
    (p.J - p.J.transpose).mulVec p.b = 0

def chiralFullRankNonaxial (p : Parameters) : Prop :=
  nonsymmetricExchange p ∧ p.J.det ≠ 0 ∧
    (p.J * p.J.transpose ≠ p.J.transpose * p.J ∨
      (p.J - p.J.transpose).mulVec p.b ≠ 0)

def chiralPlanarNormalField (p : Parameters) : Prop :=
  nonsymmetricExchange p ∧
    ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ p.J.mulVec n = 0 ∧ p.J.transpose.mulVec n = 0 ∧
      ∃ t : ℝ, p.b = t • n

def rankTwoDifferentKernels (p : Parameters) : Prop :=
  p.J.rank = 2 ∧ ¬ (∀ v : Fin 3 → ℝ, p.J.mulVec v = 0 ↔ p.J.transpose.mulVec v = 0)

/-- The field has nonzero projection on the span of the two rank-one directions. -/
def chiralRankOneInPlaneField (p : Parameters) : Prop :=
  nonsymmetricExchange p ∧ p.J.rank = 1 ∧
    (p.J.mulVec p.b ≠ 0 ∨ p.J.transpose.mulVec p.b ≠ 0)

/-- At rank two the common null line is the normal to the exchange plane. -/
def chiralRankTwoInPlaneField (p : Parameters) : Prop :=
  nonsymmetricExchange p ∧ p.J.rank = 2 ∧
    (∀ v, p.J.mulVec v = 0 ↔ p.J.transpose.mulVec v = 0) ∧ p.J.mulVec p.b ≠ 0

end Lean4QIntegrability.SpinHalfNearestNeighbor
