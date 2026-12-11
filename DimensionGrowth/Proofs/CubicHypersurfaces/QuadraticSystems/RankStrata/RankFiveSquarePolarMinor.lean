/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.GeometricFlagBorderHeight

/-! The fifth minor of the five plane quadrics annihilating a square.
The first two rows of a ternary frame span the smaller normal space. -/
@[expose] public noncomputable section
open Matrix
namespace DimensionGrowth.RankFiveSquarePolar
variable {R : Type*} [CommRing R]

/-- Bilinear coefficient rows of the five forms `a²,ab,b²,az,bz`.
Mixed rows are symmetrized so that a mixed basis coefficient is one. -/
def quadrics {ι : Type*} (a b z : ι → R) (i j : ι) : Fin 5 → R :=
  ![a i*a j, a i*b j+b i*a j, b i*b j, a i*z j+z i*a j, b i*z j+z i*b j]

/-- The coefficients on `ii,ij,jj,ik,jk` form a square matrix. -/
def nestedMinorMatrix {ι : Type*} (a b z : ι → R) (i j k : ι) : Matrix (Fin 5) (Fin 5) R :=
  (Matrix.of ![quadrics a b z i i,quadrics a b z i j,quadrics a b z j j,
    quadrics a b z i k,quadrics a b z j k]).transpose

def twoMinor {ι : Type*} (a b : ι → R) (i j : ι) := a i*b j-a j*b i

def threeMinor {ι : Type*} (a b z : ι → R) (i j k : ι) :=
  twoMinor a b i j*z k - twoMinor a b i k*z j + twoMinor a b j k*z i

set_option maxHeartbeats 1600000 in
/-- The fifth minor factors as the square of a ternary Plücker coordinate
times the square of the binary coordinate on the nested pair. This holds
also on non-pivot charts and over rings of positive characteristic. -/
theorem nestedMinor_det {ι : Type*} (a b z : ι → R) (i j k : ι) :
    (nestedMinorMatrix a b z i j k).det = (threeMinor a b z i j k * twoMinor a b i j)^2 := by
  rw [nestedMinorMatrix, Matrix.det_transpose]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Matrix.submatrix_apply, Fin.succAbove, quadrics, threeMinor, twoMinor]
  ring

/-- Exchange of a binary and a ternary Plücker coordinate. For a maximal
binary minor it guarantees a compatible ternary minor at every place. -/
theorem exchange {ι : Type*} (a b z : ι → R) (i j r s t : ι) :
    twoMinor a b i j * threeMinor a b z r s t =
    twoMinor a b r s * threeMinor a b z i j t - twoMinor a b r t * threeMinor a b z i j s +
      twoMinor a b s t * threeMinor a b z i j r := by
  unfold twoMinor threeMinor
  simp only [twoMinor]
  ring

end DimensionGrowth.RankFiveSquarePolar
