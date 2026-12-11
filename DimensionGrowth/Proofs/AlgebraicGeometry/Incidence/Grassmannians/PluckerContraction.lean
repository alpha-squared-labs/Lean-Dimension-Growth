/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Arithmetic
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Intersecting a line of projective three-space with a plane using its six Plücker coordinates. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The linear map on Plücker coordinates giving the intersection vector
m(v)w - m(w)v of a line and the plane with covector y. -/
def pluckerContraction (y : Vec k 4) : Matrix (Fin 4) (Fin 6) k :=
  !![-y 1, -y 2, -y 3, 0, 0, 0;
      y 0, 0, 0, -y 2, -y 3, 0;
      0, y 0, 0, y 1, 0, -y 3;
      0, 0, y 0, 0, y 1, y 2]

theorem pluckerContraction_value (y v w : Vec k 4) :
    (pluckerContraction y).mulVec (pluckerSix v w) = dot y v • w - dot y w • v := by
  ext i
  fin_cases i <;> simp [pluckerContraction, mulVec, dotProduct, pluckerSix, dot, Fin.sum_univ_succ] <;> ring

end DimensionGrowth
