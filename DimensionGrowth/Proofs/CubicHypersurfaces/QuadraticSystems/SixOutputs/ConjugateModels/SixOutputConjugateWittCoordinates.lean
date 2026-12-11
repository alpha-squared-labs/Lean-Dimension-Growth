/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Local

/-! The hyperbolic binary plane and the twenty coordinates shared by its
split and anisotropic paired transforms. -/
@[expose] public noncomputable section
open Matrix
namespace DimensionGrowth.SixOutputConjugate
variable {k : Type} [Field k]

def packed {R : Type} (u : Vec R 16) (h w : Vec R 2) : Vec R 20 :=
  Fin.append u (Fin.append h w)

def hyperbolic (k : Type) [Field k] : Mat k 2 := !![0,1;1,0]

theorem hyperbolic_symm : (hyperbolic k).IsSymm := by ext i j;fin_cases i <;> fin_cases j <;> rfl

theorem hyperbolic_unit : IsUnit (hyperbolic k) := by
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_two];simp [hyperbolic]

def pack (p l : Vec k 3) (v d : Vec k 5) (h w : Vec k 2) : Vec k 20 :=
  packed (Fin.append (Fin.append p l) (Fin.append v d)) h w

end DimensionGrowth.SixOutputConjugate
