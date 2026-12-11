/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilGroundModel
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularGroundSpace

/-! The six-variable specializations used by the six-variable regular-pencil count. -/

public noncomputable section
open Module Matrix MvPolynomial
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k]

/-- The descended pencil has the same rank at every geometric normal
direction after an invertible binary change, and a regular ground member. -/
theorem groundPencil [Fintype k] {F : Poly k 8} (char : 6<ringChar k) (hom : F.IsHomogeneous 3)
    (P : Pencil (Alg k) 6) (model : P.hasModel (geometric F)) (minimum : P.minRank 3) (reg : P.regular) :
    ∃ Q : Pencil k 6,Q.hasModel F ∧ Q.regular ∧ Q.minRank 3 ∧
      ∃ r : Vec (Alg k) 2 ≃ₗ[Alg k] Vec (Alg k) 2, ∀ t,(geometricMember Q t).rank=(P.matrix (r t)).rank :=
  RegularPencil.groundPencil (by decide) char hom P model minimum reg

/-- Lift the residue-field model from its eight effective variables to
the original coordinates at the same prime. -/
theorem residueModel [Fintype k] {n : ℕ} {F : Poly k n} (char : 6<ringChar k) (geo : geoForm 3 F)
    (branch : pencilCase F 6 Pencil.regular) :
    ∃ Q : Pencil k 6,Q.hasModel F ∧ Q.regular ∧ Q.minRank 3 ∧ ∀ t,t≠0 → 3≤(geometricMember Q t).rank :=
  RegularPencil.residueModel (by decide) char geo branch

end DimensionGrowth.SixRegular
