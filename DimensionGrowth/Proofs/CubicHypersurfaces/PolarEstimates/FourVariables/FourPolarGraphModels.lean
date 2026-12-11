/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCommonCritical

/-! Conditions at infinity and on the projective model shared by the
simultaneous graph restrictions in the polar pencil estimates in singular codimension four. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

def fourPolarGraphInfinity {k : Type} [Field k] {m : ℕ} (isolated : Bool) (Q F : Poly k m) : Prop :=
  if isolated then dimAtMost (singularCI ![Q,F]) 1 else singularCI ![Q,F]⊆{0}

def fourPolarGraphProjectiveCondition {k : Type} [Field k] {m : ℕ} (isolated : Bool) (Q F : Poly k (m+1)) : Prop :=
  if isolated then dimAtMost (singularCI ![Q,F]) 1 ∧ fourPolarCommonCritical Q F⊆{0}
  else dimAtMost (singularCI ![Q,F]) 0

/-- Projective data in the given affine coordinates, with agreement on the original residue field. -/
def fourPolarGraphProjectiveModel {k : Type} [Field k] {m : ℕ} (isolated : Bool) (S : Set (Vec k m)) : Prop :=
  ∃ Q F : Poly k (m+1), Q.IsHomogeneous 2 ∧ F.IsHomogeneous 3 ∧
    fourPolarGraphProjectiveCondition isolated (geometric Q) (geometric F) ∧
    ∀ x, (eval (Fin.snoc x 1) Q=0 ∧ eval (Fin.snoc x 1) F=0) ↔ x∈S

abbrev fourPolarFiveInfinity {k : Type} [Field k] (isolated : Bool) (Q F : Poly k 5) :=
  fourPolarGraphInfinity isolated Q F

abbrev fourPolarFiveProjectiveCondition {k : Type} [Field k] (isolated : Bool) (Q F : Poly k 6) :=
  fourPolarGraphProjectiveCondition isolated Q F

abbrev fourPolarFiveProjectiveModel {k : Type} [Field k] (isolated : Bool) (S : Set (Vec k 5)) :=
  fourPolarGraphProjectiveModel isolated S

end DimensionGrowth
