/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Finite covers of a dense open that sit inside a smooth proper model over an affine base. -/

public section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Fourier

/-- A nonempty open of the original scheme has a finite surjective cover that is
open in a proper model over the same affine base, smooth of bounded dimension
when viewed over the ground field. -/
@[expose] def HasSmoothProperFiniteModel (k : Type) [Field k] {A : Type} [CommRing A]
    (p : Spec (.of A) ⟶ Spec (.of k)) {S : Scheme.{0}} (f : S ⟶ Spec (.of A)) (cap : ℕ) : Prop :=
  ∃ (U T X : Scheme.{0}) (s : U ⟶ S) (v : T ⟶ U) (t : T ⟶ X) (π : X ⟶ Spec (.of A)),
    IsOpenImmersion s ∧ Nonempty U ∧ IsFinite v ∧ Surjective v ∧ IsOpenImmersion t ∧
    IsProper π ∧ IsIntegral X ∧ v ≫ s ≫ f = t ≫ π ∧
    ∃ n, n ≤ cap ∧ SmoothOfRelativeDimension n (π ≫ p)

end DimensionGrowth.Fourier
