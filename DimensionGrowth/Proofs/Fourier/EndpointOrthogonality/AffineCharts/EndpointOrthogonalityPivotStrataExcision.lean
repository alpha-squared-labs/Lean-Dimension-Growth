/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalitySchematicPivotStratum

/-! Excision on a single compactification using only adjacent compact groups
of the actual locally closed strata of the original open scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange EtaleLinearHom EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V X : Scheme.{0}} {k : Type} [Field k] [Fintype k] {J : Type} [SmallCategory J]
local notation "Λ" => Integral k

omit [Fintype k] in
theorem orderedFixedOfPrefixes {A : Type} (image : A → X.Opens) (us : List A)
    (F : J ⥤ ModSheaf X (Λ)) (d : ℕ)
    (atPivot : ∀ before p after, us = before ++ p :: after → ∀ (b : J) (s : k) (m : ℕ),
      (m = d ∨ m = d+1) → ∀ x : moduleCohomology (openLocalization (image p).ι
        ((orderedBoundaryDiagram (before.map image) F).obj b)).X₁ m, universal k ℤ_[2] s • x = x) :
    orderedOpenFixed d (us.map image) F := by
  induction us generalizing F with
  | nil => trivial
  | cons p us ih =>
    refine ⟨atPivot [] p us rfl,ih _ ?_⟩
    intro before q after eq
    exact atPivot (p :: before) q after (congrArg (List.cons p) eq)

end DimensionGrowth.EndpointOrthogonality
