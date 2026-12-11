/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityFreeChartCompactification
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Noetherian

/-! A proper model for an open in any closed affine variety. Take its
scheme-theoretic closure in the product of compactified coordinate lines. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {n : ℕ} (I : Ideal (Poly K n))
    (W : (Spec (.of (Poly K n ⧸ I))).Opens)

/-- This choice supplies a compactification even for reducible constructible
curves with only finitely many points on some of their components. -/
def fourierConstructibleCompactification :
    TauCeti.Compactification (W.ι ≫ Spec.algebraMap K (Poly K n ⧸ I)) := by
  let N := EndpointOrthogonality.polynomialSpaceCompactification K n
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let f := W.ι ≫ i ≫ N.j
  have : NoetherianSpace W.toScheme := W.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact f := inferInstance
  refine TauCeti.Compactification.ofHom f.toImage (f.imageι ≫ N.p) ?_
  rw [← Category.assoc,Scheme.Hom.toImage_imageι]
  dsimp only [f]
  rw [Category.assoc,Category.assoc,N.obj.ι_π,← Spec.map_comp]
  rfl

end DimensionGrowth
