/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffinePivotCompactification
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointTateParameter
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierAmbientCoverRestriction

/-! Absolute models of the two affine parameter spaces for the free-coordinate shift, constructed
before taking the endpoint cut. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
variable {k : Type} [Field k] [Fintype k] {m : ℕ} (D : Chart (Alg k) m)
    [NeZero (2 : Alg k)]

private def finiteTypeModel {A : Type} [CommRing A] (φ : Alg k →+* A)
    (finite : φ.FiniteType) : TauCeti.Compactification (Spec.map (CommRingCat.ofHom φ)) := by
  letI : Algebra (Alg k) A := φ.toAlgebra
  have : Algebra.FiniteType (Alg k) A := RingHom.finiteType_algebraMap.mp finite
  exact (fourierAmbientCoverModel (k := k) (K := Alg k) (0 : A)).base

@[no_expose] def absoluteChartParameterModel :
    TauCeti.Compactification (Spec.map (CommRingCat.ofHom ((chartMap D).comp MvPolynomial.C))) :=
  finiteTypeModel _ ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp (chartParameter_locallyOfFiniteType D))

@[no_expose] def absoluteFreeChartModel (f : ℕ) : TauCeti.Compactification (affineChartStructuralMap D f) := by
  unfold affineChartStructuralMap
  rw [←Spec.map_comp]
  apply finiteTypeModel (MvPolynomial.C.comp ((chartMap D).comp MvPolynomial.C))
  apply RingHom.FiniteType.comp
  · exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType (chartRing D) (Poly (chartRing D) f))
  · exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp (chartParameter_locallyOfFiniteType D)

end DimensionGrowth.EndpointOrthogonality
