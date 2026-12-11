/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityChartClosedEquations
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityChartOpenInequation
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointRelativeSupport
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Polynomial.Basic

/-! Scheme-theoretic pivot strata in the entire affine space of free
coordinates over a parameter chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {m : ℕ} (D : Chart K m) (f : ℕ)

abbrev affineFreeChart := Spec (.of (Poly (chartRing D) f))

def affinePivotOpen (p : Poly K m) : (affineFreeChart D f).Opens :=
  PrimeSpectrum.basicOpen (MvPolynomial.C (chartMap D p) : Poly (chartRing D) f)

abbrev affineClosedPivot (L : List (Poly K m)) : affineFreeChart (chartAppendEquations D L) f ⟶ affineFreeChart D f :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.map (chartClosedMap D L)))

instance (L : List (Poly K m)) : IsClosedImmersion (affineClosedPivot D f L) :=
  IsClosedImmersion.spec_of_surjective _ (MvPolynomial.map_surjective _ (chartClosedMap_surjective D L))

/-- The whole simultaneous zero locus, at all scheme points and over arbitrary
residue fields, with the free coordinates left unrestricted. -/
theorem affineClosedPivot_locus (L : List (Poly K m)) (v : affineFreeChart D f) :
    v ∈ Set.range (affineClosedPivot D f L) ↔ ∀ p ∈ L, v ∉ affinePivotOpen D f p := by
  let g := MvPolynomial.map (σ := Fin f) (chartClosedMap D L)
  change v ∈ Set.range (PrimeSpectrum.comap g) ↔ _
  rw [range_comap_of_surjective _ g (MvPolynomial.map_surjective _ (chartClosedMap_surjective D L)),PrimeSpectrum.mem_zeroLocus]
  change RingHom.ker g ≤ v.asIdeal ↔ _
  rw [MvPolynomial.ker_map,chartClosedMap_ker,Ideal.map_le_iff_le_comap]
  change Ideal.span _ ≤ _ ↔ _
  rw [Ideal.span_le]
  constructor
  · intro incl p hp belongs
    exact belongs (incl ⟨p,hp,rfl⟩)
  · rintro prior _ ⟨p,hp,rfl⟩
    exact Classical.not_not.mp (prior p hp)

abbrev affineOpenPivot (p : Poly K m) : affineFreeChart (chartPrependInequation D p) f ⟶ affineFreeChart D f :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.map (chartOpenMap D p)))

private theorem polynomialPivotLocalization (p : Poly K m) :
    letI := (chartOpenMap D p).toAlgebra
    letI := MvPolynomial.algebraMvPolynomial (σ := Fin f) (R := chartRing D) (S := chartRing (chartPrependInequation D p))
    IsLocalization.Away (MvPolynomial.C (chartMap D p) : Poly (chartRing D) f)
      (Poly (chartRing (chartPrependInequation D p)) f) := by
  let := (chartOpenMap D p).toAlgebra
  let := MvPolynomial.algebraMvPolynomial (σ := Fin f) (R := chartRing D) (S := chartRing (chartPrependInequation D p))
  let := chartOpenLocalization D p
  have loc := MvPolynomial.isLocalization (σ := Fin f) (Submonoid.powers (chartMap D p)) (chartRing (chartPrependInequation D p))
  simpa only [Submonoid.map_powers] using loc

/-- The chart obtained by inverting the next pivot is the corresponding
principal open on the whole free affine space. -/
theorem affineOpenPivot_geometry (p : Poly K m) :
    IsOpenImmersion (affineOpenPivot D f p) ∧ Set.range (affineOpenPivot D f p) = (affinePivotOpen D f p : Set _) := by
  let := (chartOpenMap D p).toAlgebra
  let := MvPolynomial.algebraMvPolynomial (σ := Fin f) (R := chartRing D) (S := chartRing (chartPrependInequation D p))
  let := polynomialPivotLocalization D f p
  let s : Poly (chartRing D) f := MvPolynomial.C (chartMap D p)
  exact ⟨IsOpenImmersion.of_isLocalization s, PrimeSpectrum.localization_away_comap_range _ s⟩

end DimensionGrowth.EndpointOrthogonality
