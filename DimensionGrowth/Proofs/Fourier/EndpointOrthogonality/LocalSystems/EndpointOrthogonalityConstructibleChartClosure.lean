/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityFreeParameterCoordinateRing
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityIntrinsicClosureSelector
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiMarkedInterior

/-! The closed immersion of the reduced closure of a constructible mask in
an affine chart containing its coordinate points. The chart may have
nilpotents and components disjoint from the mask. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth.EndpointOrthogonality
open Deligne BettiPhaseGraph CurveMarkedIdeal FourierConstructibleCurve
variable {K : Type} [Field K] {m : ℕ} (D : Chart K m) (S : Set (Vec K m))
    (den : D.inequations = []) (inside : S ⊆ D.carrier)
local notation "q₀" => Ideal.Quotient.mk (vanishingIdeal K S)
local notation "sp" a:arg => Spec.map (CommRingCat.ofHom a)

/-- The quotient map imposing all polynomials vanishing on the mask. -/
def constructibleChartClosureMap : chartRing D →+* fourierComponentRing S :=
  chartLift D (q₀) (fun p hp ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
    (fun z hz ↦ (inside hz).1 p hp)) (by rw [den,List.prod_nil,map_one]; exact isUnit_one)

local notation "q" => constructibleChartClosureMap D S den inside

theorem constructibleChartClosureMap_poly (p : Poly K m) : (q) (chartMap D p) = (q₀) p :=
  chartLift_chartMap ..

theorem constructibleChartClosureMap_surjective : Function.Surjective (q) := by
  intro b
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨chartMap D p,constructibleChartClosureMap_poly D S den inside p⟩

include den in
theorem chartMap_surjective_of_noDen : Function.Surjective (chartMap D) := by
  let A := Poly K m ⧸ chartEquations D
  let x : A := Ideal.Quotient.mk _ D.inequations.prod
  have unit : IsUnit x := by dsimp only [x]; rw [den,List.prod_nil,map_one]; exact isUnit_one
  let e := IsLocalization.atUnits A (Submonoid.powers x) (S := chartRing D) (Submonoid.powers_le.mpr unit)
  exact e.surjective.comp Ideal.Quotient.mk_surjective

include inside den in
/-- The chart's pulled-back canonical tree is supported on this closed
subscheme, including its non-closed scheme points. -/
theorem constructibleChartClosure_contains [IsAlgClosed K] (cx : ∃ b, complexity S b) :
    ((canonicalSupportCut K S (m+1)).pull (sp (chartMap D))).support ⊆ Set.range (sp (q)).base := by
  obtain ⟨t,zs,_,_,sub,_,rule⟩ := boundedZeroPatterns cx.choose_spec
  let W := polynomialPatternLocus t zs
  have cons := polynomialPatternLocus_constructible t zs sub
  have points (x : Vec K m) : parameterPoint (aeval x) ∈ W ↔ x ∈ S := by rw [rule x]; rfl
  have range : Set.range (sp (q₀)).base=closure W := by
    rw [closure_of_coordinates W cons S points]
    change Set.range (PrimeSpectrum.comap (q₀))=_
    simpa only [Ideal.mk_ker] using range_comap_of_surjective _ (q₀) Ideal.Quotient.mk_surjective
  have comp : (sp (q)) ≫ (sp (chartMap D)) = sp (q₀) := by
    rw [←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (constructibleChartClosureMap_poly D S den inside)))
  rw [OpenClosedCut.support_pull,canonicalSupportCut_eq S cx W cons points]
  intro z hz
  obtain ⟨w,hw⟩ := (range.symm ▸ (subset_closure hz) : (sp (chartMap D)) z ∈ Set.range (sp (q₀)).base)
  refine ⟨w,(PrimeSpectrum.comap_injective_of_surjective _ (chartMap_surjective_of_noDen D den)) ?_⟩
  exact (congrArg (fun g : Spec (.of (fourierComponentRing S)) ⟶ _ ↦ g w) comp).trans hw

end DimensionGrowth.EndpointOrthogonality
