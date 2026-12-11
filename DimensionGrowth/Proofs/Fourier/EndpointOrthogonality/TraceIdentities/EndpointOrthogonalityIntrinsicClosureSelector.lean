/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenMapCanonicalCut
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiMarkedInterior

/-! On an open of the reduced closure the bounded canonical selector has
a description internal to that scheme. Its base change along any open map
is the same construction on the inverse-image locus. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial Topology
namespace DimensionGrowth.EndpointOrthogonality
open Deligne BettiPhaseGraph CurveMarkedIdeal FourierConstructibleCurve EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem schemeSupportCut_pull_closed {X Y : Scheme.{0}} (g : Y ⟶ X) (hg : IsClosedEmbedding g)
    (W : Set X) (inside : W ⊆ Set.range g) (d : ℕ) :
    (schemeSupportCut W d).pull g=schemeSupportCut (g ⁻¹' W) d := by
  have cls (V : Set X) (sub : V ⊆ Set.range g) : g ⁻¹' closure V = closure (g ⁻¹' V) := by
    rw [hg.isEmbedding.closure_eq_preimage_closure_image,Set.image_preimage_eq_iff.mpr sub]
  have ext (V : Set X) (sub : V ⊆ Set.range g) : g ⁻¹ᵁ schemeSupportExterior V=schemeSupportExterior (g ⁻¹' V) := by
    apply TopologicalSpace.Opens.ext
    change g ⁻¹' (closure V)ᶜ = (closure (g ⁻¹' V))ᶜ
    rw [Set.preimage_compl,cls V sub]
  induction d generalizing W with
  | zero => rfl
  | succ d ih =>
    let B := closure W \ W
    have inB : B ⊆ Set.range g := Set.Subset.trans Set.sdiff_subset (closure_minimal inside hg.isClosed_range)
    have pb : g ⁻¹' B=closure (g ⁻¹' W) \ g ⁻¹' W := by
      dsimp only [B]
      rw [Set.preimage_sdiff,cls W inside]
    change OpenClosedCut.branch (g ⁻¹ᵁ schemeSupportExterior W) .discard
      (.branch (g ⁻¹ᵁ schemeSupportExterior B) .retain ((schemeSupportCut (W ∩ closure B) d).pull g))=_
    rw [ext W inside,ext B inB,ih _ (Set.Subset.trans Set.inter_subset_left inside),Set.preimage_inter,cls B inB,pb]
    rfl

variable {K : Type} [Field K] [IsAlgClosed K] {n b : ℕ} (S : Set (Vec K n))
    (cx : complexity S b)
local notation "Q" => fourierComponentRing S
local notation "V" => Spec (.of (Q))

/-- On any open chart of the reduced closure, every open and closed layer
is intrinsic to the constructible scheme locus, at the actual depth n+1. -/
theorem chartSupportCut_eq_scheme {X : Scheme.{0}} (π : X ⟶ (V)) [IsOpenImmersion π] :
    chartSupportCut S π = schemeSupportCut (π ⁻¹' fourierSchemeDomain S cx) (n+1) := by
  obtain ⟨t,zs,_,_,sub,_,rule⟩ := boundedZeroPatterns cx
  let W := polynomialPatternLocus t zs
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (vanishingIdeal K S)))
  have cons := polynomialPatternLocus_constructible t zs sub
  have points (x : Vec K n) : parameterPoint (aeval x) ∈ W ↔ x ∈ S := by rw [rule x]; rfl
  have contains : W ⊆ Set.range j := by
    have ran : Set.range j=closure W := by
      rw [closure_of_coordinates W cons S points]
      change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (vanishingIdeal K S)))=_
      simpa only [Ideal.mk_ker] using range_comap_of_surjective _ (Ideal.Quotient.mk (vanishingIdeal K S)) Ideal.Quotient.mk_surjective
    rw [ran];exact subset_closure
  have eq : fourierSchemeDomain S cx=j ⁻¹' W := primePattern_domain S t cx zs sub rule
  change (canonicalSupportCut K S (n+1)).pull (π ≫ j)=_
  rw [←OpenClosedCut.pull_comp,canonicalSupportCut_eq_scheme S W cons points,
    schemeSupportCut_pull_closed j (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective) W contains,schemeSupportCut_pull π π.isOpenEmbedding.isOpenMap,eq]

/-- The original chart selector commutes with an arbitrary open morphism
(in particular a finite étale cover) and with the maps of every tower. -/
def chartSelector_openMap {X Y : Scheme.{0}} (π : X ⟶ (V)) [IsOpenImmersion π]
    (g : Y ⟶ X) (opn : IsOpenMap g) (R : Type) [CommRing R] :
    chartSelector S π R ⋙ arithmeticPullback g (ModuleCat.{0} R) ≅
      arithmeticPullback g (ModuleCat.{0} R) ⋙
        (schemeSupportCut (g ⁻¹' π ⁻¹' fourierSchemeDomain S cx) (n+1)).selector R := by
  change (chartSupportCut S π).selector R ⋙ _ ≅ _
  rw [chartSupportCut_eq_scheme S cx π]
  exact (schemeSupportCut _ _).selectorBaseChange g R ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (congrArg (fun a ↦ a.selector R) (schemeSupportCut_pull g opn _ _)))

end DimensionGrowth.EndpointOrthogonality
