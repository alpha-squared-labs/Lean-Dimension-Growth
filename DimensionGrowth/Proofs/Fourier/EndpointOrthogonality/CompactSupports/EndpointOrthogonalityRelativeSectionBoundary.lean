/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityRelativeHigherArrow
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedThickeningBaseChange

/-! The residual boundary of a relative compactification that is a section of
the proper projection. The boundary map of ordinary direct images is split
surjective for every module sheaf pulled back from the parameter. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {B X U Z : Scheme.{0}} (p : X ⟶ B) (j : U ⟶ X) [IsOpenImmersion j]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsIso (i ≫ p)]
  (cover : ∀ x : X, x ∉ Set.range i → x ∈ Set.range j)
  (disjoint : ∀ z : Z, i z ∉ Set.range j)
  {Λ : Type} [CommRing Λ] (G : Sheaf B.smallEtaleTopology (ModuleCat.{0} Λ))
local notation "M" => ModuleCat.{0} Λ
local notation "pb" u:arg => arithmeticPullback u M
local notation "F" => (pb p).obj G
local notation "q" => (openLocalization j (F)).g
local notation "Q" => (openLocalization j (F)).X₃

include cover disjoint in
/-- Any base sheaf extends its sections across the open to the boundary
section. This is a splitting of the actual boundary direct-image map. -/
theorem sectionBoundary_push_split : IsSplitEpi ((push p Λ).map (q)) := by
  have hq : IsIso ((pb i).map (q)) := by
    apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' Z).jointlyReflectIsomorphisms M).isIso_iff _).mpr
    rintro ⟨_,⟨z⟩⟩
    let a := arithmeticPullbackStalk i M (geometricPoint z)
    have h := openLocalization_boundary_isIso j (geometricPoint z ≫ i) (F)
      (by simpa [Scheme.Hom.comp_apply] using disjoint z)
    exact (MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso a).app (Arrow.mk (q))) |>.mpr h
  have unit := closedSupport_unitIso i (Q) (fun x hx ↦
    openLocalization_zero_on_open j (geometricPoint x) (F) (by simpa using cover x hx))
  let adj := smallEtaleModuleAdjunction p Λ
  let b := smallEtaleModuleAdjunction i Λ
  let L := pb p ⋙ pb i
  have : (pb (i ≫ p)).Full := (closedThickeningSheafEquivalence (i ≫ p) Λ).fullyFaithfulFunctor.full
  have : L.Full := Functor.Full.of_iso (arithmeticPullbackComp M i p)
  let c := adj.counit.app (Q)
  let u := L.preimage ((pb i).map c ≫ inv ((pb i).map (q)))
  have lift : (pb p).map u ≫ (q) = c := by
    have pulled : (pb i).map ((pb p).map u ≫ (q)) = (pb i).map c := by
      rw [Functor.map_comp]
      change L.map (L.preimage _) ≫ _ = _
      rw [Functor.map_preimage, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    apply (cancel_mono (b.unit.app (Q))).mp
    exact (b.unit.naturality ((pb p).map u ≫ (q))).trans
      ((congrArg (fun f ↦ b.unit.app _ ≫ (push i Λ).map f) pulled).trans (b.unit.naturality c).symm)
  refine ⟨⟨adj.homEquiv _ _ ((pb p).map u),?_⟩⟩
  rw [← adj.homEquiv_naturality_right, lift]
  exact (adj.homEquiv _ _).eq_symm_apply.mp (adj.homEquiv_symm_id _).symm

attribute [local instance] HasDerivedCategory.standard

include cover disjoint in
/-- The canonical map from relative compact support to ordinary relative
cohomology is invertible already in degree one when the boundary is a section. -/
theorem sectionBoundary_first_isIso :
    IsIso (((push p Λ).rightDerived 1).map (openLocalization j (F)).f) := by
  let P := push p Λ
  let L := openLocalization j (F)
  let D := P.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let T := D.mapTriangle.obj (boundedLocalizationTriangle (openLocalization_shortExact j (F)))
  have mem := D.map_distinguished _ (boundedLocalizationTriangle_distinguished (openLocalization_shortExact j (F)))
  have := sectionBoundary_push_split p j i cover disjoint G
  have raw : Epi ((P.rightDerived 0).map L.g) := by
    rw [← NatIso.naturality_2 P.rightDerivedZeroIsoSelf L.g]
    infer_instance
  have ep : Epi ((DerivedCategory.homologyFunctor _ 0).map T.mor₂) :=
    ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff (boundedRightDerivedArrow P L.g 0)).mpr raw
  have hz := (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T mem 0 1 rfl).mp ep
  have := (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T mem 0 1 rfl).mpr hz
  have ac : IsZero ((DerivedCategory.homologyFunctor _ 1).obj T.obj₃) :=
    (finiteBoundary_relativeAcyclic p j i cover (F) 0).of_iso (Deligne.boundedRightDerivedIso P (Q) 1)
  have := (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T mem 1).mpr (ac.eq_of_tgt _ _)
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (boundedRightDerivedArrow P L.f 1)).mp
    (isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor _ 1).map T.mor₁))

include cover disjoint in
/-- Degree-one comparison for the arithmetic pullback of the base sheaf,
in the form used on the original open interior. -/
@[no_expose] def sectionBoundary_relativeCompactFirst :
    ((push p Λ).rightDerived 1).obj ((extensionByZero j Λ).obj ((pb j).obj (F))) ≅
      ((push p Λ).rightDerived 1).obj (F) := by
  have := sectionBoundary_first_isIso p j i cover disjoint G
  exact ((push p Λ).rightDerived 1).mapIso ((extensionByZero j Λ).mapIso
    ((arithmeticPullbackOpenRestriction M j).app (F))) ≪≫
    asIso (((push p Λ).rightDerived 1).map (openLocalization j (F)).f)

end DimensionGrowth.EndpointOrthogonality
