/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseGenericComplexWindow
public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericOpenExtension
public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseFiniteCoverFiniteness
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericRestrictionLocalization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PunctualSectionsCompactSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! The closed support in the devissage of a sheaf by a dense smooth open.
The cohomology sheaves of the cone enter only in the required finite range. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Topology
  Stacks.EtaleCohomology Stacks.DerivedFunctor
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  Functor.commShiftRightDerivedFunctorPlus Functor.isTriangulated_rightDerivedFunctorPlus
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable (k Λ : Type) [Field k] [CommRing Λ] [Finite Λ]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "A" S:arg => EtaleModules.{0,0} Λ S
local notation "H" S:arg h:arg => DerivedCategory.Plus.homologyFunctor (A S) h
local notation "Con" => IsConstructibleEtaleModule Λ

/-- In a finite cohomological window a complex supported on the closed
stratum uses only the ordinary immersion induction on that smaller stratum. -/
theorem generic_directImages_of_closedSupport {n : ℕ} (ih : GenericOrdinaryImagesBelow k Λ n)
    {U Z X Y S : Scheme.{0}} [IsIntegral S] (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (b : Y ⟶ S) [LocallyOfFiniteType b] [QuasiCompact b] (j : X ⟶ Y) [IsImmersion j] [QuasiCompact j]
    (v : U ⟶ X) [IsOpenImmersion v] (i : Z ⟶ X) [IsClosedImmersion i]
    (comp : Set.range v.base = (Set.range i.base)ᶜ) (dim : topologicalKrullDim (((i ≫ j) ≫ b).fiber (genericPoint S)) < n)
    (M : DerivedCategory.Plus (A X)) (N : ℤ) (B : S.Opens) (nb : (B : Set S).Nonempty)
    (hc : ∀ h ≤ N, (Con) ((I (j ⁻¹ᵁ (b ⁻¹ᵁ B)).ι).obj ((H X h).obj M))) (supported : ∀ h ≤ N, IsZero ((I v).obj ((H X h).obj M))) :
    ∃ W : S.Opens, (W : Set S).Nonempty ∧ ∀ q ≤ N,
      (Con) ((I (b ⁻¹ᵁ W).ι).obj ((H Y q).obj ((D j).rightDerivedFunctorPlus.obj M))) := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian Y := ⟨⟩
  obtain ⟨a,ge⟩ := M.property
  apply exists_generic_directImage_complex_window Λ b j M a N ((M.isGE_ι_obj_iff a).1 ge)
  intro h _ hn
  let F := (H X h).obj M
  let G := (I i).obj F
  have := isIso_closedPart_unit_of_isZero_inverseImage Λ v i comp F (supported h hn)
  let e := asIso ((etaleModuleInverseImageAdj Λ i).unit.app F)
  let O := j ⁻¹ᵁ (b ⁻¹ᵁ B)
  let ZO := i ⁻¹ᵁ O
  let w := i ∣_ O
  have eq : ZO.ι ≫ i = w ≫ O.ι := (morphismRestrict_ι i O).symm
  have c : (Con) ((I ZO.ι).obj G) := by
    apply (Con).prop_of_iso ((etaleModuleInverseImageCompIso Λ ZO.ι i).app F)
    rw [eq]
    exact (Con).prop_of_iso ((etaleModuleInverseImageCompIso Λ w O.ι).app F).symm
      (isConstructibleEtaleModule_etaleModuleInverseImage Λ w _ (hc h hn))
  obtain ⟨W,ne,good⟩ := genericOrdinaryImages_of_constructible_on_baseOpen Λ k ih s b (i ≫ j) dim G B nb c
  refine ⟨W,ne,fun q ↦ (Con).prop_of_iso ((I (b ⁻¹ᵁ W).ι).mapIso
    (finitePrefix_rightDerivedDirectImageIso Λ i j G q ≪≫ ((D j).rightDerived q).mapIso e.symm)) (good q)⟩

private theorem constructible_single_cohomology {X : Scheme.{0}} [IsNoetherian X] (F : A X) (c : (Con) F)
    (d : ℤ) : (Con) ((H X d).obj ((DerivedCategory.Plus.singleFunctor (A X) 0).obj F)) := by
  have : (IsConstructibleEtaleModule (X := X) Λ).IsSerreClass := constructibleSerre Λ X
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · exact (Con).prop_of_isZero (DerivedCategory.Plus.isZero_homology_of_isGE _ 0 d hd)
  · exact (Con).prop_of_iso ((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := (A X)) 0).app F).symm c
  · exact (Con).prop_of_isZero (DerivedCategory.Plus.isZero_homology_of_isLE _ 0 d hd)

private theorem restrict_constructible_to_open {Y : Scheme.{0}} (F : A Y) {O W : Y.Opens} (le : W ≤ O)
    (c : (Con) ((I O.ι).obj F)) : (Con) ((I W.ι).obj F) := by
  let u := Y.homOfLE le
  have g := (Con).prop_of_iso ((etaleModuleInverseImageCompIso Λ u O.ι).app F).symm
    (isConstructibleEtaleModule_etaleModuleInverseImage Λ u _ c)
  simpa only [u, Scheme.homOfLE_ι] using g

/-- The dense-open step in a finite window: the direct image from the open
into the source is constructible below `N`, its composite has generic ordinary
images, and the closed complement has smaller generic dimension. -/
theorem genericOrdinaryImages_openClosed_window {n : ℕ} (ih : GenericOrdinaryImagesBelow k Λ n)
    {U Z X Y S : Scheme.{0}} [IsIntegral S] (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (b : Y ⟶ S) [LocallyOfFiniteType b] [QuasiCompact b] (j : X ⟶ Y) [IsImmersion j] [QuasiCompact j]
    (v : U ⟶ X) [IsOpenImmersion v] (i : Z ⟶ X) [IsClosedImmersion i]
    (comp : Set.range v.base = (Set.range i.base)ᶜ) (dim : topologicalKrullDim (((i ≫ j) ≫ b).fiber (genericPoint S)) < n)
    (F : A X) (hc : (Con) F) (N : ℕ) (B : S.Opens) (nb : (B : Set S).Nonempty)
    (openImages : ∀ q : ℕ, q < N → (Con) ((I (j ⁻¹ᵁ (b ⁻¹ᵁ B)).ι).obj (((D v).rightDerived q).obj ((I v).obj F))))
    (both : HasGenericOrdinaryImages Λ b (v ≫ j) ((I v).obj F)) :
    ∃ W : S.Opens, (W : Set S).Nonempty ∧ ∀ q : ℕ, q ≤ N →
      (Con) ((I (b ⁻¹ᵁ W).ι).obj (((D j).rightDerived q).obj F)) := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace b
  have : IsNoetherian Y := ⟨⟩
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian j
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace j
  have : IsNoetherian X := ⟨⟩
  have : (IsConstructibleEtaleModule (X := X) Λ).IsSerreClass := constructibleSerre Λ X
  let res := etaleModuleRestriction.{0,0} Λ v
  let L := res.rightDerivedFunctorPlus
  let R := (D v).rightDerivedFunctorPlus
  let adj := (etaleModuleRestrictionDirectImageAdj.{0,0} Λ v).rightDerivedFunctorPlus
  let K := (DerivedCategory.Plus.singleFunctor (A X) 0).obj F
  let V₀ := (DerivedCategory.Plus.singleFunctor (A U) 0).obj ((I v).obj F)
  let cmp : L.obj K ≅ V₀ := ((exactSingleFunctorRightDerivedPlusIso res 0).app F).symm ≪≫
    (DerivedCategory.Plus.singleFunctor (A U) 0).mapIso ((etaleModuleInverseImageRestrictionIso Λ v).app F).symm
  let unit := adj.unit.app K
  obtain ⟨M,g,d,dist⟩ := distinguished_cocone_triangle unit
  let T := Triangle.mk unit g d
  let E := DerivedCategory.Plus.ι.mapTriangle.obj T
  have et := DerivedCategory.Plus.ι.map_distinguished T dist
  have : IsIso adj.counit := BettiPhaseGraph.GenericFlag.openDerivedCounit Λ v
  have iso : IsIso (L.map unit) := by
    have : IsIso (L.map unit ≫ adj.counit.app (L.obj K)) := by
      rw [show L.map unit ≫ adj.counit.app (L.obj K) = 𝟙 _ from adj.left_triangle_components K]
      infer_instance
    exact (isIso_comp_right_iff _ _).1 this
  have zL : IsZero (L.obj M) := (Triangle.isZero₃_iff_isIso₁ (L.mapTriangle.obj T) (L.map_distinguished T dist)).2 iso
  have closedSupport (h : ℤ) : IsZero ((I v).obj ((H X h).obj M)) := by
    let e := (H U h).mapIso (res.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus.app M) ≪≫ (derivedHomologyIso res h).app M.obj
    exact ((H U h).map_isZero zL).of_iso (((etaleModuleInverseImageRestrictionIso Λ v).app _) ≪≫ e.symm)
  have : V₀.IsGE 0 := inferInstanceAs (((DerivedCategory.Plus.singleFunctor (A U) 0).obj _).IsGE 0)
  have : (R.obj V₀).IsGE 0 := (D v).isGE_rightDerivedFunctorPlus_obj V₀ 0
  let B₀ := j ⁻¹ᵁ (b ⁻¹ᵁ B)
  let P₀ := (IsConstructibleEtaleModule (X := B₀.toScheme) Λ).inverseImage (I B₀.ι)
  have : TopologicalSpace.NoetherianSpace B₀.toScheme := B₀.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian B₀.toScheme := ⟨⟩
  have : (IsConstructibleEtaleModule (X := B₀.toScheme) Λ).IsSerreClass := constructibleSerre Λ B₀.toScheme
  have : P₀.IsSerreClass := inferInstanceAs (ObjectProperty.IsSerreClass ((IsConstructibleEtaleModule Λ).inverseImage (I B₀.ι)))
  have cm (h : ℤ) (hn : h ≤ (N:ℤ)-1) : P₀ ((H X h).obj M) := by
    apply P₀.prop_X₂_of_exact (DerivedCategory.HomologySequence.exact₃ E et h (h+1) rfl)
    · apply P₀.prop_of_iso ((H X h).mapIso (R.mapIso cmp)).symm
      by_cases lo : h < 0
      · exact P₀.prop_of_isZero (DerivedCategory.Plus.isZero_homology_of_isGE (R.obj V₀) 0 h lo)
      · obtain ⟨q,rfl⟩ : ∃ q : ℕ, (q:ℤ) = h := ⟨h.toNat,Int.toNat_of_nonneg (le_of_not_gt lo)⟩
        exact P₀.prop_of_iso ((Stacks.DerivedIndexing.rightDerivedIso (D v) q).app _) (openImages q (by omega))
    · exact isConstructibleEtaleModule_etaleModuleInverseImage Λ B₀.ι _ (constructible_single_cohomology Λ F hc (h+1))
  obtain ⟨W₁,n₁,closed⟩ := generic_directImages_of_closedSupport k Λ ih s b j v i comp dim M ((N:ℤ)-1) B nb cm (fun h _ ↦ closedSupport h)
  obtain ⟨W₂,n₂,composite⟩ := both
  let W := W₁ ⊓ W₂
  let O := b ⁻¹ᵁ W
  let P := (IsConstructibleEtaleModule (X := O.toScheme) Λ).inverseImage (I O.ι)
  have : TopologicalSpace.NoetherianSpace O.toScheme := O.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsNoetherian O.toScheme := ⟨⟩
  have : (IsConstructibleEtaleModule (X := O.toScheme) Λ).IsSerreClass := constructibleSerre Λ O.toScheme
  have : P.IsSerreClass := inferInstanceAs (ObjectProperty.IsSerreClass ((IsConstructibleEtaleModule Λ).inverseImage (I O.ι)))
  refine ⟨W,nonempty_preirreducible_inter W₁.isOpen W₂.isOpen n₁ n₂,fun q hq ↦ ?_⟩
  apply P.prop_of_iso ((Stacks.DerivedIndexing.rightDerivedIso (D j) q).app F).symm
  let T' := (D j).rightDerivedFunctorPlus.mapTriangle.obj T
  have dt := (D j).rightDerivedFunctorPlus.map_distinguished T dist
  apply P.prop_X₂_of_exact (DerivedCategory.HomologySequence.exact₁ (DerivedCategory.Plus.ι.mapTriangle.obj T')
    (DerivedCategory.Plus.ι.map_distinguished T' dt) ((q:ℤ)-1) (q:ℤ) (by omega))
  · exact restrict_constructible_to_open Λ _ (fun _ hx ↦ hx.1) (closed _ (by omega))
  · let eq := (Stacks.DerivedIndexing.rightDerivedIso (D (v ≫ j)) q).app _ ≪≫
      (H Y (q:ℤ)).mapIso ((etaleModuleDerivedDirectImageComp.{0,0} Λ v j _ rfl).app V₀) ≪≫
      (H Y (q:ℤ)).mapIso ((D j).rightDerivedFunctorPlus.mapIso (R.mapIso cmp.symm))
    exact P.prop_of_iso eq (restrict_constructible_to_open Λ _ (fun _ hx ↦ hx.2) (composite q))

end DimensionGrowth.Fourier
