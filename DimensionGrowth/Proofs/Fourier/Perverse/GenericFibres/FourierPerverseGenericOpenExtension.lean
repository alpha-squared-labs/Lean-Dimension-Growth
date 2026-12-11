/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseGenericImageInduction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.ConstructibleBigSiteIndependence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleRestrictionInverseImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI

/-! Shrinking the base before using the ordinary-image induction. Constructible
extension by zero gives an input on the original scheme, with the same ordinary
higher direct images on the common base open. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "A" S:arg => EtaleModules.{0,0} Λ S
local notation "Con" => IsConstructibleEtaleModule Λ

private def restriction_nested {X : Scheme.{0}} {U V : X.Opens} (le : U ≤ V) (F : A X) :
    (I U.ι).obj F ≅ (I (X.homOfLE le)).obj ((I V.ι).obj F) := by
  let u := X.homOfLE le
  have eq : u ≫ V.ι = U.ι := Scheme.homOfLE_ι X le
  exact eq ▸ (etaleModuleInverseImageCompIso Λ u V.ι).app F

/-- Replacing the input by an isomorphic sheaf over a nonempty base open
preserves the generic ordinary-image conclusion. -/
theorem hasGenericOrdinaryImages_of_restrictedIso {X Y S : Scheme.{0}} [IrreducibleSpace S]
    (b : Y ⟶ S) (j : X ⟶ Y) (F G : A X) (B : S.Opens) (nb : (B : Set S).Nonempty)
    (e : (I (j ⁻¹ᵁ (b ⁻¹ᵁ B)).ι).obj F ≅ (I (j ⁻¹ᵁ (b ⁻¹ᵁ B)).ι).obj G)
    (h : HasGenericOrdinaryImages Λ b j F) : HasGenericOrdinaryImages Λ b j G := by
  obtain ⟨W,nw,good⟩ := h
  let O := b ⁻¹ᵁ (W ⊓ B)
  let U := j ⁻¹ᵁ O
  let le : U ≤ j ⁻¹ᵁ (b ⁻¹ᵁ B) := fun _ hx ↦ hx.2
  let iso := restriction_nested Λ le F ≪≫ (I (X.homOfLE le)).mapIso e ≪≫ (restriction_nested Λ le G).symm
  refine ⟨W ⊓ B,nonempty_preirreducible_inter W.isOpen B.isOpen nw nb,fun q ↦ ?_⟩
  let eq := openBaseChange_higherDirectImage Λ j O.ι U.ι (j ∣_ O) (isPullback_morphismRestrict j O).flip F q ≪≫
    ((D (j ∣_ O)).rightDerived q).mapIso iso ≪≫ (openBaseChange_higherDirectImage Λ j O.ι U.ι (j ∣_ O)
      (isPullback_morphismRestrict j O).flip G q).symm
  apply (Con).prop_of_iso eq
  let ow : O ≤ b ⁻¹ᵁ W := fun _ hx ↦ hx.1
  exact (Con).prop_of_iso (restriction_nested Λ ow _).symm
    (isConstructibleEtaleModule_etaleModuleInverseImage Λ (Y.homOfLE ow) _ (good q))

/-- Generic constructibility of an input sheaf suffices for the
generic-dimension induction. No conclusion on its singularities over the
omitted closed subset of the base is needed. -/
theorem genericOrdinaryImages_of_constructible_on_baseOpen (k : Type) [Field k] {n : ℕ}
    (ih : GenericOrdinaryImagesBelow k Λ n) {X Y S : Scheme.{0}} [IsIntegral S]
    (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (b : Y ⟶ S) [LocallyOfFiniteType b] [QuasiCompact b] (j : X ⟶ Y) [IsImmersion j] [QuasiCompact j]
    (dim : topologicalKrullDim ((j ≫ b).fiber (genericPoint S)) < n) (F : A X)
    (B : S.Opens) (nb : (B : Set S).Nonempty) (hc : (Con) ((I (j ⁻¹ᵁ (b ⁻¹ᵁ B)).ι).obj F)) :
    HasGenericOrdinaryImages Λ b j F := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian b
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace b
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian j
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace j
  have : IsNoetherian X := ⟨⟩
  let U := j ⁻¹ᵁ (b ⁻¹ᵁ B)
  have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  let F₀ := (I U.ι).obj F
  let G := (etaleModuleExtensionByZero.{0,0} Λ U.ι).obj F₀
  let adj := etaleModuleExtensionByZeroAdj.{0,0} Λ U.ι
  let e : (I U.ι).obj G ≅ F₀ := (etaleModuleInverseImageRestrictionIso Λ U.ι).app G ≪≫ (asIso (adj.unit.app F₀)).symm
  exact hasGenericOrdinaryImages_of_restrictedIso Λ b j G F B nb e
    (ih s b j G (isConstructibleEtaleModule_etaleModuleExtensionByZero Λ U.ι F₀ hc) dim)

end DimensionGrowth.Fourier
