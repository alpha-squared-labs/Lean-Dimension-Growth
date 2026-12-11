/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierLineConstructibleHeart
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PropertyAPushforward
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesAPI
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleModuleAbelianBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.QuasiFiniteConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ConstructibilityUnconditional
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.FiniteComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ModuleOpenClosedTriangle
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! Constructibility detected on an open and by a proper pushforward
when the closed complement is finite over the target. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f

/-- An integral morphism detects constructibility by ordinary pushforward
on a Noetherian source. The surjective counit descends constructibility. -/
theorem integralDirectImage_reflects_constructible {Z Y : Scheme.{0}} [IsNoetherian Z]
    (v : Z ⟶ Y) [IsIntegralHom v] (F : EtaleModules.{0,0} Λ Z)
    (hc : IsConstructibleEtaleModule Λ ((D v).obj F)) : IsConstructibleEtaleModule Λ F := by
  have : (smallEtalePushforwardAb v).Faithful :=
    (smallEtalePushforwardAb_properties_of_hasPropertyA v (hasPropertyA_of_isIntegralHom v)).2.2.2
  have : (D v).Faithful := ⟨fun h ↦ (etaleModuleForgetAb Λ Z).map_injective
    ((smallEtalePushforwardAb v).map_injective (congrArg (etaleModuleForgetAb Λ Y).map h))⟩
  let P := IsConstructibleEtaleModule (X := Z) Λ
  have : P.IsSerreClass := constructibleSerre Λ Z
  exact P.prop_of_epi ((etaleModuleInverseImageAdj Λ v).counit.app F)
    (isConstructibleEtaleModule_etaleModuleInverseImage Λ v _ hc)

/-- For finite coefficients, proper higher direct image preserves constructibility
in every degree over a Noetherian scheme (Stacks 0GL0). -/
theorem proper_higherDirectImage_constructible {X Y : Scheme.{0}} [IsNoetherian Y]
    (b : X ⟶ Y) [IsProper b] (F : EtaleModules.{0,0} Λ X)
    (hc : IsConstructibleEtaleModule Λ F) (q : ℕ) :
    IsConstructibleEtaleModule Λ (((D b).rightDerived q).obj F) := by
  let B := BigEtaleSite.ofSet ({X,Y} : Set Scheme.{0})
  have hx : B.Contains X := BigEtaleSite.contains_ofSet _ (by simp)
  have hy : B.Contains Y := BigEtaleSite.contains_ofSet _ (by simp)
  have : IsNoetherian (B.obj Y hy).obj := ‹IsNoetherian Y›
  let S := (DerivedCategory.Plus.singleFunctor _ 0).obj F
  let e := (DerivedCategory.Plus.homologyFunctor _ (q:ℤ)).mapIso ((derivedLowerShriekOfProperIso Λ b).app S) ≪≫
    ((Stacks.DerivedIndexing.rightDerivedIso (D b) q).app F).symm
  apply (IsConstructibleEtaleModule Λ).prop_of_iso e
  apply (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hy _).2
  have := Fintype.ofFinite Λ
  exact @lowerShriekConstructibilityInput B (B.obj X hx) (B.obj Y hy) ‹_› b
    IsProper.toIsSeparated IsProper.toLocallyOfFiniteType inferInstance (CompactificationOf.ofProper b)
    Λ _ _ F ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hx F).1 hc)
    (isTorsionEtaleModule_of_natCast_eq_zero Λ (Fintype.card Λ) Fintype.card_pos (Nat.cast_card_eq_zero Λ) F) q

variable {U Z X Y : Scheme.{0}} [IsNoetherian X] [IsNoetherian Y]
  (b : X ⟶ Y) [IsProper b] (g : U ⟶ X) [IsOpenImmersion g] (i : Z ⟶ X) [IsClosedImmersion i]
  (comp : Set.range g.base = (Set.range i.base)ᶜ)

include comp in
/-- If a proper morphism is finite on the complement of U, constructibility
on U and constructibility of the ordinary pushforward detect constructibility on X. -/
theorem constructible_of_open_and_properImage_of_finiteBoundary [IsFinite (i ≫ b)]
    (F : EtaleModules.{0,0} Λ X) (onOpen : IsConstructibleEtaleModule Λ ((I g).obj F))
    (image : IsConstructibleEtaleModule Λ ((D b).obj F)) : IsConstructibleEtaleModule Λ F := by
  have : TopologicalSpace.NoetherianSpace U := g.isOpenEmbedding.isInducing.noetherianSpace
  have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace i
  have : IsNoetherian Z := ⟨⟩
  let G := (etaleModuleRestriction.{0,0} Λ g).obj F
  have res : IsConstructibleEtaleModule Λ G :=
    (IsConstructibleEtaleModule Λ).prop_of_iso ((etaleModuleInverseImageRestrictionIso Λ g).app F) onOpen
  apply isConstructibleEtaleModule_of_isOpenImmersion_of_isClosedImmersion Λ F g i comp res
  apply integralDirectImage_reflects_constructible Λ (i ≫ b)
  let P := IsConstructibleEtaleModule (X := Y) Λ
  have : P.IsSerreClass := constructibleSerre Λ Y
  obtain ⟨_,seq⟩ := shortExact_etaleModuleExtensionByZero_directImage Λ i g comp F
  let δ := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (D b)
  apply P.prop_of_iso ((D b).rightDerivedZeroIsoSelf.app _ ≪≫
    (etaleModuleDirectImageComp.{0,0} Λ i b _ rfl).app _)
  apply P.prop_X₂_of_exact (δ.exact_δ₁ seq 0)
  · exact P.prop_of_iso ((D b).rightDerivedZeroIsoSelf.app F).symm image
  · apply proper_higherDirectImage_constructible Λ b
    let B := BigEtaleSite.ofSet ({X,U,Z} : Set Scheme.{0})
    have hx : B.Contains X := BigEtaleSite.contains_ofSet _ (by simp)
    have hu : B.Contains U := BigEtaleSite.contains_ofSet _ (by simp)
    have hz : B.Contains Z := BigEtaleSite.contains_ofSet _ (by simp)
    let u : B.obj U hu ⟶ B.obj X hx := ObjectProperty.homMk g
    let z : B.obj Z hz ⟶ B.obj X hx := ObjectProperty.homMk i
    have : IsOpenImmersion (B.inclusion.map u) := ‹IsOpenImmersion g›
    have : IsClosedImmersion (B.inclusion.map z) := ‹IsClosedImmersion i›
    have : CompactSpace (B.obj U hu).obj := inferInstanceAs (CompactSpace U)
    have : CompactSpace (B.obj X hx).obj := inferInstanceAs (CompactSpace X)
    have : QuasiSeparatedSpace (B.obj X hx).obj := inferInstanceAs (QuasiSeparatedSpace X)
    exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hx _).2
      (isConstructibleEtaleModule_extensionByZero B Λ u z comp
        ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hu G).1 res))

end DimensionGrowth.Fourier
