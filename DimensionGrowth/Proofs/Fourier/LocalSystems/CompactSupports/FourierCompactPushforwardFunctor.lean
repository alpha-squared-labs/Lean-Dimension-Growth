/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactPushforward
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ProperCurveDualityPlusBridge
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyUnboundedExactness
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow

/-! Functorial comparison of the bounded-below and unbounded compact pushforwards. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] RingedSite.hasSheafCompose_forget₂_ringCat
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable (Λ : Type) [CommRing Λ]
local notation "D" X => DerivedCategory (EtaleModules.{0,0} Λ X)
local notation "T" X => etaleDerivedTensor.{0,0} Λ X
local notation "I" q => etaleModuleDerivedInverseImage.{0,0} Λ q
local notation "R" q => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ q

/-- The bounded-below compactification construction agrees naturally with
unbounded compact pushforward after inclusion. -/
def compactPushforwardComparisonFunctor {X Y : Scheme.{0}} (f : X ⟶ Y) (j : CompactificationOf (Over.mk f)) :
    derivedLowerShriek.{0,0} f j Λ ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ derivedLowerShriekUnbounded.{0,0} f j Λ := by
  let E := etaleModuleExtensionByZero.{0,0} Λ j.immersion
  let J := etaleModuleDerivedExtensionByZero.{0,0} Λ j.immersion
  exact Functor.isoWhiskerLeft J (etaleModuleDerivedDirectImagePlusIso Λ j.toBase) ≪≫
    Functor.isoWhiskerRight
      (Functor.isoWhiskerRight E.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus DerivedCategory.Plus.ι ≪≫
        Functor.isoWhiskerLeft DerivedCategory.Plus.ι (etaleModuleDerivedExtensionByZeroUnboundedIso.{0,0} Λ j.immersion).symm) (R j.toBase)

end DimensionGrowth.Fourier
