/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyUnbounded
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.ProperCurveDualityPlusBridge
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyUnboundedExactness
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow

/-! Compare the compact pushforward of the Fourier integrand in the bounded
below derived category with the unbounded model used in the geometric stalk formula. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Both compactifications use the same open immersion and the same proper map.
Comparison of exact extension by zero and the restriction of the proper
derived direct image give the comparison on each bounded below input. -/
def compactPushforwardComparison (Λ : Type) [Ring Λ] {X Y : Scheme.{0}} (f : X ⟶ Y)
    (j : CompactificationOf (Over.mk f)) (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ X)) :
    ((derivedLowerShriek.{0,0} f j Λ).obj M).obj ≅
      (derivedLowerShriekUnbounded.{0,0} f j Λ).obj M.obj := by
  let E := etaleModuleExtensionByZero.{0,0} Λ j.immersion
  let e := E.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus.app M
  let e' := (etaleModuleDerivedExtensionByZeroUnboundedIso.{0,0} Λ j.immersion).app M.obj
  exact (etaleModuleDerivedDirectImagePlusIso Λ j.toBase).app
      ((etaleModuleDerivedExtensionByZero.{0,0} Λ j.immersion).obj M) ≪≫
    (etaleModuleDerivedDirectImageUnbounded.{0,0} Λ j.toBase).mapIso
      (DerivedCategory.Plus.ι.mapIso e ≪≫ e'.symm)

end DimensionGrowth.Fourier
