/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactPushforward
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.GeometricFibreStalk
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.LowerShriekUnconditional

/-! The geometric-frequency stalk of the shifted compact pushforward, over any finite
coefficient ring. This allows the Fourier kernel and the shift to be chosen before
computing the actual geometric fibre. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The finite coefficients kill the underlying cohomology sheaves, so the
geometric fibre formula applies to every bounded below input. -/
def normalizedCompactFrequencyStalk (Λ : Type) [Ring Λ] [Finite Λ]
    {X Y : Scheme.{0}} (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (j : CompactificationOf (Over.mk f)) (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ X))
    (y : GeometricPoint Y) (r : ℤ) :
    (etaleModuleDerivedStalk.{0,0} Λ y).obj ((((derivedLowerShriek.{0,0} f j Λ).obj M).obj)⟦r⟧) ≅
      ((compactlySupportedCohomologyUnbounded.{0,0} y.residueField (pullback.snd f y.hom)
          (j.baseChange (IsPullback.of_hasPullback f y.hom)) Λ).obj
        ((etaleModuleRingDerivedInverseImage.{0,0} Λ (pullback.fst f y.hom)).obj M.obj))⟦r⟧ := by
  haveI : M.obj.IsGE M.property.choose := M.property.choose_spec
  let stalk := etaleModuleDerivedStalk.{0,0} Λ y
  let comparison := stalk.mapIso (compactPushforwardComparison Λ f j M) ≪≫
    derivedLowerShriekUnboundedStalkIso.{0,0} Λ f j y
      (fun _ _ p _ => cohomologyCommutesWithBaseChange_of_isProper p)
      M.obj M.property.choose (torsionCohomologyProperty_etaleModuleForgetDerived_of_finite Λ M.obj)
  exact (stalk.commShiftIso r).app _ ≪≫ (shiftFunctor _ r).mapIso comparison

end DimensionGrowth.Fourier
