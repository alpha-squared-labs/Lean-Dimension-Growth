/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.QuasiFiniteConstructible
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.RestrictionOfScalarsReflects
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ProperSmoothCurveNoetherian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionModules.CompactSupportFiniteness

/-! The prime-power case of compact finiteness, using constructibility
of the underlying integer sheaf on the same big site. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

theorem residueConstructible_of_integer (B : BigEtaleSite.{0}) (X : B.Scheme) (m : ℕ) [NeZero m]
    (G : EtaleModules.{0,0} (ZMod m) X.obj)
    (hc : IsBigSiteConstructibleEtaleModule B X ℤ
      ((sheafCompose X.obj.smallEtaleTopology (ModuleCat.restrictScalars.{1} (Int.castRingHom (ZMod m)))).obj G)) :
    IsBigSiteConstructibleEtaleModule B X (ZMod m) G := by
  let h := Int.castRingHom (ZMod m)
  let := SmallEtale.hasSheafify_moduleCat.{0,0,0} B X (ZMod m)
  exact isConstructibleModuleSheaf_of_restrictScalars.{0,1} B X ℤ (ZMod m) h (ZMod.ringHom_surjective h) _ hc

theorem primePowerCompactSingle {k : Type} [Field k] [IsAlgClosed k]
    (B : BigEtaleSite.{0}) (X : B.Scheme) (f : X.obj ⟶ Spec (.of k))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] (j : CompactificationOf (Over.mk f))
    (ℓ a : ℕ) [Fact ℓ.Prime] (G : EtaleModules.{0,0} (ZMod (ℓ^a)) X.obj)
    (hc : IsBigSiteConstructibleEtaleModule B X (ZMod (ℓ^a)) G) (q : ℤ) :
    Module.Finite (ZMod (ℓ^a)) ((compactlySupportedCohomologyGroup.{0,0} k f j (ZMod (ℓ^a)) q).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj G)) :=
  TorsionModules.module_finite_compactlySupportedCohomologyGroup_zmod B X f j ℓ a
    (fun _ _ g _ _ _ hd _ p _ i ↦ isConstructibleEtaleModule_rightDerivedConstantUnit_of_isNoetherian B g hd p i)
    G hc (isTorsionEtaleModule_of_natCast_eq_zero _ (ℓ^a) (pow_pos (Fact.out : ℓ.Prime).pos _)
      (ZMod.natCast_self _) G) q

end DimensionGrowth.BettiPhaseGraph
