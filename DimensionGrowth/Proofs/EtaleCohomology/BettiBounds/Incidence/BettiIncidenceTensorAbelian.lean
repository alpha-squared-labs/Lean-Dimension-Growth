/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeDerived
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleCoefficientsAbelianPullback

/-! A zero boundary in the derived category of finite coefficients gives
extension by zero of the actual bounded-below complex of abelian sheaves.
The comparison uses the underlying-sheaf functors on the small étale sites. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.EtaleCohomology.EtaleCoefficients
open Stacks.DerivedFunctor
namespace DimensionGrowth.BettiIncidenceBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable (n : ℕ) {X Y D : Scheme.{u}} (h : Y ⟶ X) (i : D ⟶ X)

/-- Restricting the direct image to the spatial boundary and then forgetting
coefficients gives the same vanishing statement in the abelian model. -/
theorem directImage_boundaryZero_abelian
    (K : DerivedCategory.Plus (SheafOfModules.{u+1} (Stacks.EtaleCohomology.ProjectionFormulaConstant.etaleRing (ULift.{u+1} (ZMod n)) Y)))
    (hz : IsZero ((EtaleCoefficients.pullback (ULift.{u+1} (ZMod n)) i).obj ((pushforward (ULift.{u+1} (ZMod n)) h).obj K.obj))) :
    IsZero ((smallEtalePullbackAb i).rightDerivedFunctorPlus.obj
      ((smallEtalePushforwardAb h).rightDerivedFunctorPlus.obj ((forgetDerivedPlus (ULift.{u+1} (ZMod n)) Y).obj K))) := by
  let B := (smallEtalePushforwardAb h).rightDerivedFunctorPlus.obj ((forgetDerivedPlus (ULift.{u+1} (ZMod n)) Y).obj K)
  let α := (pullbackForgetIso n i).app ((pushforward (ULift.{u+1} (ZMod n)) h).obj K.obj) ≪≫
    (smallEtalePullbackAb i).mapDerivedCategory.mapIso ((pushforwardForgetPlusIso (ULift.{u+1} (ZMod n)) h).app K)
  have hb : IsZero ((smallEtalePullbackAb i).mapDerivedCategory.obj B.obj) :=
    ((forgetDerived (ULift.{u+1} (ZMod n)) D).map_isZero hz).of_iso α.symm
  have hc : IsZero ((smallEtalePullbackAb i).mapDerivedCategoryPlus.obj B) :=
    IsZero.of_full_of_faithful_of_isZero DerivedCategory.Plus.ι _ hb
  exact hc.of_iso (((smallEtalePullbackAb i).rightDerivedFunctorPlusIsoMapDerivedCategoryPlus).app B)

/-- On both sides the open extension is the abelian bounded-below extension
by zero used in the compact supports calculation. -/
def directImage_openExtension_of_boundaryZero {V : Scheme.{u}} (j : V ⟶ X)
    [IsClosedImmersion i] [IsOpenImmersion j] (ranges : Set.range j.base = (Set.range i.base)ᶜ)
    (K : DerivedCategory.Plus (SheafOfModules.{u+1} (Stacks.EtaleCohomology.ProjectionFormulaConstant.etaleRing (ULift.{u+1} (ZMod n)) Y)))
    (hz : IsZero ((EtaleCoefficients.pullback (ULift.{u+1} (ZMod n)) i).obj ((pushforward (ULift.{u+1} (ZMod n)) h).obj K.obj))) :=
  derivedOpenCounitIso i j ranges _ (directImage_boundaryZero_abelian n h i K hz)

end DimensionGrowth.BettiIncidenceBaseChange
