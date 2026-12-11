/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeLocalization
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.DerivedOpenClosedTriangle
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryPlusNatIso
public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactPlusHomologyComposition

/-! Open/closed exchange in the bounded-below derived category. The
localization triangle recovers a complex from the complement once its
restriction to the closed boundary vanishes. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.DerivedFunctor Stacks.DerivedCategoryComparisons

universe u

namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Limits.comp_preservesFiniteLimits Limits.comp_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def derivedRestrictionIso {U X : Scheme.{u}} (j : U ⟶ X) [Etale j] :
    (smallEtalePullbackAb j).rightDerivedFunctorPlus ≅ (etaleRestriction.{u,0} j).mapDerivedCategoryPlus :=
  (smallEtalePullbackAb j).rightDerivedFunctorPlusIsoMapDerivedCategoryPlus ≪≫
    mapDerivedCategoryPlusNatIso (smallEtalePullbackAbIsoEtaleRestriction j)

def derivedInverseImageIso {H P : Scheme.{u}} (i : H ⟶ P) :
    (smallEtalePullbackAb i).rightDerivedFunctorPlus ≅ (etaleAbelianInverseImage.{u,0} i).mapDerivedCategoryPlus :=
  (smallEtalePullbackAb i).rightDerivedFunctorPlusIsoMapDerivedCategoryPlus ≪≫
    mapDerivedCategoryPlusNatIso (smallEtalePullbackAbIsoEtaleAbelianInverseImage i)

/-- Extension by zero recovers a bounded-below complex which restricts to
zero on the closed complement. -/
def derivedOpenCounitIso {H U P : Scheme.{u}} (i : H ⟶ P) (j : U ⟶ P)
    [IsClosedImmersion i] [IsOpenImmersion j] (ranges : Set.range j.base = (Set.range i.base)ᶜ)
    (N : DerivedCategory.Plus (Sheaf P.smallEtaleTopology Ab.{u+1}))
    (hz : IsZero ((smallEtalePullbackAb i).rightDerivedFunctorPlus.obj N)) :
    (extensionByZero.{u,0} j).mapDerivedCategoryPlus.obj ((etaleRestriction.{u,0} j).mapDerivedCategoryPlus.obj N) ≅ N := by
  have hi : IsZero ((etaleAbelianInverseImage.{u,0} i).mapDerivedCategoryPlus.obj N) :=
    hz.of_iso ((derivedInverseImageIso i).app N).symm
  have hb : IsZero ((etaleAbelianInverseImage.{u,0} i).mapDerivedCategory.obj N.obj) :=
    DerivedCategory.Plus.ι.map_isZero hi
  have hc : IsZero ((etaleAbelianDirectImageOfInverseImage.{u,0} i).mapDerivedCategory.obj N.obj) :=
    IsZero.of_iso ((etaleAbelianDirectImage.{u,0} i).mapDerivedCategory.map_isZero hb)
      ((Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso (etaleAbelianInverseImage.{u,0} i) (etaleAbelianDirectImage.{u,0} i)).app N.obj)
  have dist := (exists_distTriang_extensionByZero_etaleAbelianDirectImage.{_,u,0} i j ranges N.obj).choose_spec
  let ε := ((extensionByZeroOfRestriction.{u,0} j).mapDerivedCategoryTransToId
    (extensionByZeroAdj.{u,0} j).counit).app N.obj
  have : IsIso ε := (Triangle.isZero₃_iff_isIso₁ _ dist).mp hc
  exact DerivedCategory.TStructure.t.plus.fullyFaithfulι.preimageIso
    (((Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso (etaleRestriction.{u,0} j) (extensionByZero.{u,0} j)).app N.obj).symm ≪≫ asIso ε)

/-- Katz ACT `Claim.ambientSpanRecognition` in the derived category for any sheaf satisfying exchange
along the closed incidence. Combined with generic parameter base change this
is the corresponding assertion over the geometric parameter function field. -/
def derivedOpenComplementExchangeIso {P H X Z U V : Scheme.{u}}
    (f : X ⟶ P) (fZ : Z ⟶ H) (i : H ⟶ P) (v : Z ⟶ X) (sq : IsPullback fZ v i f)
    [IsClosedImmersion i] (j : U ⟶ X) (jP : V ⟶ P) (fU : U ⟶ V) (cart : IsPullback fU j jP f)
    [IsOpenImmersion j] [IsOpenImmersion jP]
    (ranges : Set.range j.base = (Set.range v.base)ᶜ)
    (rangesP : Set.range jP.base = (Set.range i.base)ᶜ) (F : Sheaf X.smallEtaleTopology Ab.{u+1})
    (exchange : ∀ q, IsIso ((higherBaseChangeMapAb i f fZ v sq.w q).app F)) :
    (smallEtalePushforwardAb f).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj ((extensionByZero.{u,0} j).obj ((etaleRestriction.{u,0} j).obj F))) ≅
      (extensionByZero.{u,0} jP).mapDerivedCategoryPlus.obj
        ((smallEtalePushforwardAb fU).rightDerivedFunctorPlus.obj
          ((DerivedCategory.Plus.singleFunctor _ 0).obj ((etaleRestriction.{u,0} j).obj F))) := by
  let L := (etaleRestriction.{u,0} j).obj F
  let E := (extensionByZero.{u,0} j).obj L
  let A := (DerivedCategory.Plus.singleFunctor (Sheaf X.smallEtaleTopology Ab.{u+1}) 0).obj E
  let N := (smallEtalePushforwardAb f).rightDerivedFunctorPlus.obj A
  have : IsIso ((smallEtaleDerivedBaseChangeAb jP f fU j cart.w).app A) :=
    isIso_smallEtaleDerivedBaseChangeAb_app_single_of_forall jP f fU j cart.w E
      (fun q => isIso_higherBaseChangeMapAb_app_of_isOpenImmersion cart q E)
  let sE := ((exactSingleFunctorRightDerivedPlusIso (smallEtalePullbackAb j) 0).app E).symm ≪≫
    (DerivedCategory.Plus.singleFunctor _ 0).mapIso (((smallEtalePullbackAbIsoEtaleRestriction j).app E) ≪≫
      (asIso ((extensionByZeroAdj.{u,0} j).unit.app L)).symm)
  let Viso := ((derivedRestrictionIso jP).app N).symm ≪≫
    asIso ((smallEtaleDerivedBaseChangeAb jP f fU j cart.w).app A) ≪≫
      (smallEtalePushforwardAb fU).rightDerivedFunctorPlus.mapIso sE
  exact (derivedOpenCounitIso i jP rangesP N
    (openComplement_derivedBoundaryZero f fZ i v sq j ranges F exchange)).symm ≪≫
    (extensionByZero.{u,0} jP).mapDerivedCategoryPlus.mapIso Viso

end DimensionGrowth.BettiIncidenceBaseChange
