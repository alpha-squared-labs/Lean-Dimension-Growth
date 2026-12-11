/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeDerived

/-! The spatial boundary criterion for the reverse open-complement exchange
on a projective hyperplane section, in the bounded-below derived category. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.DerivedFunctor Stacks.DerivedCategoryComparisons

namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Limits.comp_preservesFiniteLimits Limits.comp_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

/-- A higher direct image of a sheaf has zero derived restriction as soon
as every nonnegative cohomology sheaf has zero restriction. -/
theorem spatialDerivedBoundaryZero {Y P D : Scheme.{u}} (b : Y ⟶ P) (i : D ⟶ P)
    (G : Sheaf Y.smallEtaleTopology Ab.{u+1})
    (vanish : ∀ q, IsZero ((smallEtalePullbackAb i).obj (((smallEtalePushforwardAb b).rightDerived q).obj G))) :
    IsZero ((smallEtalePullbackAb i).rightDerivedFunctorPlus.obj
      ((smallEtalePushforwardAb b).rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj G))) := by
  let A := (DerivedCategory.Plus.singleFunctor _ 0).obj G
  let N := (smallEtalePullbackAb i).rightDerivedFunctorPlus.obj ((smallEtalePushforwardAb b).rightDerivedFunctorPlus.obj A)
  have : ((smallEtalePushforwardAb b).rightDerivedFunctorPlus.obj A).IsGE 0 := Functor.isGE_rightDerivedFunctorPlus_obj _ A 0
  have : N.IsGE 0 := Functor.isGE_rightDerivedFunctorPlus_obj _ _ 0
  have each (k : ℤ) : IsZero ((DerivedCategory.Plus.homologyFunctor _ k).obj N) := by
    rcases lt_or_ge k 0 with hk | hk
    · exact DerivedCategory.Plus.isZero_homology_of_isGE N 0 k hk
    · obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le hk
      exact (vanish q).of_iso ((baseChangeSourceIso i b q).app G).symm
  have : N.IsLE 0 := (DerivedCategory.Plus.isLE_iff N 0).2 fun k _ => each k
  have : N.IsGE 1 := (DerivedCategory.Plus.isGE_iff N 1).2 fun k _ => each k
  exact DerivedCategory.Plus.TStructure.t.isZero N 0 1

/-- For a sheaf on the hyperplane complement, vanishing on the spatial
boundary identifies the global direct image with spatial extension by zero
of the direct image on the spatial open. -/
def reverseOpenExchangeOfBoundary {D X P Y W : Scheme.{u}} (i : D ⟶ P) [IsClosedImmersion i]
    (j : X ⟶ P) [IsOpenImmersion j] (ranges : Set.range j.base = (Set.range i.base)ᶜ)
    (b : Y ⟶ P) (a : W ⟶ X) (s : W ⟶ Y) [IsOpenImmersion s] (cart : IsPullback a s j b)
    (G : Sheaf Y.smallEtaleTopology Ab.{u+1})
    (vanish : ∀ q, IsZero ((smallEtalePullbackAb i).obj (((smallEtalePushforwardAb b).rightDerived q).obj G))) :
    (extensionByZero.{u,0} j).mapDerivedCategoryPlus.obj
      ((smallEtalePushforwardAb a).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj ((etaleRestriction.{u,0} s).obj G))) ≅
    (smallEtalePushforwardAb b).rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj G) := by
  let A := (DerivedCategory.Plus.singleFunctor _ 0).obj G
  let N := (smallEtalePushforwardAb b).rightDerivedFunctorPlus.obj A
  have : IsIso ((smallEtaleDerivedBaseChangeAb j b a s cart.w).app A) :=
    isIso_smallEtaleDerivedBaseChangeAb_app_single_of_forall j b a s cart.w G
      (fun q => isIso_higherBaseChangeMapAb_app_of_isOpenImmersion cart q G)
  let Viso := ((derivedRestrictionIso j).app N).symm ≪≫
    asIso ((smallEtaleDerivedBaseChangeAb j b a s cart.w).app A) ≪≫
    (smallEtalePushforwardAb a).rightDerivedFunctorPlus.mapIso
      (((exactSingleFunctorRightDerivedPlusIso (smallEtalePullbackAb s) 0).app G).symm ≪≫
        (DerivedCategory.Plus.singleFunctor _ 0).mapIso ((smallEtalePullbackAbIsoEtaleRestriction s).app G))
  exact (extensionByZero.{u,0} j).mapDerivedCategoryPlus.mapIso Viso.symm ≪≫
    derivedOpenCounitIso i j ranges N (spatialDerivedBoundaryZero b i G vanish)

/-- The mixed exchange `j_! Ra_* L ≅ Rb_* s_! L` for a single étale
abelian sheaf, given the spatial boundary calculation in each degree. -/
def reverseSpatialExtensionExchangeIso {D X P Y W : Scheme.{u}} (i : D ⟶ P) [IsClosedImmersion i]
    (j : X ⟶ P) [IsOpenImmersion j] (ranges : Set.range j.base = (Set.range i.base)ᶜ)
    (b : Y ⟶ P) (a : W ⟶ X) (s : W ⟶ Y) [IsOpenImmersion s] (cart : IsPullback a s j b)
    (L : Sheaf W.smallEtaleTopology Ab.{u+1})
    (vanish : ∀ q, IsZero ((smallEtalePullbackAb i).obj (((smallEtalePushforwardAb b).rightDerived q).obj
      ((extensionByZero.{u,0} s).obj L)))) :
    (extensionByZero.{u,0} j).mapDerivedCategoryPlus.obj ((smallEtalePushforwardAb a).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj L)) ≅
    (smallEtalePushforwardAb b).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj ((extensionByZero.{u,0} s).obj L)) :=
  (extensionByZero.{u,0} j).mapDerivedCategoryPlus.mapIso ((smallEtalePushforwardAb a).rightDerivedFunctorPlus.mapIso
    ((DerivedCategory.Plus.singleFunctor _ 0).mapIso (asIso ((extensionByZeroAdj.{u,0} s).unit.app L)))) ≪≫
    reverseOpenExchangeOfBoundary i j ranges b a s cart _ vanish

end DimensionGrowth.BettiIncidenceBaseChange
