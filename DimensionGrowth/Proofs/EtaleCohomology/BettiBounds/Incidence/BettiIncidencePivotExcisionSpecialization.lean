/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidencePivotExcisionCover
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidencePivotExcisionDerived
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidencePivotExcisionFiber

/-! The spatial opens on a specialized hyperplane family are the actual
pullbacks of the initial spatial open. Their two zero extensions agree
with pullback from the universal family. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.DerivedFunctor

namespace DimensionGrowth.BettiIncidenceBaseChange

universe u
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def pullbackSpatialExtensionIso {X U Y : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (g : Y ⟶ X) (L : Sheaf U.smallEtaleTopology Ab.{u+1}) :
    (smallEtalePullbackAb g).obj ((extensionByZero.{u,0} j).obj L) ≅
    (extensionByZero.{u,0} (pullback.snd j g)).obj ((etaleAbelianInverseImage.{u,0} (pullback.fst j g)).obj L) :=
  (smallEtalePullbackAbIsoEtaleAbelianInverseImage g).app _ ≪≫ ((extensionByZeroBaseChangeIso.{u,0} j g).app L).symm

section Fiber

variable {S U Z P Y P' Y' : Scheme.{u}} (j : U ⟶ S) [IsOpenImmersion j]
  (i : Z ⟶ S) [IsClosedImmersion i] (ranges : Set.range j.base = (Set.range i.base)ᶜ)
  (p : P ⟶ S) (f : Y ⟶ P) (g : P' ⟶ P) (h : Y' ⟶ P') (v : Y' ⟶ Y)
  (w : h ≫ g = v ≫ f) (L : Sheaf U.smallEtaleTopology Ab.{u+1})
local notation "s" => g ≫ p
local notation "jK" => pullback.snd j (s)
local notation "iK" => pullback.snd i (s)
local notation "aK" => pullback.fst jK h
local notation "vK" => pullback.snd jK h
local notation "E" => (extensionByZero.{_,0} j).obj L
local notation "G" => (smallEtalePullbackAb (f ≫ p)).obj E
local notation "LK" => (etaleAbelianInverseImage.{_,0} (pullback.fst j (s))).obj L
local notation "LV" => (etaleAbelianInverseImage.{_,0} aK).obj LK

/-- The coefficient being specialized is the extension by zero of the
original spatial sheaf restricted to the specialized hyperplane complement. -/
def specializedSpatialCoefficientIso :
    (smallEtalePullbackAb v).obj G ≅ (extensionByZero.{u,0} vK).obj LV :=
  restrictionAlongSquareIso v (f ≫ p) h (s) (by rw [← Category.assoc, ← w, Category.assoc]) E ≪≫
    (smallEtalePullbackAb h).mapIso (pullbackSpatialExtensionIso j (s) L) ≪≫
    pullbackSpatialExtensionIso jK h LK

omit [IsOpenImmersion j] [IsClosedImmersion i] in
include ranges in
theorem spatialPullback_ranges :
    Set.range (jK).base = (Set.range (iK).base)ᶜ := by
  rw [Scheme.Pullback.range_snd, Scheme.Pullback.range_snd]
  exact congrArg (Set.preimage (s)) ranges

omit [IsOpenImmersion j] [IsClosedImmersion i] in
include ranges in
theorem spatialPullback_disjoint :
    Disjoint (Set.range (((iK ≫ g) ≫ p).base)) (Set.range j.base) := by
  rw [ranges]
  apply Set.disjoint_compl_right_iff_subset.mpr
  rintro x ⟨z,rfl⟩
  refine ⟨(pullback.fst i (s)) z, ?_⟩
  exact congrArg (fun (m : pullback i (s) ⟶ S) => m z) (pullback.condition (f := i) (g := (s)))

/-- Actual mixed exchange on a specialized fiber. The universal boundary
test is just the pullback of the original spatial closed complement.
No other ambient boundary is needed. -/
def spatialReverseExchange_onFiber
    (exchange : ∀ q, IsIso ((higherBaseChangeMapAb g f h v w q).app G))
    (univ : ∀ q, IsZero ((smallEtalePullbackAb ((iK ≫ g) ≫ p)).obj E) →
      IsZero ((smallEtalePullbackAb (iK ≫ g)).obj (((smallEtalePushforwardAb f).rightDerived q).obj G))) :
    (extensionByZero.{u,0} jK).mapDerivedCategoryPlus.obj
      ((smallEtalePushforwardAb aK).rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor _ 0).obj LV)) ≅
    (smallEtalePushforwardAb h).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj ((extensionByZero.{u,0} vK).obj LV)) := by
  have hz : IsZero ((smallEtalePullbackAb ((iK ≫ g) ≫ p)).obj E) :=
    (isZero_etaleAbelianInverseImage_extensionByZero_of_disjoint.{u,0} _ j
      (spatialPullback_disjoint j i ranges p g) L).of_iso ((smallEtalePullbackAbIsoEtaleAbelianInverseImage _).app E)
  let coef := specializedSpatialCoefficientIso j p f g h v w L
  refine reverseSpatialExtensionExchangeIso iK jK (spatialPullback_ranges j i ranges p g) h aK vK (IsPullback.of_hasPullback jK h) LV ?_
  intro q
  have Zq := spatialBoundaryZero_baseChange f (iK ≫ g) g h v w iK (𝟙 _) (by rw [Category.id_comp]) G q (exchange q) (univ q hz)
  exact Zq.of_iso ((smallEtalePullbackAb iK).mapIso (((smallEtalePushforwardAb h).rightDerived q).mapIso coef.symm))

end Fiber
end DimensionGrowth.BettiIncidenceBaseChange
