/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientAdjunction
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientPullbackUnit
public import StacksFrontier.Algebra.Category.ModuleCat.ExtendScalarsFromInt
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleInverseImage

/-! Arithmetic descent for the inverse image of a module sheaf and for
the inverse image of its underlying abelian sheaf. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology

namespace DimensionGrowth.EtaleSiteComparison
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (R : Type) [CommRing R] (f : X ⟶ Y)
local notation "M" => ModuleCat.{1} R
local notation "A" => AddCommGrpCat.{1}
local notation "U" => forget₂ (M) (A)
local notation "LX" => sheafCompose X.smallEtaleTopology (U)
local notation "LY" => sheafCompose Y.smallEtaleTopology (U)
local notation "G" C:arg => (etaleBaseChange f).sheafAdjunctionContinuous C Y.smallEtaleTopology X.smallEtaleTopology
local notation "P" C:arg => (etaleBaseChange f).sheafPushforwardContinuous C Y.smallEtaleTopology X.smallEtaleTopology

local instance pullbackForgetAbSheafify (S : Scheme.{0}) : HasSheafify S.smallEtaleTopology A :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,1} _
local instance pullbackForgetModuleLimits : HasLimitsOfSize.{0,0} M := hasLimitsOfSizeOfUnivLE _
local instance pullbackForgetLeftAdjoint : (U).IsLeftAdjoint := inferInstanceAs
  ((ModuleCat.restrictScalars.{1} (Int.castRingHom R) ⋙ forget₂ (ModuleCat.{1} ℤ) AddCommGrpCat.{1}).IsLeftAdjoint)

/-- Inverse image commutes with forgetting the coefficient module structure. -/
def moduleArithmeticPullbackForget :
    (LY) ⋙ arithmeticPullback f A ≅ etaleModuleInverseImage.{0,0} R f ⋙ (LX) := by
  let adj := Adjunction.ofIsLeftAdjoint (U)
  have := adj.isRightAdjoint
  exact Functor.isoWhiskerRight (Sheaf.composeAndSheafifyIsoSheafCompose Y.smallEtaleTopology (U)).symm _ ≪≫
    (etaleBaseChange f).composeAndSheafifyCompSheafPullbackIso adj ≪≫
    Functor.isoWhiskerLeft _ (Sheaf.composeAndSheafifyIsoSheafCompose X.smallEtaleTopology (U))

/-- The comparison identifies the pullbacks of arithmetic sections,
including the section corresponding to each local coefficient. -/
theorem moduleArithmeticPullbackForget_unit (F : Sheaf Y.smallEtaleTopology M) :
    (G A).unit.app ((LY).obj F) ≫ (P A).map ((moduleArithmeticPullbackForget R f).hom.app F) =
      (LY).map ((etaleModuleInverseImageAdj.{0,0} R f).unit.app F) := by
  let adj := Adjunction.ofIsLeftAdjoint (U)
  have := adj.isRightAdjoint
  exact pullbackCoefficientAdjunction_unit Y.smallEtaleTopology adj X.smallEtaleTopology (etaleBaseChange f) F

variable (a : X ≅ X) (ha : a.hom ≫ f = f)
local notation "Q" C:arg => (isoRestrictionEquiv a C).toAdjunction
local notation "D" C:arg => isoRestriction a C
local notation "s" C:arg => Functor.sheafPushforwardContinuousComp'
  (deckSiteIso f a.symm (inv_over f a ha)) C Y.smallEtaleTopology X.smallEtaleTopology X.smallEtaleTopology

set_option maxRecDepth 4096 in
/-- For every arithmetic module sheaf, its canonical module deck
descent induces the abelian deck action on the underlying pullback. -/
theorem moduleArithmeticPullbackForget_deck (F : Sheaf Y.smallEtaleTopology M) :
    (D A).map ((moduleArithmeticPullbackForget R f).hom.app F) ≫
      (LX).map ((deckArithmeticIso f a ha (M)).hom.app F) =
    (deckArithmeticIso f a ha (A)).hom.app ((LY).obj F) ≫
      (moduleArithmeticPullbackForget R f).hom.app F := by
  let e := (moduleArithmeticPullbackForget R f).hom.app F
  let d := (deckArithmeticIso f a ha (M)).hom.app F
  apply (((G A).comp (Q A)).homEquiv _ _).injective
  have rhs := Adjunction.homEquiv_naturality_right ((G A).comp (Q A))
    ((deckArithmeticIso f a ha (A)).hom.app ((LY).obj F)) e
  rw [deckArithmeticIso_transpose] at rhs
  refine Eq.trans ?_ rhs.symm
  let W := (etaleModuleInverseImage.{0,0} R f).obj F
  let v := (Q M).homEquiv W W d
  have hres : (Q A).homEquiv ((LX).obj W) ((LX).obj W) ((LX).map d) = (LX).map v := by rfl
  change (G A).homEquiv _ _ ((Q A).homEquiv
    ((arithmeticPullback f (A)).obj ((LY).obj F)) ((LX).obj W) ((D A).map e ≫ (LX).map d)) = _
  have hd := (Q A).homEquiv_naturality_left e (show (D A).obj ((LX).obj W) ⟶ (LX).obj W from (LX).map d)
  refine (congrArg ((G A).homEquiv _ _) (hd.trans (congrArg (e ≫ ·) hres))).trans ?_
  rw [Adjunction.homEquiv_unit]
  have hu := moduleArithmeticPullbackForget_unit R f F
  change (G A).unit.app ((LY).obj F) ≫ (P A).map e = (LY).map ((G M).unit.app F) at hu
  rw [Functor.map_comp, ← Category.assoc, hu]
  have lower := deckArithmeticIso_transpose f a ha (M) F
  change (G M).unit.app F ≫ (P M).map v = _ at lower
  change (LY).map ((G M).unit.app F) ≫ (LY).map ((P M).map v) = _
  rw [← Functor.map_comp, lower, Functor.map_comp, ← hu, Category.assoc, Category.assoc]
  exact congrArg ((G A).unit.app ((LY).obj F) ≫ ·) ((s A).inv.naturality e)

end DimensionGrowth.EtaleSiteComparison
