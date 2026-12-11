/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGenericAffineExcisionCoefficient
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleDerivedBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleModuleMatePlusProperBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.ModuleBaseChangeFromAbelian
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleProperVanishing

/-! Passage from higher abelian exchange on the parameter fibre to the
restriction of the original finite module complement complex. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph.GenericFlag
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "D" Λ:arg f:arg => etaleModuleDerivedDirectImage.{0,0} Λ f
local notation "I" Λ:arg f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "S" => DerivedCategory.Plus.singleFunctor _ (0:ℤ)

/-- For a parameter fibre on which higher abelian base change holds,
the pullback of the direct image of the finite-coefficient sheaf computes
the direct image on that very fibre. -/
def affineExcision_pullbackDirectImage {X V X' V' : Scheme.{0}}
    (b : V ⟶ X) (b' : V' ⟶ X') (g : X' ⟶ X) (e : V' ⟶ V) (w : b' ≫ g = e ≫ b)
    (Λ : Type) [CommRing Λ] (L : EtaleModules.{0,0} Λ V)
    (exchange : ∀ q, IsIso ((higherBaseChangeMapAb g b b' e w q).app ((etaleModuleForgetAb.{0,0} Λ V).obj L))) :
    (etaleModuleDerivedInverseImagePlus.{0,0} Λ g).obj ((D Λ b).obj ((S).obj L)) ≅
      (D Λ b').obj ((S).obj ((I Λ e).obj L)) := by
  let F := (etaleModuleForgetAb.{0,0} Λ V).obj L
  let G := (S).obj L
  let K := (etaleModuleForgetAb.{0,0} Λ V).mapDerivedCategoryPlus.obj G
  let u := etaleModuleForgetPlusSingleIso Λ V 0 L
  let bca := smallEtaleDerivedBaseChangeAb g b b' e w
  have : IsIso (bca.app ((S).obj F)) :=
    isIso_smallEtaleDerivedBaseChangeAb_app_single_of_forall g b b' e w F exchange
  have : IsIso (bca.app K) := by
    let m := u.hom
    have wh := bca.naturality m
    apply (isIso_comp_right_iff (bca.app K) ((((smallEtalePullbackAb e).rightDerivedFunctorPlus) ⋙ ((smallEtalePushforwardAb b').rightDerivedFunctorPlus)).map m)).1
    rw [← wh]
    infer_instance
  have : IsIso ((etaleModuleDerivedBaseChange.{0,0} Λ b b' g e w).app G) :=
    (isIso_etaleModuleDerivedBaseChangeMatePlus_app_iff Λ g b b' e w G).1
      ((isIso_smallEtaleDerivedBaseChangeAb_app_iff Λ g b b' e w G).1 ‹IsIso (bca.app K)›)
  exact asIso ((etaleModuleDerivedBaseChange.{0,0} Λ b b' g e w).app G) ≪≫
    (D Λ b').mapIso (DerivedCategory.Plus.ι.preimageIso (((I Λ e).mapDerivedCategorySingleFunctor 0).app L))

end DimensionGrowth.BettiPhaseGraph.GenericFlag
