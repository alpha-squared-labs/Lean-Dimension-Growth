/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.CoefficientUniverseLift

/-! Naturality of the Stacks coefficient-universe comparison on the whole
cohomology functor, for comparing inverse systems of abelian sheaves. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open Stacks.Cohomology.CoefficientLift
namespace DimensionGrowth.EtaleSiteComparison
universe v t
variable {C : Type*} [Category* C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify J AddCommGrpCat.{max v t}]
  [J.PreservesSheafification AddCommGrpCat.uliftFunctor.{t,v}]
  [(sheafCompose J AddCommGrpCat.uliftFunctor.{t,v}).PreservesInjectiveObjects]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{v})]
  [HasExt.{v} (Sheaf J AddCommGrpCat.{v})] [HasExt.{max v t} (Sheaf J AddCommGrpCat.{max v t})]

/-- The comparison sends each class to its image under the exact lift,
precomposed with the comparison of the two constant integer sheaves. -/
theorem coefficientLift_apply (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ) (x : F.H.{v} n) :
    let L := sheafCompose J AddCommGrpCat.uliftFunctor.{t,v}
    letI : L.Additive := ⟨by intros; rfl⟩
    letI : PreservesFiniteLimits L := uliftSheafCompose_preservesFiniteLimits.{v,t} J
    letI : PreservesFiniteColimits L := uliftSheafCompose_preservesFiniteColimits.{v,t} J
    sheafHUliftAddEquiv.{v,v,t,max v t} J F n x =
      (Ext.mk₀ (constantSheafUliftIso.{v,t} J).hom).comp (x.mapExactFunctor L) (zero_add n) :=
  rfl

/-- The coefficient lift intertwines the two maps induced by a sheaf morphism. -/
theorem coefficientLift_map {F G : Sheaf J AddCommGrpCat.{v}} (f : F ⟶ G) (n : ℕ)
    (x : F.H.{v} n) :
    sheafHUliftAddEquiv.{v,v,t,max v t} J G n (Sheaf.H.map f n x) =
      Sheaf.H.map ((sheafCompose J AddCommGrpCat.uliftFunctor.{t,v}).map f) n
        (sheafHUliftAddEquiv.{v,v,t,max v t} J F n x) := by
  let L := sheafCompose J AddCommGrpCat.uliftFunctor.{t,v}
  let : L.Additive := ⟨by intros; rfl⟩
  let : PreservesFiniteLimits L := uliftSheafCompose_preservesFiniteLimits.{v,t} J
  let : PreservesFiniteColimits L := uliftSheafCompose_preservesFiniteColimits.{v,t} J
  rw [coefficientLift_apply J G n (Sheaf.H.map f n x), coefficientLift_apply J F n x,
    Sheaf.H.map_apply, Sheaf.H.map_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

/-- Coefficient lifting is a natural isomorphism on cohomology. -/
def coefficientLiftCohomologyIso (n : ℕ) :
    Sheaf.functorH.{v,v} J n ⋙ AddCommGrpCat.uliftFunctor.{t,v} ≅
      sheafCompose J AddCommGrpCat.uliftFunctor.{t,v} ⋙ Sheaf.functorH.{max v t,max v t} J n := by
  refine NatIso.ofComponents (fun F ↦
    (AddEquiv.ulift.trans (sheafHUliftAddEquiv.{v,v,t,max v t} J F n)).toAddCommGrpIso) ?_
  intro F G f
  apply AddCommGrpCat.ext
  intro y
  exact coefficientLift_map J f n y.down

end DimensionGrowth.EtaleSiteComparison
