/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleKunnethMap
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.DerivedSymmetryAndUnit
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.DerivedUnitorCoherenceUnitPullback
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.EtaleCoefficientsDirectSums

/-! Excision along the spatial boundary of a product, using the canonical
tensor base-change morphism on the small étale site. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.EtaleCohomology.EtaleCoefficients
namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] HasDerivedCategory.standard hasLeftDerivedFunctor_ringedToposHom
  hasMapBifunctor_sheafTensor sheafTensor_additive sheafTensor_obj_additive
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable (Λ : Type (u+1)) [CommRing Λ]

/-- In a product chart an exterior product whose spatial factor restricts
to zero has zero direct image on that boundary whenever tensor base
change is invertible. This applies even if the second factor is ramified. -/
theorem tensorExchange_boundaryZero {X S T Y D : Scheme.{u}} (p : X ⟶ S)
    (g : T ⟶ S) (h : Y ⟶ X) (e : Y ⟶ T) (w : h ≫ p = e ≫ g) (i : D ⟶ X)
    (A : DerivedModules Λ X) (F : DerivedModules Λ T)
    (exchange : IsIso (tensorBaseChangeMap Λ p g h e w A F))
    (boundary : IsZero ((pullback Λ i).obj A)) :
    IsZero ((pullback Λ i).obj ((pushforward Λ h).obj
      (((tensor Λ Y).obj ((pullback Λ h).obj A)).obj ((pullback Λ e).obj F)))) := by
  let B := (pullback Λ p).obj ((pushforward Λ g).obj F)
  let L := (tensor Λ D).flip.obj ((pullback Λ i).obj B)
  have : PreservesColimitsOfShape (Discrete PEmpty.{u+2}) L :=
    preservesColimitsOfShape_tensor_flip_obj Λ D _ _
  have hz : IsZero (L.obj ((pullback Λ i).obj A)) :=
    (IsInitial.isInitialObj L _ boundary.isInitial).isZero
  exact hz.of_iso (((pullback Λ i).mapIso (asIso (tensorBaseChangeMap Λ p g h e w A F))).symm ≪≫
    (pullbackTensorIso Λ i).app (A, B))

/-- With the constant coefficient in the transverse factor, excision concerns
the direct image of the restricted spatial complex itself. -/
theorem transverseDirectImage_boundaryZero {X S T Y D : Scheme.{u}} (p : X ⟶ S)
    (g : T ⟶ S) (h : Y ⟶ X) (e : Y ⟶ T) (w : h ≫ p = e ≫ g) (i : D ⟶ X)
    (A : DerivedModules Λ X) (boundary : IsZero ((pullback Λ i).obj A))
    (exchange : IsIso (tensorBaseChangeMap Λ p g h e w A
      (Stacks.DerivedTensor.RingedSite.unitObject (ringedTopos Λ T)))) :
    IsZero ((pullback Λ i).obj ((pushforward Λ h).obj ((pullback Λ h).obj A))) := by
  let F := Stacks.DerivedTensor.RingedSite.unitObject (ringedTopos Λ T)
  let B := (pullback Λ h).obj A
  have u : (pullback Λ e).obj F ≅ Stacks.DerivedTensor.RingedSite.unitObject (ringedTopos Λ Y) :=
    Stacks.Sheaves.DerivedPullback.derivedPullbackUnitIso (ringedToposHom Λ e)
      (isMorphismOfSites_ringedToposHom Λ e)
  let r := Stacks.DerivedTensor.RingedSite.DerivedTensorProduct.rightUnitIso (ringedTopos Λ Y)
    (Stacks.DerivedTensor.RingedSite.canonicalDerivedTensorProduct (ringedTopos Λ Y).O) B
  exact (tensorExchange_boundaryZero Λ p g h e w i A F exchange boundary).of_iso
    ((pullback Λ i).mapIso ((pushforward Λ h).mapIso (((tensor Λ Y).obj B).mapIso u ≪≫ r))).symm

end DimensionGrowth.BettiIncidenceBaseChange
