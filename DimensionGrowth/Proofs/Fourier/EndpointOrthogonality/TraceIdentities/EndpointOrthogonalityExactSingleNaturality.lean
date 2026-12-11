/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorSingleObject

/-! Naturality in the coefficient object of the exact-functor comparison on
a sheaf placed in degree zero. Used before taking the inverse limit in `Claim.nonsplitOrthogonality`. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace DimensionGrowth.EndpointOrthogonality

universe v w v' w' u u'
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The bounded homotopy comparison is compatible with every coefficient map. -/
def singleHomotopyMap (d : ℤ) :
    HomotopyCategory.Plus.singleFunctor C d ⋙ F.mapHomotopyCategoryPlus ≅
      F ⋙ HomotopyCategory.Plus.singleFunctor D d :=
  NatIso.ofComponents (F.mapHomotopyCategoryPlusObjSingleIso d) (by
    intro X Y h
    apply (HomotopyCategory.Plus.ι D).map_injective
    let Q := HomotopyCategory.quotient D (ComplexShape.up ℤ)
    let e := HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) d
    simp only [Functor.map_comp, Functor.mapHomotopyCategoryPlusObjSingleIso,
      Functor.preimageIso_hom, Functor.map_preimage, Functor.mapIso_hom]
    exact (Q.map_comp _ _).symm.trans ((congrArg Q.map (e.hom.naturality h)).trans (Q.map_comp _ _)))

variable [EnoughInjectives C] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor and its bounded below right derived functor agree on
sheaves in a single degree, naturally in the sheaf. -/
def exactDerivedSingleAt (d : ℤ) :
    DerivedCategory.Plus.singleFunctor C d ⋙ F.rightDerivedFunctorPlus ≅
      F ⋙ DerivedCategory.Plus.singleFunctor D d := by
  haveI : IsIso F.rightDerivedFunctorPlusUnith :=
    Functor.isIso_rightDerivedFunctorPlusUnit_of_preservesHomology F
  exact Functor.isoWhiskerRight (Functor.singleFunctorPlusIsoCompQh (A := C) d) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (HomotopyCategory.Plus.singleFunctor C d)
      (asIso F.rightDerivedFunctorPlusUnith).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (singleHomotopyMap F d) DerivedCategory.Plus.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft F (Functor.singleFunctorPlusIsoCompQh (A := D) d).symm

/-- The exact comparison for ordinary coefficient sheaves. -/
abbrev exactDerivedSingle := exactDerivedSingleAt F 0

end DimensionGrowth.EndpointOrthogonality
