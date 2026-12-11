/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! Compatibility of the single-object comparison for an exact functor with shifts. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category HomologicalComplex
namespace DimensionGrowth.EtaleNearbyCycles
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A B D : Type*} [Category* A] [Category* B] [Category* D] [HasShift D ℤ]

private def precompSingle (F : A ⥤ B) (S : SingleFunctors B D ℤ) : SingleFunctors A D ℤ where
  functor a := F ⋙ S.functor a
  shiftIso n a a' ha := Functor.associator .. ≪≫ Functor.isoWhiskerLeft F (S.shiftIso n a a' ha)
  shiftIso_zero a := by ext X; simp [S.shiftIso_zero]
  shiftIso_add n m a a' a'' ha ha' := by
    ext X
    simp [S.shiftIso_add_hom_app n m a a' a'' ha ha']

variable [Abelian A] [Abelian B] (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
local notation "Pc" => P.mapHomologicalComplex (ComplexShape.up ℤ)

private def cochainSingleIso :
    (CochainComplex.singleFunctors A).postcomp (Pc) ≅ precompSingle P (CochainComplex.singleFunctors B) :=
  SingleFunctors.isoMk (P.mapCochainComplexSingleFunctor ·) (by
    intro n a a' ha
    ext X i
    obtain rfl : a' = a + n := by lia
    by_cases hi : i = a
    · subst i
      simp [precompSingle, CochainComplex.singleFunctors, Functor.mapCochainComplexSingleFunctor,
        singleMapHomologicalComplex, HomologicalComplex.Hom.isoOfComponents, eqToHom_map]
    · exact (isZero_single_obj_X (.up ℤ) a (P.obj X) i hi).eq_of_tgt _ _)

variable [HasDerivedCategory A] [HasDerivedCategory B]
private def derivedSingleIso :
    (DerivedCategory.singleFunctors A).postcomp P.mapDerivedCategory ≅
    (precompSingle P (CochainComplex.singleFunctors B)).postcomp DerivedCategory.Q :=
  SingleFunctors.postcompPostcompIso _ _ _ ≪≫
    SingleFunctors.postcompIsoOfIso _ P.mapDerivedCategoryFactors ≪≫
    (SingleFunctors.postcompPostcompIso _ _ _).symm ≪≫
    (SingleFunctors.postcompFunctor A ℤ DerivedCategory.Q).mapIso (cochainSingleIso P)

private theorem derivedSingleIso_hom_app (n : ℤ) (X : A) :
    ((derivedSingleIso P).hom.hom n).app X = (P.mapDerivedCategorySingleFunctor n).hom.app X := by
  simp [derivedSingleIso, cochainSingleIso, Functor.mapDerivedCategorySingleFunctor,
    DerivedCategory.singleFunctorIsoCompQ, Functor.mapCochainComplexSingleFunctor]
  exact (Category.id_comp _).symm


/-- Commuting an exact functor with the shift of a single object gives
the same comparison as mapping that object in each degree. -/
@[reassoc]
theorem exactFunctor_singleShift (n a a' : ℤ) (ha : n + a = a') (X : A) :
    ((DerivedCategory.singleFunctors B).shiftIso n a a' ha).inv.app (P.obj X) ≫
        ((P.mapDerivedCategorySingleFunctor a').inv.app X)⟦n⟧' =
      (P.mapDerivedCategorySingleFunctor a).inv.app X ≫
        P.mapDerivedCategory.map (((DerivedCategory.singleFunctors A).shiftIso n a a' ha).inv.app X) ≫
        (P.mapDerivedCategory.commShiftIso n).hom.app ((DerivedCategory.singleFunctor A a').obj X) := by
  let e := ((P.mapDerivedCategory.commShiftIso n).app ((DerivedCategory.singleFunctor A a').obj X)).symm ≪≫
    P.mapDerivedCategory.mapIso (((DerivedCategory.singleFunctors A).shiftIso n a a' ha).app X) ≪≫
    (P.mapDerivedCategorySingleFunctor a).app X
  let d := (shiftFunctor (DerivedCategory B) n).mapIso ((P.mapDerivedCategorySingleFunctor a').app X) ≪≫
    ((DerivedCategory.singleFunctors B).shiftIso n a a' ha).app (P.obj X)
  have com := NatTrans.congr_app ((derivedSingleIso P).hom.comm n a a' ha) X
  have h : e = d := by
    apply Iso.ext
    dsimp only [NatTrans.comp_app, Functor.whiskerRight_app] at com
    rw [derivedSingleIso_hom_app, derivedSingleIso_hom_app] at com
    simpa [e, d, DerivedCategory.singleFunctors, SingleFunctors.postcomp_shiftIso_hom_app,
      precompSingle] using com
  simpa [e,d] using (congrArg Iso.inv h).symm

end DimensionGrowth.EtaleNearbyCycles
