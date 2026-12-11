/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierExactDerivedAdjunctionUnit
public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactPlusCompositionNatTrans
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryPlusNatIso
public import StacksFrontier.CategoryTheory.Localization.MateLocalization

/-! Descent of a two-square of exact functors to bounded-below derived
categories with the degreewise comparison isomorphisms. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits Stacks.DerivedFunctor
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
  exactDerivedPlusLocalizationSquare

section Composition
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
    {T : A ⥤ B} {R : B ⥤ C} {U : A ⥤ C}
    [T.Additive] [R.Additive] [U.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]

/-- The composite of the two degreewise functors on the original homotopy model. -/
@[expose] def exactDerivedCompositeFactor (T : A ⥤ B) (R : B ⥤ C)
    [T.Additive] [R.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R] (N : HomotopyCategory.Plus A) :
    R.mapDerivedCategoryPlus.obj (T.mapDerivedCategoryPlus.obj (DerivedCategory.Plus.Qh.obj N)) ≅
      DerivedCategory.Plus.Qh.obj (R.mapHomotopyCategoryPlus.obj (T.mapHomotopyCategoryPlus.obj N)) :=
  R.mapDerivedCategoryPlus.mapIso (T.mapDerivedCategoryPlusFactorsh.app N) ≪≫
    R.mapDerivedCategoryPlusFactorsh.app _

/-- The compositor followed by the given sheaf comparison. -/
@[expose] def exactDerivedCompositionIso (e : T ⋙ R ≅ U) :
    T.mapDerivedCategoryPlus ⋙ R.mapDerivedCategoryPlus ≅ U.mapDerivedCategoryPlus :=
  mapDerivedCategoryPlusCompIso T R ≪≫ mapDerivedCategoryPlusNatIso e

private theorem factor_comp (e : T ⋙ R ≅ U) (N : HomotopyCategory.Plus A) :
    (exactDerivedCompositeFactor T R N).inv ≫ (exactDerivedCompositionIso e).hom.app (DerivedCategory.Plus.Qh.obj N) =
      DerivedCategory.Plus.Qh.map ((Functor.mapHomotopyCategoryPlusCompIso e).hom.app N) ≫
        U.mapDerivedCategoryPlusFactorsh.inv.app N := by
  have h := mapDerivedCategoryPlusGlue_eq T R U e N
  apply (cancel_epi (exactDerivedCompositeFactor T R N).hom).mp
  rw [Iso.hom_inv_id_assoc]
  exact h.symm.trans (by simp [mapDerivedCategoryPlusGlue,exactDerivedCompositeFactor])

end Composition

section Square
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Abelian A] [Abelian B] [Abelian C] [Abelian D]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
    {T : A ⥤ B} {L : A ⥤ C} {R : B ⥤ D} {Btm : C ⥤ D} {U : A ⥤ D}
    [T.Additive] [R.Additive] [L.Additive] [Btm.Additive] [U.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesFiniteLimits Btm] [PreservesFiniteColimits Btm]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]

/-- On the homotopy model the two routes to a common functor descend
through their actual localization factorizations. -/
theorem exactDerivedSquare_fac (e : T ⋙ R ≅ U) (f : L ⋙ Btm ≅ U) (N : HomotopyCategory.Plus A) :
    (exactDerivedCompositeFactor T R N).inv ≫
        (exactDerivedCompositionIso e ≪≫ (exactDerivedCompositionIso f).symm).hom.app (DerivedCategory.Plus.Qh.obj N) =
      DerivedCategory.Plus.Qh.map ((Functor.mapHomotopyCategoryPlusCompIso e ≪≫ (Functor.mapHomotopyCategoryPlusCompIso f).symm).hom.app N) ≫
        (exactDerivedCompositeFactor L Btm N).inv := by
  apply (cancel_mono ((exactDerivedCompositionIso f).hom.app (DerivedCategory.Plus.Qh.obj N))).mp
  simp only [Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,Category.assoc,Iso.inv_hom_id_app,Category.comp_id,
    Functor.map_comp, factor_comp]
  rw [← Functor.map_comp_assoc]
  simp [Category.assoc]

end Square
end DimensionGrowth.Fourier
