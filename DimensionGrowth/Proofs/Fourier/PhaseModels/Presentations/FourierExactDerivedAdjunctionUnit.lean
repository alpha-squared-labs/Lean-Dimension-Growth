/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactAdjunctionUnboundedSource
public import Mathlib.CategoryTheory.Localization.Adjunction
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeMateUnit

/-! Comparison of the bounded-below adjunction used by flat coefficient
extension with the adjunction induced degreewise on the unbounded category. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

universe u v w u' v' w'
variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A] [EnoughInjectives A]
    {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B] [EnoughInjectives B]
    {L : A ⥤ B} {G : B ⥤ A} [L.Additive] [G.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (ad : L ⊣ G)
local notation "adD" => ad.mapDerivedCategoryPlusAdjunction.ofNatIsoRight G.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus


/-- The exact bounded-below adjunction unit, evaluated on a bounded-below
complex, through the two degreewise localization factorizations. -/
theorem exactDerivedAdjunctionUnit_Qh (N : HomotopyCategory.Plus A) :
    (adD).unit.app (DerivedCategory.Plus.Qh.obj N) =
      DerivedCategory.Plus.Qh.map (ad.mapHomotopyCategoryPlus.unit.app N) ≫
        G.mapDerivedCategoryPlusFactorsh.inv.app (L.mapHomotopyCategoryPlus.obj N) ≫
        G.mapDerivedCategoryPlus.map (L.mapDerivedCategoryPlusFactorsh.inv.app N) := by
  let K := L.mapHomotopyCategoryPlus.obj N
  let g := G.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus.hom
  have hl := L.unit_comp_rightDerivedFunctorPlusIsoMapDerivedCategoryPlus_hom_app N
  have hg := G.unit_comp_rightDerivedFunctorPlusIsoMapDerivedCategoryPlus_hom_app K
  rw [Adjunction.ofNatIsoRight_unit, Adjunction.mapDerivedCategoryPlusAdjunction,
    Adjunction.ofNatIsoLeft_unit]
  simp only [NatTrans.comp_app,Functor.whiskerLeft_app,Functor.whiskerRight_app,Category.assoc]
  rw [Adjunction.rightDerivedFunctorPlus_unit_app_Qh, Category.assoc,Category.assoc]
  rw [← G.rightDerivedFunctorPlus.map_comp_assoc,hl]
  rw [g.naturality,← Category.assoc (G.rightDerivedFunctorPlusUnith.app K),hg]

/-- The exact functor on bounded-below derived categories with its original
comparison to the bounded-below homotopy category. -/
@[expose, instance_reducible] def exactDerivedPlusLocalizationSquare (T : A ⥤ B) [T.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T] :
    CatCommSq T.mapHomotopyCategoryPlus DerivedCategory.Plus.Qh DerivedCategory.Plus.Qh
      T.mapDerivedCategoryPlus := ⟨T.mapDerivedCategoryPlusFactorsh.symm⟩

attribute [local instance] exactDerivedPlusLocalizationSquare

/-- After transporting both total derived functors to their degreewise
actions, the original bounded-below adjunction is the localization of the
degreewise adjunction on bounded-below homotopy categories. -/
theorem exactDerivedAdjunction_eq_localization :
    (adD) = ad.mapHomotopyCategoryPlus.localization DerivedCategory.Plus.Qh
      (HomotopyCategory.Plus.quasiIso A) DerivedCategory.Plus.Qh
      (HomotopyCategory.Plus.quasiIso B) L.mapDerivedCategoryPlus G.mapDerivedCategoryPlus := by
  apply Adjunction.ext
  apply Localization.natTrans_ext DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A)
  intro N
  rw [Adjunction.localization_unit_app]
  exact exactDerivedAdjunctionUnit_Qh ad N

end DimensionGrowth.Fourier
