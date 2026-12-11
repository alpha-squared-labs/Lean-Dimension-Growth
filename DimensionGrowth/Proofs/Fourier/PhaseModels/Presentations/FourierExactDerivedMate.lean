/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierExactDerivedSquare
import StacksFrontier.Algebra.Homology.HomotopyCategory.Adjunction

/-! The actual exact derived adjunctions and the exact compositors carry
the unit identity for a square of additive functors to bounded-below complexes. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
  exactDerivedPlusLocalizationSquare

private theorem homotopyUnit {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    {P : A ⥤ B} {V : B ⥤ A} [P.Additive] [V.Additive] (a : P ⊣ V) (M : HomotopyCategory.Plus A) :
    (a.mapHomotopyCategoryPlus.unit.app M).hom =
      (HomotopyCategory.quotient A (.up ℤ)).map ((NatTrans.mapHomologicalComplex a.unit (.up ℤ)).app M.obj.as) := by
  change (HomotopyCategory.Plus.ι A).map (a.mapHomotopyCategoryPlus.unit.app M) = _
  unfold Adjunction.mapHomotopyCategoryPlus
  rw [Adjunction.map_restrictFullyFaithful_unit_app]
  simp

local notation "H" F:arg => Functor.mapHomotopyCategoryPlus F
local notation "D" F:arg => Functor.mapDerivedCategoryPlus F
local notation "ah" a:arg => Adjunction.mapHomotopyCategoryPlus a
local notation "ad" a:arg G:arg => (Adjunction.mapDerivedCategoryPlusAdjunction a).ofNatIsoRight (Functor.rightDerivedFunctorPlusIsoMapDerivedCategoryPlus G)
local notation "hc" e:arg => Functor.mapHomotopyCategoryPlusCompIso e
local notation "dc" e:arg => exactDerivedCompositionIso e

variable {A B C J : Type*} [Category* A] [Category* B] [Category* C] [Category* J]
    [Abelian A] [Abelian B] [Abelian C] [Abelian J]
    {T : A ⥤ B} {P : A ⥤ C} {V : C ⥤ A} {R : B ⥤ J} {W : J ⥤ B} {S : C ⥤ J}
    {U : A ⥤ J} {Y : C ⥤ B} [T.Additive] [P.Additive] [R.Additive] [S.Additive]
    [V.Additive] [W.Additive] [U.Additive] [Y.Additive]
    (a : P ⊣ V) (r : R ⊣ W) (e : T ⋙ R ≅ U) (f : P ⋙ S ≅ U) (b : V ⋙ T ≅ Y) (c : S ⋙ W ≅ Y)
    (unit : ∀ M : A, T.map (a.unit.app M) ≫ (b ≪≫ c.symm).hom.app (P.obj M) =
      r.unit.app (T.obj M) ≫ W.map ((e ≪≫ f.symm).hom.app M))

include unit in
private theorem homotopySquareUnit (N : HomotopyCategory.Plus A) :
    (H T).map ((ah a).unit.app N) ≫ (hc b ≪≫ (hc c).symm).hom.app ((H P).obj N) =
      (ah r).unit.app ((H T).obj N) ≫ (H W).map ((hc e ≪≫ (hc f).symm).hom.app N) := by
  apply (HomotopyCategory.Plus.ι B).map_injective
  let K := N.obj.as
  let q := HomotopyCategory.quotient B (.up ℤ)
  change (T.mapHomotopyCategory (.up ℤ)).map ((ah a).unit.app N).hom ≫
    ((hc b ≪≫ (hc c).symm).hom.app ((H P).obj N)).hom =
    ((ah r).unit.app ((H T).obj N)).hom ≫ (W.mapHomotopyCategory (.up ℤ)).map
      ((hc e ≪≫ (hc f).symm).hom.app N).hom
  rw [homotopyUnit,homotopyUnit]
  change q.map _ ≫ (q.map _ ≫ q.map _) = q.map _ ≫ (W.mapHomotopyCategory (.up ℤ)).map
    ((HomotopyCategory.quotient J (.up ℤ)).map _ ≫ (HomotopyCategory.quotient J (.up ℤ)).map _)
  rw [← Functor.map_comp]
  change q.map _ ≫ (q.map _ ≫ q.map _) = q.map _ ≫ q.map _
  repeat rw [← Functor.map_comp]
  apply congrArg q.map
  ext i
  exact unit (K.X i)

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory J]
    [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives J]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [PreservesFiniteLimits W] [PreservesFiniteColimits W] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U] [PreservesFiniteLimits Y] [PreservesFiniteColimits Y]

include unit in
/-- The underived unit square descends for the actual bounded-below
adjunctions, including the two compositors on either side. -/
theorem exactDerivedSquare_unit (M : DerivedCategory.Plus A) :
    (D T).map ((ad a V).unit.app M) ≫ (dc b ≪≫ (dc c).symm).hom.app ((D P).obj M) =
      (ad r W).unit.app ((D T).obj M) ≫ (D W).map ((dc e ≪≫ (dc f).symm).hom.app M) := by
  let α : TwoSquare (H T) (H P) (H R) (H S) := (hc e ≪≫ (hc f).symm).hom
  let β : TwoSquare (H V) (H S) (H T) (H W) := (hc b ≪≫ (hc c).symm).hom
  let α' : TwoSquare (D T) (D P) (D R) (D S) := (dc e ≪≫ (dc f).symm).hom
  let β' : TwoSquare (D V) (D S) (D T) (D W) := (dc b ≪≫ (dc c).symm).hom
  have h : (mateEquiv (ah a) (ah r)).symm β = α := by
    apply NatTrans.ext
    funext N
    apply ((ah r).homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
    exact (unit_mateEquiv_symm (ah a) (ah r) β N).symm.trans (homotopySquareUnit a r e f b c unit N)
  have h' : β' = mateEquiv (ad a V) (ad r W) α' := by
    refine @mateEquiv_localization _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (H T) (H S) (H P) (H V) (H R) (H W) (D T) (D S) (D P) (D V) (D R) (D W)
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A) _
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso B) _
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C) _
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso J) _
      (exactDerivedPlusLocalizationSquare T) (exactDerivedPlusLocalizationSquare S)
      (exactDerivedPlusLocalizationSquare P) (exactDerivedPlusLocalizationSquare V)
      (exactDerivedPlusLocalizationSquare R) (exactDerivedPlusLocalizationSquare W)
      (ah a) (ah r) _ _ (exactDerivedAdjunction_eq_localization a) (exactDerivedAdjunction_eq_localization r)
      α α' β' ?_ ?_
    · intro N
      simpa only [α,α',β,β',CatCommSq.iso,exactDerivedPlusLocalizationSquare, Iso.symm_hom, exactDerivedCompositeFactor,Iso.trans_inv,Functor.mapIso_inv,Iso.app_inv,Category.assoc] using
        exactDerivedSquare_fac e f N
    · intro N
      rw [← h,Equiv.apply_symm_apply]
      simpa only [α,α',β,β',CatCommSq.iso,exactDerivedPlusLocalizationSquare, Iso.symm_hom, exactDerivedCompositeFactor,Iso.trans_inv,Functor.mapIso_inv,Iso.app_inv,Category.assoc] using
        exactDerivedSquare_fac b c N
  change _ ≫ β'.app _ = _ ≫ (D W).map (α'.app _)
  rw [h']
  exact unit_mateEquiv (ad a V) (ad r W) α' M

end DimensionGrowth.Fourier
