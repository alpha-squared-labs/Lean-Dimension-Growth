/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedBaseChangePlus

/-! Reading an invertible bounded-below base change arrow on injective
resolutions. This supplies the comparison needed on the ambient D category. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits Stacks.Cohomology.DerivedBaseChangePlus
namespace DimensionGrowth.Fourier
set_option autoImplicit false
variable {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
    [Abelian A] [Abelian A'] [Abelian B] [Abelian B'] [HasDerivedCategory A] [HasDerivedCategory A']
    [HasDerivedCategory B] [HasDerivedCategory B'] [EnoughInjectives A] [EnoughInjectives A']
    (F : A ⥤ B) (F' : A' ⥤ B') (G : B ⥤ B') (G' : A ⥤ A') [F.Additive] [F'.Additive]
    [G.Additive] [G'.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits G'] [PreservesFiniteColimits G'] (α : F ⋙ G ⟶ G' ⋙ F')

/-- The cochain comparison through an injective resolution is invertible
in D whenever its canonical D⁺ base change map is invertible. -/
theorem resolutionComparison_of_baseChange (I : CochainComplex.Plus A) [∀ n, Injective (I.obj.X n)]
    (L : CochainComplex.Plus A') [∀ n, Injective (L.obj.X n)]
    (i : G'.mapCochainComplexPlus.obj I ⟶ L) (hi : QuasiIso i.hom)
    (h : IsIso ((derivedBaseChangePlus F F' G G' α).app
      (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient A).obj I)))) :
    IsIso (DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app I.obj ≫
        (F'.mapHomologicalComplex (ComplexShape.up ℤ)).map i.hom)) := by
  let K := (HomotopyCategory.Plus.quotient A).obj I
  let KL := (HomotopyCategory.Plus.quotient A').obj L
  let φ : G'.mapHomotopyCategoryPlus.obj K ⟶ KL := (HomotopyCategory.Plus.quotient A').map i
  let β := (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).hom.app K ≫
    (Functor.mapHomotopyCategoryPlusNatTrans α).app K ≫
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (G' ⋙ F'))).inv.app K
  let Q := DerivedCategory.Plus.Qh (C := B')
  have hφ : IsIso (DerivedCategory.Plus.Qh.map φ) :=
    Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _) φ
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hi)
  have hfac := derivedBaseChangePlus_fac F F' G G' α K
  rw [derivedBaseChangePlusAux_app] at hfac
  have h' : IsIso (G.mapDerivedCategoryPlus.map (F.rightDerivedFunctorPlusUnith.app K) ≫
      (derivedBaseChangePlus F F' G G' α).app (DerivedCategory.Plus.Qh.obj K)) := by
    change IsIso (_ ≫ (derivedBaseChangePlus F F' G G' α).app _)
    infer_instance
  rw [hfac] at h'
  have core : IsIso (Q.map β ≫ F'.rightDerivedFunctorPlusUnith.app (G'.mapHomotopyCategoryPlus.obj K)) := by
    let t := F'.rightDerivedFunctorPlus.map (G'.mapDerivedCategoryPlusFactorsh.inv.app K)
    have ht : IsIso ((Q.map β ≫ F'.rightDerivedFunctorPlusUnith.app _) ≫ t) := by
      apply (isIso_comp_left_iff (G.mapDerivedCategoryPlusFactorsh.hom.app (F.mapHomotopyCategoryPlus.obj K)) _).mp
      simpa only [β,Q,t,Functor.map_comp,Category.assoc] using h'
    exact IsIso.of_isIso_comp_right _ t
  have nat := F'.rightDerivedFunctorPlusUnith.naturality φ
  simp only [Functor.comp_map] at nat
  have eq : Q.map (β ≫ F'.mapHomotopyCategoryPlus.map φ) ≫ F'.rightDerivedFunctorPlusUnith.app KL =
      (Q.map β ≫ F'.rightDerivedFunctorPlusUnith.app _) ≫ F'.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map φ) := by
    simp only [Functor.map_comp,Category.assoc]
    exact congrArg (Q.map β ≫ ·) nat
  have final : IsIso (Q.map (β ≫ F'.mapHomotopyCategoryPlus.map φ) ≫ F'.rightDerivedFunctorPlusUnith.app KL) := by
    rw [eq]; infer_instance
  have := IsIso.of_isIso_comp_right (Q.map (β ≫ F'.mapHomotopyCategoryPlus.map φ)) (F'.rightDerivedFunctorPlusUnith.app KL)
  refine @isIso_Q_map_of_isIso_Qh_map_eq B' _ _ _ _ _ _ (β ≫ F'.mapHomotopyCategoryPlus.map φ).hom ?_ ?_
  · exact @quotient_map_natTrans_comp_eq A A' B B' _ _ _ _ _ _ _ _ F G G' F'
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance α I.obj L.obj i.hom
  · exact DerivedCategory.Plus.ι.map_isIso (Q.map (β ≫ F'.mapHomotopyCategoryPlus.map φ))

end DimensionGrowth.Fourier
