/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositeDegreeCorner

/-! The upper corner of Leray for a fibration of relative dimension one.
We use the ordinary natural-number-indexed derived functors on both sides,
so that the resulting group is the one computed by curve cohomology. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace DimensionGrowth
open Stacks
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] DerivedIndexing.commShiftRightDerivedFunctorPlus
  DerivedIndexing.natTransCommShiftRightDerivedFunctorPlusUnit
  DerivedIndexing.isTriangulated_rightDerivedFunctorPlus
variable {A B E : Type*} [Category A] [Category B] [Category E] [Abelian A] [Abelian B] [Abelian E]
  [EnoughInjectives A] [EnoughInjectives B]

/-- If a relative complex is supported in degrees zero through two and the two
lower direct images vanish on the two indicated Leray diagonals, the top composite
group is the base top group of the relative second direct image. -/
def fourierCompositeTopOfRelativeCurveOfWindow (F : A ⥤ B) (G : B ⥤ E) [F.Additive] [G.Additive]
    [F.PreservesInjectiveObjects] (X : A) (m : ℕ)
    (window : ∀ q ≤ 1, ∀ j ∈ ({m+2,m+3} : Set ℕ), IsZero ((G.rightDerived (j-q)).obj ((F.rightDerived q).obj X)))
    (relative : ∀ q, 2 < q → IsZero ((F.rightDerived q).obj X)) :
    ((F ⋙ G).rightDerived (m+2)).obj X ≅ (G.rightDerived m).obj ((F.rightDerived 2).obj X) := by
  let K := F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X)
  let D := G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let t := DerivedCategory.Plus.TStructure.t (C:=B)
  have : K.IsGE 0 := Functor.isGE_rightDerivedFunctorPlus_obj F _ 0
  have : K.IsLE 2 := by
    rw [← DerivedCategory.Plus.isLE_ι_obj_iff]
    exact BoundedCohomologicalDimension.isLE_rightDerivedFunctorPlus_single F X 2 0
      (fun q hq ↦ relative q (by omega))
  let triangle := (t.triangleLEGE 1 2 (by decide)).obj K
  have distinguished := D.map_distinguished triangle (t.triangleLEGE_distinguished 1 2 (by decide) K)
  let N : ℤ := (m : ℤ)+2
  have low (j : ℕ) (hj : j ∈ ({m+2,m+3} : Set ℕ)) :
      IsZero ((DerivedCategory.homologyFunctor E (j : ℤ)).obj (D.obj triangle.obj₁)) := by
    have hge : triangle.obj₁.IsGE 0 := by change ((t.truncLE 1).obj K).IsGE 0; infer_instance
    apply CompositeDegreeVanishing.isZero_homology_map_obj_of_bounded D j 0 1 _ hge
      (t.isLE_truncLE_obj K 1 _ (by decide))
    intro q hq hi
    obtain ⟨a,rfl⟩ : ∃ a : ℕ, q = a := ⟨q.toNat,(Int.toNat_of_nonneg hq).symm⟩
    have ha : a ≤ 1 := by omega
    have le : a ≤ j := by rcases hj with rfl | rfl <;> omega
    let H := DerivedCategory.Plus.homologyFunctor B (a : ℤ)
    have iso := BoundedCohomologicalDimension.isIso_plus_homologyMap_truncLEι K 1 (a : ℤ) (by omega)
    let cmp : H.obj triangle.obj₁ ≅ (F.rightDerived a).obj X :=
      @asIso _ _ _ _ (H.map ((t.truncLEι 1).app K)) iso ≪≫ ((DerivedIndexing.rightDerivedIso F a).app X).symm
    apply (CompositeDegreeVanishing.isZero_homology_rightDerivedFunctorPlus_single_iff G _ _ _).mpr
    rw [DerivedIndexing.isZero_rightDerivedPlus_obj_iff G
      (show (j:ℤ)-a = ((j-a:ℕ):ℤ) by omega)]
    exact (window a ha j hj).of_iso ((G.rightDerived (j-a)).mapIso cmp)
  have h₀ : IsZero ((DerivedCategory.homologyFunctor E N).obj (D.obj triangle.obj₁)) := low (m+2) (by simp)
  have h₁ : IsZero ((DerivedCategory.homologyFunctor E (N+1)).obj (D.obj triangle.obj₁)) := low (m+3) (by simp)
  have hm := (DerivedCategory.HomologySequence.exact₂ _ distinguished N).mono_g (h₀.eq_of_src _ _)
  have he := (DerivedCategory.HomologySequence.exact₃ _ distinguished N (N+1) rfl).epi_f (h₁.eq_of_tgt _ _)
  have h : IsIso ((DerivedCategory.homologyFunctor E N).map (D.map ((t.truncGEπ 2).app K))) :=
    @isIso_of_mono_of_epi _ _ _ _ _ ((DerivedCategory.homologyFunctor E N).map (D.mapTriangle.obj triangle).mor₂) hm he
  let T := (t.truncGE 2).obj K
  have : T.IsLE 2 := by
    rw [← DerivedCategory.Plus.isLE_ι_obj_iff, DerivedCategory.isLE_iff]
    intro i hi
    have := DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app 2 i (by omega) K
    exact (DerivedCategory.Plus.isZero_homology_of_isLE K 2 i hi).of_iso
      (asIso ((DerivedCategory.Plus.homologyFunctor _ i).map ((t.truncGEπ 2).app K))).symm
  let one := BoundedCohomologicalDimension.exists_iso_plus_singleFunctor_obj T 2
  let M := one.choose
  let e := one.choose_spec.some
  let H := DerivedCategory.Plus.homologyFunctor B 2
  have := DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app 2 2 le_rfl K
  let e₂ := e ≪≫ (DerivedCategory.Plus.singleFunctor B 2).mapIso
    (((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C:=B) 2).app M).symm ≪≫
      (H.mapIso e).symm ≪≫ (asIso (H.map ((t.truncGEπ 2).app K))).symm)
  let n : ℤ := (m : ℤ)+2
  let Hn := DerivedCategory.homologyFunctor E n
  let V := H.obj K
  let V₀ := (DerivedCategory.Plus.singleFunctor B 0).obj V
  let shift := (((DerivedCategory.Plus.singleFunctors B).shiftIso (-2) 2 0 (by decide)).app V).symm
  exact (DerivedIndexing.rightDerivedIso (F ⋙ G) (m+2)).app X ≪≫
    Hn.mapIso (DerivedCategory.Plus.ι.mapIso ((DerivedIndexing.rightDerivedPlusCompIso F G).app
      ((DerivedCategory.Plus.singleFunctor A 0).obj X))) ≪≫
    @asIso _ _ _ _ (Hn.map (D.map ((t.truncGEπ 2).app K))) h ≪≫
    Hn.mapIso (D.mapIso (e₂ ≪≫ shift) ≪≫ (D.commShiftIso (-2)).app V₀) ≪≫
    ((DerivedCategory.homologyFunctor E 0).shiftIso (-2) n m (by dsimp [n]; omega)).app (D.obj V₀) ≪≫
    ((DerivedIndexing.rightDerivedIso G m).app V).symm ≪≫
    (G.rightDerived m).mapIso ((DerivedIndexing.rightDerivedIso F 2).app X).symm

/-- A cohomological dimension bound on all base coefficients gives the two
vanishing diagonals for every relative complex. -/
def fourierCompositeTopOfRelativeCurve (F : A ⥤ B) (G : B ⥤ E) [F.Additive] [G.Additive]
    [F.PreservesInjectiveObjects] (X : A) (m : ℕ)
    (base : ∀ (M : B) q, m < q → IsZero ((G.rightDerived q).obj M))
    (relative : ∀ q, 2 < q → IsZero ((F.rightDerived q).obj X)) :
    ((F ⋙ G).rightDerived (m+2)).obj X ≅ (G.rightDerived m).obj ((F.rightDerived 2).obj X) :=
  fourierCompositeTopOfRelativeCurveOfWindow F G X m (fun q hq j hj ↦ base _ _ (by rcases hj with rfl | rfl <;> omega)) relative

end DimensionGrowth
