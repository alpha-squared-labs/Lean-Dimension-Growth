/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowComparisonDevissage
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle

/-! A Serre class test along a single diagonal of ordinary higher derived
functors, for a bounded-below complex. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated CategoryTheory.Pretriangulated
namespace DimensionGrowth.Fourier
attribute [local instance] Stacks.DerivedIndexing.commShiftRightDerivedFunctorPlus
  Stacks.DerivedIndexing.isTriangulated_rightDerivedFunctorPlus
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [EnoughInjectives A]
    [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B) [F.Additive]
    (P : ObjectProperty B) [P.IsSerreClass]
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor A i
local notation "HX" i:arg => DerivedCategory.Plus.homologyFunctor B i

/-- A Serre class containing the terms on the degree-i diagonal contains
that cohomology of the derived functor on a bounded complex. -/
theorem window_rightDerived_serre (a b i : ℤ) (M : DerivedCategory.Plus A)
    (ge : M.IsGE a) (le : M.IsLE b)
    (finite : ∀ h : ℤ, a ≤ h → h ≤ b → ∀ q : ℕ, (q:ℤ)+h = i →
      P ((F.rightDerived q).obj ((H h).obj M))) :
    P ((HX i).obj (F.rightDerivedFunctorPlus.obj M)) := by
  let t := DerivedCategory.Plus.TStructure.t (C := A)
  suffices aux : ∀ n : ℕ, b < a+n → P ((HX i).obj (F.rightDerivedFunctorPlus.obj M)) by
    exact aux ((b-a).toNat+1) (by omega)
  intro n
  induction n generalizing b M with
  | zero =>
    intro len
    have z := t.isZero M b a (by omega)
    exact P.prop_of_isZero ((HX i).map_isZero (F.rightDerivedFunctorPlus.map_isZero z))
  | succ n ih =>
    intro len
    by_cases hab : a ≤ b
    · let T := (t.triangleLTGE b).obj M
      let E := F.rightDerivedFunctorPlus.mapTriangle.obj T
      have dist := F.rightDerivedFunctorPlus.map_distinguished T (t.triangleLTGE_distinguished b M)
      apply P.prop_X₂_of_exact ((HX i).map_distinguished_exact E dist)
      · apply ih (b-1) T.obj₁ (inferInstanceAs (t.IsGE ((t.truncLT b).obj M) a))
          (t.isLE_truncLT_obj M b (b-1) (by omega)) _ (by omega)
        intro h ah hb q eq
        have iso := DerivedCategory.Plus.isIso_homologyMap_truncLTι_app b h (by omega) M
        exact P.prop_of_iso ((F.rightDerived q).mapIso
          (asIso ((H h).map ((t.truncLTι b).app M)))).symm (finite h ah (by omega) q eq)
      · have geR : T.obj₃.IsGE b := inferInstanceAs (t.IsGE ((t.truncGE b).obj M) b)
        by_cases low : i < b
        · have : E.obj₃.IsGE b := F.isGE_rightDerivedFunctorPlus_obj T.obj₃ b
          exact P.prop_of_isZero (DerivedCategory.Plus.isZero_homology_of_isGE E.obj₃ b i low)
        · have : T.obj₃.IsLE b := inferInstanceAs (t.IsLE ((t.truncGE b).obj M) b)
          obtain ⟨L,⟨iso⟩⟩ := DerivedCategory.Plus.exists_iso_singleFunctor_obj_of_isGE_of_isLE T.obj₃ b
          have := DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app b b le_rfl M
          let e := asIso ((H b).map ((t.truncGEπ b).app M)) ≪≫ (H b).mapIso iso ≪≫
            (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := A) b).app L
          let q := (i-b).toNat
          have eq : (q:ℤ)+b = i := by dsimp [q]; omega
          let cmp := (HX i).mapIso (F.rightDerivedFunctorPlus.mapIso iso) ≪≫
            (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq
              F.rightDerivedFunctorPlus q b i eq).app L ≪≫
            ((Stacks.DerivedIndexing.rightDerivedIso F q).app L).symm ≪≫ (F.rightDerived q).mapIso e.symm
          exact P.prop_of_iso cmp.symm (finite b hab le_rfl q eq)
    · have z := t.isZero M b a (by omega)
      exact P.prop_of_isZero ((HX i).map_isZero (F.rightDerivedFunctorPlus.map_isZero z))

/-- For a lower bounded complex, only the ordinary rows on the diagonal
ending at the requested cohomological degree are needed. -/
theorem boundedBelow_rightDerived_serre (M : DerivedCategory.Plus A) (a i : ℤ) (ge : M.IsGE a)
    (rows : ∀ h : ℤ, a ≤ h → h ≤ i → ∀ q : ℕ, (q:ℤ)+h = i →
      P ((F.rightDerived q).obj ((H h).obj M))) :
    P ((HX i).obj (F.rightDerivedFunctorPlus.obj M)) := by
  let t := DerivedCategory.Plus.TStructure.t (C := A)
  let L := (t.truncLE i).obj M
  have ge' : (F.rightDerivedFunctorPlus.obj ((t.truncGT i).obj M)).IsGE (i+1) :=
    F.isGE_rightDerivedFunctorPlus_obj _ (i+1)
  have : IsIso ((HX i).map (F.rightDerivedFunctorPlus.map ((t.truncLEι i).app M))) :=
    DerivedCategory.Plus.isIso_homologyMap_mor₁_of_isGE₃
      (F.rightDerivedFunctorPlus.mapTriangle.obj ((t.triangleLEGT i).obj M))
      (F.rightDerivedFunctorPlus.map_distinguished _ (t.triangleLEGT_distinguished i M)) i (i+1) ge' (by omega)
  apply P.prop_of_iso (asIso ((HX i).map (F.rightDerivedFunctorPlus.map ((t.truncLEι i).app M))))
  apply window_rightDerived_serre F P a i i L
    (inferInstanceAs (t.IsGE ((t.truncLE i).obj M) a)) (inferInstanceAs (t.IsLE ((t.truncLE i).obj M) i))
  intro h lo hi q eq
  have := DerivedCategory.Plus.isIso_homologyMap_truncLEι_app M h i hi
  exact P.prop_of_iso ((F.rightDerived q).mapIso (asIso ((H h).map ((t.truncLEι i).app M)))).symm
    (rows h lo hi q eq)

end DimensionGrowth.Fourier
