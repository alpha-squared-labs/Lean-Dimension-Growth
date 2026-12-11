/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.Algebra.Homology.DerivedCategory.CompositeDegreeVanishing
import StacksFrontier.Algebra.Homology.DerivedCategory.PlusTwoDegreeTriangle

/-! A bounded complex whose individual cohomology sheaves are taken to their
original degrees up to a fixed shift can be tested one cohomology sheaf at a time. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {C E : Type*} [Category* C] [Abelian C] [Category* E] [Abelian E]
variable (F : DerivedCategory.Plus C ⥤ DerivedCategory.Plus E) [F.CommShift ℤ] [F.IsTriangulated]
local notation "HC" q => DerivedCategory.Plus.homologyFunctor C q
local notation "HE" q => DerivedCategory.Plus.homologyFunctor E q
local notation "S" q => DerivedCategory.Plus.singleFunctor C q

private def singleOfConcentrated (X : DerivedCategory.Plus C) (i : ℤ) [X.IsGE i] [X.IsLE i] :
    X ≅ (S i).obj ((HC i).obj X) := by
  let witness := Stacks.BoundedCohomologicalDimension.exists_iso_plus_singleFunctor_obj X i
  let M := witness.choose
  let e := witness.choose_spec.some
  exact e ≪≫ (S i).mapIso ((HC i).mapIso e ≪≫ (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso i).app M).symm

/-- When the transformed single-degree pieces stay concentrated in their
original degrees up to a fixed offset, the corresponding output is isomorphic to the degree-i output
of the single piece at i. No splitting of the input complex is used. -/
theorem homologyIso_of_concentratedSlices (offset a : ℤ) (n : ℕ) (X : DerivedCategory.Plus C)
    (lo : X.IsGE a) (hi : X.IsLE (a+n))
    (off : ∀ q, a ≤ q → q ≤ a+n → ∀ r : ℤ, r ≠ q →
      IsZero ((HE (offset+r)).obj (F.obj ((S q).obj ((HC q).obj X)))))
    (i : ℤ) (l : a ≤ i) (u : i ≤ a+n) :
    Nonempty ((HE (offset+i)).obj (F.obj X) ≅ (HE (offset+i)).obj (F.obj ((S i).obj ((HC i).obj X)))) := by
  induction n generalizing X i with
  | zero =>
    have eq : i = a := by omega
    subst i
    have : X.IsLE a := by simpa using hi
    exact ⟨(HE (offset+a)).mapIso (F.mapIso (singleOfConcentrated X a))⟩
  | succ n ih =>
    let t := DerivedCategory.Plus.TStructure.t (C := C)
    let b : ℤ := a+n+1
    have : X.IsLE b := by simpa [b,Nat.cast_succ,add_assoc] using hi
    let T := (t.triangleLEGE (a+n) b rfl).obj X
    have dist := F.map_distinguished _ (t.triangleLEGE_distinguished (a+n) b rfl X)
    have low : T.obj₁.IsGE a := by change ((t.truncLE (a+n)).obj X).IsGE a; infer_instance
    have high : T.obj₁.IsLE (a+n) := by change ((t.truncLE (a+n)).obj X).IsLE (a+n); infer_instance
    have : T.obj₃.IsGE b := by change ((t.truncGE b).obj X).IsGE b; infer_instance
    have : T.obj₃.IsLE b := by change ((t.truncGE b).obj X).IsLE b; infer_instance
    let e₁ (q : ℤ) (h : q ≤ a+n) : (HC q).obj T.obj₁ ≅ (HC q).obj X :=
      @asIso _ _ _ _ ((HC q).map ((t.truncLEι (a+n)).app X))
        (Stacks.BoundedCohomologicalDimension.isIso_plus_homologyMap_truncLEι X _ q h)
    let e₃ : (HC b).obj X ≅ (HC b).obj T.obj₃ :=
      @asIso _ _ _ _ ((HC b).map ((t.truncGEπ b).app X))
        (DerivedCategory.Plus.isIso_homologyMap_truncGEπ_app b b le_rfl X)
    let top : T.obj₃ ≅ (S b).obj ((HC b).obj X) := singleOfConcentrated T.obj₃ b ≪≫ (S b).mapIso e₃.symm
    have off₁ (q : ℤ) (lq : a ≤ q) (uq : q ≤ a+n) (r : ℤ) (hr : r ≠ q) :
        IsZero ((HE (offset+r)).obj (F.obj ((S q).obj ((HC q).obj T.obj₁)))) :=
      (off q lq (by push_cast; omega) r hr).of_iso ((HE (offset+r)).mapIso (F.mapIso ((S q).mapIso (e₁ q uq))))
    by_cases eq : i = b
    · subst i
      have vanish (r : ℤ) (hr : a+n < r) : IsZero ((HE (offset+r)).obj (F.obj T.obj₁)) :=
        Stacks.CompositeDegreeVanishing.isZero_homology_map_obj_of_bounded (F ⋙ DerivedCategory.Plus.ι) (offset+r)
          a n T.obj₁ low high (fun q lq uq ↦ off₁ q lq uq r (by omega))
      let f := (HE (offset+b)).map (F.map T.mor₂)
      have : Mono f := ((HE 0).homologySequence_mono_shift_map_mor₂_iff _ dist (offset+b)).mpr
        ((vanish b (by dsimp [b]; omega)).eq_of_src _ _)
      have : Epi f := ((HE 0).homologySequence_epi_shift_map_mor₂_iff _ dist (offset+b) (offset+(b+1)) (by omega)).mpr
        ((vanish (b+1) (by dsimp [b]; omega)).eq_of_tgt _ _)
      have : IsIso f := isIso_of_mono_of_epi f
      exact ⟨asIso f ≪≫ (HE (offset+b)).mapIso (F.mapIso top)⟩
    · have ui : i ≤ a+n := by dsimp [b] at eq; push_cast at u; omega
      have vanish (r : ℤ) (hr : r ≠ b) : IsZero ((HE (offset+r)).obj (F.obj T.obj₃)) :=
        (off b (by dsimp [b]; omega) (by dsimp [b]; omega) r hr).of_iso ((HE (offset+r)).mapIso (F.mapIso top))
      let f := (HE (offset+i)).map (F.map T.mor₁)
      have : Mono f := ((HE 0).homologySequence_mono_shift_map_mor₁_iff _ dist (offset+(i-1)) (offset+i) (by omega)).mpr
        ((vanish (i-1) (by dsimp [b]; omega)).eq_of_src _ _)
      have : Epi f := ((HE 0).homologySequence_epi_shift_map_mor₁_iff _ dist (offset+i)).mpr ((vanish i eq).eq_of_tgt _ _)
      have : IsIso f := isIso_of_mono_of_epi f
      exact ⟨(asIso f).symm ≪≫ (ih T.obj₁ low high off₁ i l ui).some ≪≫
        (HE (offset+i)).mapIso (F.mapIso ((S i).mapIso (e₁ i ui)))⟩

end DimensionGrowth.Fourier
