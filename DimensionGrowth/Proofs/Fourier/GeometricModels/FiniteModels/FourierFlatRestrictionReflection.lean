/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFlatCoefficientAdjunction
public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseTriangles
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowCoreflection
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CurveTopCompactSupportNoConstantQuotient
import StacksFrontier.Homology.DerivedCategory.MapHomologyIso

/-! Descent of both perverse support bounds along a flat finite coefficient
map at a fixed precision. Restriction detects zero by ordinary cohomology. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {R S : Type} [CommRing R] [CommRing S] [Finite R] [Finite S]
    (ρ : R →+* S) (k : Type) [Field k] (m : ℕ)
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "P" A:arg => vectorBoundedConstructible k m A
local notation "U" => boundedConstructibleFiniteRingRestrict ρ k m

/-- Restricting scalars along any finite coefficient map detects zero
objects in the bounded constructible derived category. -/
theorem boundedConstructibleFiniteRingRestrict_detectsZero (Y : (P S).FullSubcategory)
    (z : IsZero ((U).obj Y)) : IsZero Y := by
  let J := (P R).ι ⋙ DerivedCategory.Plus.ι
  let T := etaleModuleRestrictScalars ρ (V)
  have : T.Faithful := ⟨fun h ↦ eq_of_etaleModuleRestrictScalars_map_eq ρ h⟩
  have zY : IsZero Y.obj.obj := (DerivedCategory.isZero_iff_forall_isZero_homology _).mpr (fun i ↦ by
    let e := (StacksDraft.DerivedCategoryHomology.mapDerivedCategoryHomologyIso T i).app Y.obj.obj
    have zi := (((DerivedCategory.homologyFunctor _ i).map_isZero (J.map_isZero z))).of_iso e.symm
    apply (IsZero.iff_id_eq_zero _).mpr
    exact T.map_injective (zi.eq_of_src _ _))
  apply (IsZero.iff_id_eq_zero _).mpr
  exact ((P S).ι ⋙ DerivedCategory.Plus.ι).map_injective (zY.eq_of_src _ _)

section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] (t : TStructure C) (s : TStructure D)
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]

private theorem reflectsLower (upper : ∀ X i, t.IsLE X i → s.IsLE (F.obj X) i)
    (lower : ∀ X i, t.IsGE X i → s.IsGE (F.obj X) i)
    (reflects : ∀ X, IsZero (F.obj X) → IsZero X) (X : C) (i : ℤ)
    (h : s.IsGE (F.obj X) i) : t.IsGE X i := by
  let a := i-1
  let T := (t.triangleLEGE a i (by dsimp [a]; omega)).obj X
  let W := F.mapTriangle.obj T
  have dist : W ∈ distTriang D := F.map_distinguished T (t.triangleLEGE_distinguished a i _ X)
  have : s.IsGE W.obj₃ i := lower _ i (t.isGE_truncGE_obj X i i)
  have : s.IsGE (W.obj₃⟦(-1:ℤ)⟧) (i+1) := s.isGE_shift W.obj₃ i (-1) (i+1) (by omega)
  have : s.IsGE W.obj₁ i := s.isGE₂ W.invRotate (inv_rot_of_distTriang _ dist) i
    (s.isGE_of_ge (W.obj₃⟦(-1:ℤ)⟧) i (i+1) (by omega)) h
  have : s.IsLE W.obj₁ a := upper _ a (t.isLE_truncLE_obj X a a)
  apply (t.isGE_iff_isZero_truncLE_obj a i (by dsimp [a]; omega) X).mpr
  exact reflects _ (s.isZero W.obj₁ a i (by dsimp [a]; omega))
end

variable (flat : ρ.Flat) (trR : HasVectorPerverseTruncations k m R)
    (trS : HasVectorPerverseTruncations k m S)
local notation "s" => vectorPerverseTStructure k m R trR
local notation "t" => vectorPerverseTStructure k m S trS

include flat trR trS in
/-- Flat finite-ring restriction preserves and reflects lower perversity
in every degree when the two truncation structures exist. -/
theorem vectorLowerOrthogonal_flatRestrict_iff (Y : (P S).FullSubcategory) (b : ℤ) :
    (vectorUpperCondition k m R b).rightOrthogonal ((U).obj Y) ↔
      (vectorUpperCondition k m S b).rightOrthogonal Y := by
  have upper (X : (P S).FullSubcategory) (i : ℤ) (h : (t).IsLE X i) : (s).IsLE ((U).obj X) i :=
    ((s).le_iff_isLE _ _).mp ((vectorUpperCondition_finiteRingRestrict_iff ρ k m X i).mpr (((t).le_iff_isLE _ _).mpr h))
  have lower (X : (P S).FullSubcategory) (i : ℤ) (h : (t).IsGE X i) : (s).IsGE ((U).obj X) i :=
    ((s).ge_iff_isGE _ _).mp (vectorLowerOrthogonal_flatRestrict ρ flat k m X (i-1) (((t).ge_iff_isGE _ _).mpr h))
  constructor
  · intro h
    have h' : (s).IsGE ((U).obj Y) (b+1) := ((s).ge_iff_isGE _ _).mp (by
      change (vectorUpperCondition k m R (b+1-1)).rightOrthogonal _
      simpa only [add_sub_cancel_right] using h)
    let : (U).CommShift ℤ := by unfold boundedConstructibleFiniteRingRestrict; infer_instance
    have : (U).IsTriangulated := by unfold boundedConstructibleFiniteRingRestrict; infer_instance
    have ge := reflectsLower (t) (s) (U) upper lower (boundedConstructibleFiniteRingRestrict_detectsZero ρ k m) Y (b+1) h'
    have hu : (vectorUpperCondition k m S (b+1-1)).rightOrthogonal Y := ((t).ge_iff_isGE _ _).mpr ge
    simpa only [add_sub_cancel_right] using hu
  · exact vectorLowerOrthogonal_flatRestrict ρ flat k m Y b

include flat trR trS in
/-- Membership in the finite-precision perverse heart can be tested
after forgetting scalars along a flat coefficient map. -/
theorem finiteMiddleSupport_flatRestrict_iff (Y : (P S).FullSubcategory) :
    finiteMiddleSupport k m R ((U).obj Y) ↔ finiteMiddleSupport k m S Y :=
  and_congr (vectorUpperCondition_finiteRingRestrict_iff ρ k m Y 0)
    (vectorLowerOrthogonal_flatRestrict_iff ρ k m flat trR trS Y (-1))

end DimensionGrowth.Fourier
