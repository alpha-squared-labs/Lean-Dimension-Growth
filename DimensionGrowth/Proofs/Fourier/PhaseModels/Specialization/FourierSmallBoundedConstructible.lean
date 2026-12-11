/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSmallConstructibleSheaves
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleHomDevissage
import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseTriangles
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation
import Mathlib.CategoryTheory.ObjectProperty.Small

/-! The isomorphism classes of bounded constructible complexes are small.
At a fixed cohomological window the top truncation triangle is determined,
up to isomorphism, by the two ends and its connecting morphism. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  Stacks.EtaleCohomology TopologicalSpace
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
universe w

/-- The possible middle vertices of extension triangles form an essentially
small family when both end families and the connecting Hom sets are small. -/
theorem essentiallySmall_extensionTriangles {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ i : ℤ, (shiftFunctor C i).Additive] [Pretriangulated C] (P Q : ObjectProperty C)
    [ObjectProperty.EssentiallySmall.{w} P] [ObjectProperty.EssentiallySmall.{w} Q]
    (hom : ∀ (x y : C), P x → Q y → Small.{w} (y ⟶ x⟦(1:ℤ)⟧)) :
    ObjectProperty.EssentiallySmall.{w} (P.extensionProduct Q) := by
  obtain ⟨P₀,_,hp,sp⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{w} P
  obtain ⟨Q₀,_,hq,sq⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{w} Q
  have le : P.extensionProduct Q ≤ P₀.extensionProduct Q₀ := by
    calc
      _ ≤ P₀.isoClosure.extensionProduct Q₀.isoClosure :=
        (ObjectProperty.monotone_extensionProduct_left _ sp).trans (ObjectProperty.monotone_extensionProduct_right _ sq)
      _ = _ := by rw [ObjectProperty.extensionProduct_isoClosure_left,ObjectProperty.extensionProduct_isoClosure_right]
  let D := Σ x : Subtype P₀, Σ y : Subtype Q₀, y.val ⟶ x.val⟦(1:ℤ)⟧
  have (x : Subtype P₀) (y : Subtype Q₀) : Small.{w} (y.val ⟶ x.val⟦(1:ℤ)⟧) := hom _ _ (hp _ x.property) (hq _ y.property)
  have : Small.{w} D := by dsimp only [D]; infer_instance
  choose mid f g dist using fun d : D ↦ distinguished_cocone_triangle₂ d.2.2
  refine ⟨ObjectProperty.ofObj mid,inferInstance,fun X hX ↦ ?_⟩
  obtain ⟨Y,Z,F,G,H,hT,hY,hZ⟩ := le _ hX
  let d : D := ⟨⟨Y,hY⟩,⟨Z,hZ⟩,H⟩
  let e := isoTriangleOfIso₁₃ _ _ hT (dist d) (Iso.refl _) (Iso.refl _) (by simp [d])
  exact ⟨mid d,⟨d⟩,⟨Triangle.π₂.mapIso e⟩⟩

variable (k : Type) [Field k] (m : ℕ) (A : Type) [CommRing A] [Finite A]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "Sh" => EtaleModules.{0,0} A (V)
local notation "Dplus" => DerivedCategory.Plus (Sh)
local notation "P" => IsConstructibleEtaleModule.{0,0} A (X := V)
local notation "B" => vectorBoundedConstructible k m A
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (Sh) i
local notation "S" i:arg => DerivedCategory.Plus.singleFunctor (Sh) i
local notation "O" => DerivedCategory.Plus.TStructure.t (C := Sh)

private abbrev window (a : ℤ) (n : ℕ) : ObjectProperty (Dplus) := fun X ↦
  X.IsGE a ∧ X.IsLE (a+n) ∧ ∀ i : ℤ, (P) ((H i).obj X)
local notation "W" => window k m A

omit [Finite A] in
private theorem bounded_of_window (a : ℤ) (n : ℕ) : W a n ≤ (B) := fun _ h ↦
  ⟨⟨⟨a,(DerivedCategory.Plus.isGE_iff ..).mp h.1⟩,⟨a+n,(DerivedCategory.Plus.isLE_iff ..).mp h.2.1⟩⟩,h.2.2⟩

private theorem smallSingleWindow (a : ℤ) : ObjectProperty.EssentiallySmall.{0} (W a 0) := by
  have := essentiallySmall_constructibleEtaleModules A (V)
  let e := equivSmallModel.{0} (P).FullSubcategory
  let atDegree (i : SmallModel.{0} (P).FullSubcategory) := (S a).obj (e.inverse.obj i).obj
  refine ⟨ObjectProperty.ofObj atDegree,inferInstance,fun X h ↦ ?_⟩
  have : X.IsGE a := h.1
  have : X.IsLE a := by simpa using h.2.1
  obtain ⟨F,⟨s⟩⟩ := DerivedCategory.Plus.exists_iso_singleFunctor_obj_of_isGE_of_isLE X a
  let Y : (P).FullSubcategory := ⟨F,(P).prop_of_iso
    ((H a).mapIso s ≪≫ (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso a).app F) (h.2.2 a)⟩
  let i := e.functor.obj Y
  exact ⟨atDegree i,⟨i⟩,⟨s ≪≫ (S a).mapIso ((P).ι.mapIso (e.unitIso.app Y))⟩⟩

private theorem smallWindow (ext : HasFiniteConstructibleExt k m A) (a : ℤ) (n : ℕ) :
    ObjectProperty.EssentiallySmall.{0} (W a n) := by
  induction n with
  | zero => exact smallSingleWindow k m A a
  | succ n ih =>
    let c := a+(n:ℤ)
    have := smallSingleWindow k m A (c+1)
    have := essentiallySmall_extensionTriangles (W a n) (W (c+1) 0) (fun x y hx hy ↦ by
      let X : (B).FullSubcategory := ⟨x,bounded_of_window k m A a n x hx⟩
      let Y : (B).FullSubcategory := ⟨y,bounded_of_window k m A (c+1) 0 y hy⟩
      let X₁ : (B).FullSubcategory := ⟨x⟦(1:ℤ)⟧,(B).le_shift (1:ℤ) x X.property⟩
      have : Finite (Y ⟶ X₁) := finiteHom_boundedConstructible_of_sheafExt k m A ext Y X₁
      have : Finite (y ⟶ x⟦(1:ℤ)⟧) := Finite.of_surjective ((B).ι.map : (Y ⟶ X₁) → _) (B).ι.map_surjective
      infer_instance)
    refine ObjectProperty.EssentiallySmall.of_le (Q := (W a n).extensionProduct (W (c+1) 0)) (fun K h ↦ ?_)
    have : K.IsGE a := h.1
    have : K.IsLE (c+1) := by simpa [c,add_assoc] using h.2.1
    let t := ((O).triangleLEGT c).obj K
    refine ⟨_,_,t.mor₁,t.mor₂,t.mor₃,(O).triangleLEGT_distinguished c K,?_,?_⟩
    · refine ⟨inferInstanceAs (((O).truncLE c).obj K |>.IsGE a),inferInstanceAs (((O).truncLE c).obj K |>.IsLE c),fun i ↦ ?_⟩
      by_cases hi : i ≤ c
      · have := DerivedCategory.Plus.isIso_homologyMap_truncLEι_app K i c hi
        exact (P).prop_of_iso (asIso ((H i).map (((O).truncLEι c).app K))).symm (h.2.2 i)
      · exact (P).prop_of_isZero (DerivedCategory.Plus.isZero_homology_truncLE_obj K i c (by omega))
    · refine ⟨inferInstanceAs (((O).truncGT c).obj K |>.IsGE (c+1)),?_,fun i ↦ ?_⟩
      · simpa using (inferInstanceAs (((O).truncGT c).obj K |>.IsLE (c+1)))
      by_cases hi : c < i
      · have := DerivedCategory.Plus.isIso_homologyMap_truncGTπ_app K i c hi
        exact (P).prop_of_iso (asIso ((H i).map (((O).truncGTπ c).app K))) (h.2.2 i)
      · exact (P).prop_of_isZero (DerivedCategory.Plus.isZero_homology_truncGT_obj K i c (by omega))

/-- The actual bounded constructible category admits a model in `Type`,
provided ordinary sheaf Ext is finite. No uniform amplitude is imposed. -/
theorem essentiallySmall_boundedConstructible_of_sheafExt (ext : HasFiniteConstructibleExt k m A) :
    EssentiallySmall.{0} (B).FullSubcategory := by
  have (a : ℤ) (n : ℕ) := smallWindow k m A ext a n
  have smallB : ObjectProperty.EssentiallySmall.{0} (B) := by
    apply ObjectProperty.EssentiallySmall.of_le (Q := ⨆ a : ℤ, ⨆ n : ℕ, W a n)
    rintro X ⟨⟨⟨a,lo⟩,⟨b,hi⟩⟩,hc⟩
    apply (le_iSup₂ (f := fun i : ℤ ↦ fun j : ℕ ↦ W i j) a (b-a).toNat) X
    exact ⟨(DerivedCategory.Plus.isGE_iff ..).mpr lo,(DerivedCategory.Plus.isLE_iff ..).mpr (fun i h ↦ hi i (by omega)),hc⟩
  obtain ⟨D,_,_,rep⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{0} (B)
  refine (essentiallySmall_iff _).mpr ⟨small_of_injective_of_exists (fun d : Subtype D ↦ toSkeleton d.val) (B).ι.mapSkeleton_injective ?_,?_⟩
  · intro x
    let X := (fromSkeleton _).obj x
    obtain ⟨Y,hY,⟨i⟩⟩ := rep _ X.property
    exact ⟨⟨Y,hY⟩,congr_toSkeleton_of_iso i.symm⟩
  · constructor
    intro X Y
    have := finiteHom_boundedConstructible_of_sheafExt k m A ext X Y
    infer_instance

end DimensionGrowth.Fourier
