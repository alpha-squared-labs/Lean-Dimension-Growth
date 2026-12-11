/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierFreeCoefficientSplitting
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientHeartExtension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportRestrictScalarsTrace
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryPlusNatIso

/-! Descent of a two-sided inverse up to a prescribed integer along a
positive-rank finite free extension of coefficient rings. -/
public noncomputable section
open CategoryTheory CategoryTheory.Preadditive CategoryTheory.Limits AlgebraicGeometry
  Stacks.EtaleCohomology Stacks.DerivedFunctor
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard comp_preservesFiniteLimits comp_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

private theorem derivedRetraction {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (T : A ⥤ B) (U : B ⥤ A)
    [T.Additive] [U.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U] (a : 𝟭 A ⟶ T ⋙ U) (b : T ⋙ U ⟶ 𝟭 A)
    (ret : a ≫ b = 𝟙 _) :
    ∃ (i : 𝟭 (DerivedCategory A) ⟶ T.mapDerivedCategory ⋙ U.mapDerivedCategory)
      (p : T.mapDerivedCategory ⋙ U.mapDerivedCategory ⟶ 𝟭 _), i ≫ p = 𝟙 _ := by
  let e := Functor.mapDerivedCategoryIdIso A
  let d := Functor.mapDerivedCategoryCompIso T U
  have h : mapDerivedNatTrans a ≫ mapDerivedNatTrans b = 𝟙 _ := by
    rw [←mapDerivedNatTrans_comp,ret,mapDerivedNatTrans_id]
  exact ⟨e.inv ≫ mapDerivedNatTrans a ≫ d.inv,d.hom ≫ mapDerivedNatTrans b ≫ e.hom,
    by simp only [Category.assoc,Iso.inv_hom_id_assoc,←Category.assoc (mapDerivedNatTrans a),h,
        Category.id_comp,Iso.inv_hom_id]⟩

private theorem retract_inverse_up_to {D : Type*} [Category* D] [Preadditive D] (G : D ⥤ D)
    (u : 𝟭 D ⟶ G) (v : G ⟶ 𝟭 D) (uv : u ≫ v = 𝟙 _) {X Y : D} (f : X ⟶ Y) (c : ℕ)
    (q : G.obj Y ⟶ G.obj X) (l : G.map f ≫ q = c • 𝟙 _) (r : q ≫ G.map f = c • 𝟙 _) :
    ∃ g : Y ⟶ X, f ≫ g = c • 𝟙 _ ∧ g ≫ f = c • 𝟙 _ := by
  have comp (Z : D) : u.app Z ≫ v.app Z = 𝟙 Z := congr_app uv Z
  have uf : f ≫ u.app Y = u.app X ≫ G.map f := u.naturality f
  have vf : v.app X ≫ f = G.map f ≫ v.app Y := (v.naturality f).symm
  refine ⟨u.app Y ≫ q ≫ v.app X,?_,?_⟩
  · rw [←Category.assoc,uf,Category.assoc,←Category.assoc (G.map f),l,nsmul_comp,Category.id_comp,comp_nsmul,comp]
  · rw [Category.assoc,Category.assoc,vf,←Category.assoc q,r,nsmul_comp,Category.id_comp,comp_nsmul,comp]

variable (k : Type) [Field k] (m : ℕ) {E F : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F] (ef : E ≤ F) (n : ℕ)
local notation "A" K:arg => extensionIntegerLevel K n
local notation "P" K:arg => vectorBoundedConstructible k m K
local notation "i" => extensionLevelInclusion ef n
local notation "flat" => (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (extensionLevelInclusion_faithfullyFlat ef n)).1
local notation "L" => boundedConstructibleFlatExtend (i) (flat) k m

/-- The return arrow descends with the identical multiplier at this
precision; its choice does not enter the statement. -/
theorem extensionLevel_inverse_up_to {X Y : (P (A E)).FullSubcategory} (f : X ⟶ Y) (c : ℕ)
    (g : (L).obj Y ⟶ (L).obj X) (left : (L).map f ≫ g = c • 𝟙 _) (right : g ≫ (L).map f = c • 𝟙 _) :
    ∃ v : Y ⟶ X, f ≫ v = c • 𝟙 _ ∧ v ≫ f = c • 𝟙 _ := by
  let := (i).toAlgebra
  obtain ⟨d,⟨j⟩,⟨basis⟩⟩ := extensionLevelInclusion_positiveBasis ef n
  let V := Spec (.of (MvPolynomial (Fin m) k))
  let T := etaleModuleExtendScalars (i) V
  let U := etaleModuleRestrictScalars (i) V
  let adj := etaleModuleExtendScalarsAdj (i) V
  have : T.IsLeftAdjoint := adj.isLeftAdjoint
  have : T.Additive := adj.left_adjoint_additive
  have : PreservesFiniteLimits T := flatEtaleExtendScalars_preservesFiniteLimits _ (flat) V
  obtain ⟨a,b,ret,_⟩ := exists_freeCoefficientSplitting basis V
  obtain ⟨u,v,uv⟩ := derivedRetraction T U (a j) (b j) (ret j)
  let J (S : Type) [CommRing S] [Finite S] := (P S).ι ⋙ DerivedCategory.Plus.ι
  let K := J (A E)
  let Z := J (A F)
  let G := T.mapDerivedCategory ⋙ U.mapDerivedCategory
  let q := U.mapDerivedCategory.map (Z.map g)
  have l : G.map (K.map f) ≫ q = c • 𝟙 _ := by
    change (Z ⋙ U.mapDerivedCategory).map ((L).map f) ≫ (Z ⋙ U.mapDerivedCategory).map g = _
    rw [←Functor.map_comp,left,Functor.map_nsmul,(Z ⋙ U.mapDerivedCategory).map_id]
    rfl
  have r : q ≫ G.map (K.map f) = c • 𝟙 _ := by
    change (Z ⋙ U.mapDerivedCategory).map g ≫ (Z ⋙ U.mapDerivedCategory).map ((L).map f) = _
    rw [←Functor.map_comp,right,Functor.map_nsmul,(Z ⋙ U.mapDerivedCategory).map_id]
    rfl
  obtain ⟨w,hw,wh⟩ := retract_inverse_up_to G u v uv (K.map f) c q l r
  exact ⟨K.preimage w,K.map_injective (by rw [K.map_comp,K.map_preimage,K.map_nsmul,K.map_id,hw]),
    K.map_injective (by rw [K.map_comp,K.map_preimage,K.map_nsmul,K.map_id,wh])⟩

end DimensionGrowth.Fourier
