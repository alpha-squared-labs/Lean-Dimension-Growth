/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricConstructibleHom
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientFieldComposition
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierFreeInverseDescent
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierUniversalLevelMorphisms
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinaryInverseCriterion
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldRestrictionAdjunction

/-! Composition and conservativity of changing a finite coefficient field over
any ground field with finite Hom at each dyadic precision. -/
public noncomputable section
open CategoryTheory CategoryTheory.Preadditive CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Finiteness at a fixed precision suffices for compactness of compatible
isomorphisms and inverse morphisms. No uniform order bound is required. -/
class FiniteDyadicLevelHom (k : Type) [Field k] (m : ℕ) : Prop where
  finite (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] E]
    (n : ℕ) (X Y : (vectorBoundedConstructible k m (extensionIntegerLevel E n)).FullSubcategory) :
    Finite (X ⟶ Y)

instance finiteDyadicLevelHom_arithmetic (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (m : ℕ) :
    FiniteDyadicLevelHom k m :=
  ⟨extensionIntegerLevel_finiteHom k m⟩

instance finiteDyadicLevelHom_geometric (Ω : Type) [Field Ω] [IsAlgClosed Ω] [NeZero (2:Ω)] (m : ℕ) :
    FiniteDyadicLevelHom Ω m :=
  ⟨fun E _ n X Y ↦ geometric_finiteBoundedConstructibleHom Ω _ m (n+1) (extensionIntegerLevel_twoPow_zero E n) X Y⟩

variable (k : Type) [Field k] (m : ℕ) [FiniteDyadicLevelHom k m]
    {E F G : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] F] [FiniteDimensional ℚ_[2] G]
    (ef : E ≤ F) (fg : F ≤ G)
local notation "lat" K:arg => extensionBoundedLattices k m K
local notation "Q" K:arg => (binaryDenominators (lat K).FullSubcategory).Q
local notation "L" h:arg => extensionFieldChangeLattices k m h
local notation "H" h:arg => extensionFieldChangeRational k m h
local notation "sq" h:arg => extensionFieldChangeRationalSquare k m h

/-- Isomorphism of bounded universal lattices can be detected at each precision. -/
theorem dyadicLattice_iso_iff_levels (X Y : (lat E).FullSubcategory) :
    Nonempty (X ≅ Y) ↔ ∀ n, Nonempty (X.obj.level n ≅ Y.obj.level n) := by
  have finite (n : ℕ) : Finite (X.obj.level n ≅ Y.obj.level n) := by
    have := FiniteDyadicLevelHom.finite (k := k) (m := m) E n (X.obj.level n) (Y.obj.level n)
    exact Finite.of_injective Iso.hom (fun _ _ h ↦ Iso.ext h)
  rw [← CoefficientSystem.nonempty_iso_iff_levels_of_finite X.property.2 Y.property.2 finite]
  exact ⟨Nonempty.map (lat E).ι.mapIso,Nonempty.map (lat E).isoMk⟩

theorem dyadicLatticeFieldChange_comp (X : (lat E).FullSubcategory) :
    Nonempty ((L fg).obj ((L ef).obj X) ≅ (L (ef.trans fg)).obj X) :=
  (dyadicLattice_iso_iff_levels k m _ _).mpr (fun n ↦ ⟨(extensionLevelFlatExtendComp k m ef fg n).app (X.obj.level n)⟩)

theorem dyadicLatticeFieldChange_id (X : (lat E).FullSubcategory) :
    Nonempty ((L (le_refl E)).obj X ≅ X) :=
  (dyadicLattice_iso_iff_levels k m _ _).mpr (fun n ↦ ⟨(extensionLevelFlatExtendId k m E n).app (X.obj.level n)⟩)

/-- On any rational object a chain of two inclusions has the same
result up to isomorphism as the direct inclusion. -/
theorem dyadicRationalFieldChange_comp (Y : extensionRationalSystems k m E) :
    Nonempty ((H fg).obj ((H ef).obj Y) ≅ (H (ef.trans fg)).obj Y) := by
  let X := (Q E).objPreimage Y
  let e := (Q E).objObjPreimageIso Y
  obtain ⟨v⟩ := dyadicLatticeFieldChange_comp k m ef fg X
  exact ⟨(H fg).mapIso ((H ef).mapIso e.symm ≪≫ (sq ef).app X) ≪≫ (sq fg).app _ ≪≫
    (Q G).mapIso v ≪≫ ((sq (ef.trans fg)).app X).symm ≪≫ (H (ef.trans fg)).mapIso e⟩

/-- Changing to the same field fixes the rational isomorphism class. -/
theorem dyadicRationalFieldChange_id (Y : extensionRationalSystems k m E) :
    Nonempty ((H (le_refl E)).obj Y ≅ Y) := by
  let X := (Q E).objPreimage Y
  let e := (Q E).objObjPreimageIso Y
  obtain ⟨v⟩ := dyadicLatticeFieldChange_id k m X
  exact ⟨(H (le_refl E)).mapIso e.symm ≪≫ (sq (le_refl E)).app X ≪≫ (Q E).mapIso v ≪≫ e⟩

local notation "ev" K:arg n:arg => (lat K).ι ⋙ CoefficientSystem.evaluation (R := extensionLatticeRestrict k m K) n

/-- A compatible return arrow up to c descends to the original lattice,
with the same c, for every finite coefficient extension, including ramified ones. -/
theorem dyadicLattice_inverse_up_to {X Y : (lat E).FullSubcategory} (f : X ⟶ Y) (c : ℕ)
    (g : (L ef).obj Y ⟶ (L ef).obj X) (left : (L ef).map f ≫ g = c • 𝟙 _) (right : g ≫ (L ef).map f = c • 𝟙 _) :
    ∃ v : Y ⟶ X, f ≫ v = c • 𝟙 _ ∧ v ≫ f = c • 𝟙 _ := by
  have level (n : ℕ) : ∃ v : Y.obj.level n ⟶ X.obj.level n,
      f.hom.app n ≫ v = c • 𝟙 _ ∧ v ≫ f.hom.app n = c • 𝟙 _ := by
    apply extensionLevel_inverse_up_to k m ef n (f.hom.app n) c (g.hom.app n)
    · change (ev F n).map ((L ef).map f) ≫ (ev F n).map g = c • 𝟙 ((ev F n).obj ((L ef).obj X))
      rw [←Functor.map_comp,left,Functor.map_nsmul,(ev F n).map_id]
    · change (ev F n).map g ≫ (ev F n).map ((L ef).map f) = c • 𝟙 ((ev F n).obj ((L ef).obj Y))
      rw [←Functor.map_comp,right,Functor.map_nsmul,(ev F n).map_id]
  obtain ⟨v,hv,vh⟩ := CoefficientSystem.exists_map_of_level_inverse_up_to X.property.2 Y.property.2 f.hom c
    (fun n ↦ FiniteDyadicLevelHom.finite (k := k) (m := m) E n _ _) level
  refine ⟨(lat E).homMk v,(lat E).ι.map_injective ?_,(lat E).ι.map_injective ?_⟩
  · rw [Functor.map_comp,Functor.map_nsmul,(lat E).ι.map_id]
    exact hv
  · rw [Functor.map_comp,Functor.map_nsmul,(lat E).ι.map_id]
    exact vh

/-- A morphism of rational systems invertible over an extension already
has a two-sided inverse over its original finite coefficient field. -/
instance dyadicRationalFieldChange_reflectsIsomorphisms : (H ef).ReflectsIsomorphisms := by
  apply binaryLocalization_reflectsIso_of_integral (H ef)
  intro X Y f hf
  let e := extensionFieldChangeRationalSquare k m ef
  have h : (Q F).map ((L ef).map f) = e.inv.app X ≫ (H ef).map ((Q E).map f) ≫ e.hom.app Y := by
    have nat := e.hom.naturality f
    change (H ef).map ((Q E).map f) ≫ e.hom.app Y = e.hom.app X ≫ (Q F).map ((L ef).map f) at nat
    rw [nat,e.inv_hom_id_app_assoc]
  have hi : IsIso ((Q F).map ((L ef).map f)) := by rw [h]; infer_instance
  obtain ⟨d,g,l,r⟩ := (binaryLocalization_isIso_iff ((L ef).map f)).mp hi
  obtain ⟨v,lv,rv⟩ := dyadicLattice_inverse_up_to k m ef f (2^d) g l r
  exact (binaryLocalization_isIso_iff f).mpr ⟨d,v,lv,rv⟩

/-- The same reflection applies to morphisms in the rational middle subcategories. -/
instance dyadicMiddleCoefficientExtension_reflectsIsomorphisms :
    (rationalMiddleCoefficientExtension k m ef).ReflectsIsomorphisms := by
  let M := extensionRationalMiddle k m F
  let N := extensionRationalMiddle k m E
  refine ⟨fun {X Y} f hf ↦ ?_⟩
  have : IsIso ((H ef).map (N.ι.map f)) := M.ι.map_isIso ((rationalMiddleCoefficientExtension k m ef).map f)
  have := isIso_of_reflects_iso (N.ι.map f) (H ef)
  exact isIso_of_reflects_iso f N.ι

end DimensionGrowth.Fourier
