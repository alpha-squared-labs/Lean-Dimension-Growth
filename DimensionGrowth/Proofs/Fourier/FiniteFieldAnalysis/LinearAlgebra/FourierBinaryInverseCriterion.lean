/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalMorphisms

/-! Detecting invertibility after inverting two by a two-sided inverse
with one common integral denominator. -/
public noncomputable section
open CategoryTheory CategoryTheory.Preadditive CategoryTheory.Limits
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {C : Type*} [Category* C] [Preadditive C]
local notation "Q" => (binaryDenominators C).Q

/-- An integral arrow becomes invertible precisely when both composites
with one return arrow are the same power of two on their respective objects. -/
theorem binaryLocalization_isIso_iff {X Y : C} (f : X ⟶ Y) :
    IsIso ((Q).map f) ↔ ∃ (d : ℕ) (g : Y ⟶ X),
      f ≫ g = (2^d : ℕ) • 𝟙 X ∧ g ≫ f = (2^d : ℕ) • 𝟙 Y := by
  constructor
  · intro iso
    obtain ⟨n,g,hg⟩ := binaryLocalization_clear C (inv ((Q).map f))
    have left : (Q).map (f ≫ g) = (Q).map ((2^n : ℕ) • 𝟙 X) := by
      rw [Functor.map_comp,←hg,comp_nsmul,IsIso.hom_inv_id,Functor.map_nsmul,(Q).map_id]
    have right : (Q).map (g ≫ f) = (Q).map ((2^n : ℕ) • 𝟙 Y) := by
      rw [Functor.map_comp,←hg,nsmul_comp,IsIso.inv_hom_id,Functor.map_nsmul,(Q).map_id]
    obtain ⟨i,hi⟩ := (binaryLocalization_map_eq_iff C _ _).mp left
    obtain ⟨j,hj⟩ := (binaryLocalization_map_eq_iff C _ _).mp right
    refine ⟨i+j+n,(2^(i+j) : ℕ) • g,?_,?_⟩
    · rw [comp_nsmul,pow_add 2 (i+j) n,mul_smul,show i+j=j+i by omega,pow_add 2 j i,mul_smul,mul_smul,hi]
    · rw [nsmul_comp,pow_add 2 (i+j) n,mul_smul,pow_add 2 i j,mul_smul,mul_smul,hj]
  · rintro ⟨d,g,left,right⟩
    obtain ⟨v,hv⟩ := (binaryLocalization_smul_bijective C ((Q).obj Y) ((Q).obj X) d).surjective ((Q).map g)
    change (2^d : ℕ) • v = (Q).map g at hv
    refine ⟨v,(binaryLocalization_smul_bijective C _ _ d).injective ?_,(binaryLocalization_smul_bijective C _ _ d).injective ?_⟩
    · rw [←comp_nsmul,hv,←Functor.map_comp,left,Functor.map_nsmul,(Q).map_id]
    · rw [←nsmul_comp,hv,←Functor.map_comp,right,Functor.map_nsmul,(Q).map_id]

/-- Reflecting invertibility of the integral numerators suffices to
reflect invertibility of every map in the rational category. -/
theorem binaryLocalization_reflectsIso_of_integral {D : Type*} [Category* D] [Preadditive D]
    (H : (binaryDenominators C).Localization ⥤ D) [H.Additive]
    (detect : ∀ {X Y : C} (f : X ⟶ Y), IsIso (H.map ((Q).map f)) → IsIso ((Q).map f)) :
    H.ReflectsIsomorphisms := by
  refine ⟨fun {X Y} u iso ↦ ?_⟩
  obtain ⟨X,rfl⟩ : ∃ A : C, (Q).obj A = X := ⟨_,Localization.Construction.objEquiv_apply_symm_apply _ X⟩
  obtain ⟨Y,rfl⟩ : ∃ B : C, (Q).obj B = Y := ⟨_,Localization.Construction.objEquiv_apply_symm_apply _ Y⟩
  obtain ⟨n,f,eq⟩ := binaryLocalization_clear C u
  let s := ((2^n : ℕ) • 𝟙 Y)
  have es : IsIso ((Q).map s) := Localization.inverts (Q) _ _ (binaryDenominators.power Y n)
  have h : u ≫ (Q).map s = (Q).map f := by simpa [s,Functor.map_nsmul,comp_nsmul] using eq
  have : IsIso (H.map ((Q).map f)) := by rw [←h,Functor.map_comp]; infer_instance
  have a := detect f this
  have : IsIso (u ≫ (Q).map s) := h.symm ▸ a
  exact IsIso.of_isIso_comp_right u ((Q).map s)

end DimensionGrowth.Fourier
