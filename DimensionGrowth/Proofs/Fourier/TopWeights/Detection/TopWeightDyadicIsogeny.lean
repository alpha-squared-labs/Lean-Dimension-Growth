/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Composition and additive functoriality for integral comparisons
that become invertible after inverting two. -/
public section
open CategoryTheory
namespace DimensionGrowth.Deligne
set_option autoImplicit false

/-- An isogeny with a common dyadic exponent for the two composites. -/
@[expose] def DyadicallyIsogenous {C : Type*} [Category* C] [Preadditive C] (A T : C) : Prop :=
  ∃ (n : ℕ) (a : A ⟶ T) (b : T ⟶ A), a ≫ b = (2^n : ℕ) • 𝟙 A ∧ b ≫ a = (2^n : ℕ) • 𝟙 T

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D] {A T V : C}

theorem DyadicallyIsogenous.of_iso (e : A ≅ T) : DyadicallyIsogenous A T :=
  ⟨0,e.hom,e.inv,by simp,by simp⟩

theorem DyadicallyIsogenous.trans (u : DyadicallyIsogenous A T) (v : DyadicallyIsogenous T V) : DyadicallyIsogenous A V := by
  obtain ⟨n,a,b,ab,ba⟩ := u
  obtain ⟨m,c,d,cd,dc⟩ := v
  refine ⟨m+n,a ≫ c,d ≫ b,?_,?_⟩
  · simp only [Category.assoc]
    rw [←Category.assoc c d b,cd,Preadditive.nsmul_comp,Category.id_comp,Preadditive.comp_nsmul,ab,smul_smul,pow_add]
  · simp only [Category.assoc]
    rw [←Category.assoc b a c,ba,Preadditive.nsmul_comp,Category.id_comp,Preadditive.comp_nsmul,dc,smul_smul,pow_add,mul_comm]

theorem DyadicallyIsogenous.map (u : DyadicallyIsogenous A T) (F : C ⥤ D) [F.Additive] : DyadicallyIsogenous (F.obj A) (F.obj T) := by
  obtain ⟨n,a,b,ab,ba⟩ := u
  exact ⟨n,F.map a,F.map b,by rw [←F.map_comp,ab,F.map_nsmul,F.map_id],by rw [←F.map_comp,ba,F.map_nsmul,F.map_id]⟩


end DimensionGrowth.Deligne
