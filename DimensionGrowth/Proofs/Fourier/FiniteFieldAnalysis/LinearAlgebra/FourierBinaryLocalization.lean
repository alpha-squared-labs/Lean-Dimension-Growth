/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism
public import Mathlib.CategoryTheory.Simple

/-! Inverting multiplication by 2 on objects of a preadditive category.
The morphisms are fractions with a single power of 2 as denominator. -/
public noncomputable section
open CategoryTheory CategoryTheory.Preadditive CategoryTheory.Limits
namespace DimensionGrowth.Fourier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- Central denominators on a coefficient lattice. -/
inductive binaryDenominators : MorphismProperty C
  | power (X : C) (n : ℕ) : binaryDenominators ((2^n : ℕ) • 𝟙 X)

local notation "W" => binaryDenominators C

instance binaryDenominators_hasLeftCalculus : (W).HasLeftCalculusOfFractions where
  id_mem X := by simpa using binaryDenominators.power (C := C) X 0
  comp_mem f g hf hg := by
    obtain ⟨X,i⟩ := hf
    obtain ⟨_,j⟩ := hg
    simpa only [nsmul_comp,Category.id_comp,smul_smul,pow_add] using binaryDenominators.power (C := C) _ (i+j)
  exists_leftFraction {X Y} φ := by
    obtain ⟨s,hs,f⟩ := φ
    obtain ⟨_,n⟩ := hs
    exact ⟨⟨f,_,binaryDenominators.power (C := C) _ n⟩,by simp [comp_nsmul,nsmul_comp]⟩
  ext {_ _ _} f g s hs eq := by
    obtain ⟨_,n⟩ := hs
    refine ⟨_,_,binaryDenominators.power (C := C) _ n,?_⟩
    simpa only [nsmul_comp,comp_nsmul,Category.id_comp,Category.comp_id] using eq

/-- Equality in the localized category detects precisely a common binary
power annihilating the difference of the two lattice morphisms. -/
theorem binaryLocalization_map_eq_iff {X Y : C} (f g : X ⟶ Y) :
    (W).Q.map f = (W).Q.map g ↔ ∃ n : ℕ, (2^n : ℕ) • f = (2^n : ℕ) • g := by
  rw [MorphismProperty.map_eq_iff_postcomp (W).Q (W)]
  constructor
  · rintro ⟨_,s,⟨_,n⟩,h⟩
    exact ⟨n,by simpa [comp_nsmul] using h⟩
  · rintro ⟨n,h⟩
    exact ⟨_,_,binaryDenominators.power (C := C) Y n,by simpa [comp_nsmul] using h⟩

/-- An additive functor carries powers of 2 on the identity to the
same powers on the image object. -/
@[expose] def binaryLocalizer {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    LocalizerMorphism (W) (binaryDenominators D) where
  functor := F
  map _ _ f h := by
    change binaryDenominators D (F.map f)
    cases h
    rename_i n
    rw [F.map_nsmul, F.map_id]
    exact .power _ n

variable {C}
/-- An additive equivalence induces an equivalence after inverting 2. -/
@[expose] def binaryLocalizedEquivalence {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D)
    [F.IsEquivalence] [F.Additive] : (binaryDenominators C).Localization ≌ (binaryDenominators D).Localization := by
  let Φ := binaryLocalizer C F
  have : Φ.functor.IsEquivalence := inferInstanceAs F.IsEquivalence
  have : Φ.IsLocalizedEquivalence := by
    apply LocalizerMorphism.IsLocalizedEquivalence.of_equivalence
    change binaryDenominators D ≤ (binaryDenominators C).map F
    intro Y Z g hg
    cases hg with
    | power Y n =>
      let X := F.objPreimage Y
      let e := F.objObjPreimageIso Y
      refine ⟨X,X,_,binaryDenominators.power (C := C) X n,⟨Arrow.isoMk e e ?_⟩⟩
      change e.hom ≫ ((2^n : ℕ) • 𝟙 Y) = F.map ((2^n : ℕ) • 𝟙 X) ≫ e.hom
      simp [Functor.map_nsmul,nsmul_comp,comp_nsmul]
  exact (Φ.localizedFunctor (binaryDenominators C).Q (binaryDenominators D).Q).asEquivalence

/-- Comparison of the localized equivalence on lattices with its integral model. -/
def binaryLocalizedEquivalenceComparison {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D)
    [F.IsEquivalence] [F.Additive] :
    (binaryDenominators C).Q ⋙ (binaryLocalizedEquivalence F).functor ≅ F ⋙ (binaryDenominators D).Q :=
  Localization.Lifting.iso _ (binaryDenominators C) ((binaryLocalizer C F).functor ⋙ _)
    ((binaryLocalizer C F).localizedFunctor _ _)

end DimensionGrowth.Fourier
