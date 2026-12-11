/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-! Inverse coefficient systems with semilinear transitions. Equivalences
at each level commuting naturally with scalar restriction induce an
equivalence on systems and their compatible morphisms. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
variable (R : ∀ n, C n ⥤ C (n+1))

/-- A system has a map from each level to the scalar restriction of its predecessor. -/
structure CoefficientSystem where
  level (n : ℕ) : C n
  transition (n : ℕ) : level (n+1) ⟶ (R n).obj (level n)

namespace CoefficientSystem
variable {R}

/-- Morphisms respect the transition maps before restriction to a common coefficient ring. -/
@[ext] structure Hom (X Y : CoefficientSystem R) where
  app (n : ℕ) : X.level n ⟶ Y.level n
  naturality (n : ℕ) : X.transition n ≫ (R n).map (app n) = app (n+1) ≫ Y.transition n

instance : Category (CoefficientSystem R) where
  Hom := Hom
  id X := ⟨fun _ ↦ 𝟙 _,fun _ ↦ by simp⟩
  comp f g := ⟨fun n ↦ f.app n ≫ g.app n,fun n ↦ by
    rw [Functor.map_comp,← Category.assoc,f.naturality,Category.assoc,g.naturality,Category.assoc]⟩

instance [∀ n, HasZeroMorphisms (C n)] [∀ n, (R n).PreservesZeroMorphisms] :
    HasZeroMorphisms (CoefficientSystem R) where
  zero X Y := ⟨⟨fun _ ↦ 0,fun n ↦ by simp⟩⟩
  comp_zero f Z := Hom.ext (by funext n; exact CategoryTheory.Limits.comp_zero)
  zero_comp X {Y Z} f := Hom.ext (by funext n; exact CategoryTheory.Limits.zero_comp)

/-- Evaluation of a semilinear system at one precision. -/
@[expose] def evaluation (n : ℕ) : CoefficientSystem R ⥤ C n where
  obj X := X.level n
  map f := f.app n

/-- A levelwise isomorphism compatible with the transition maps is an isomorphism of systems. -/
def isoMk {X Y : CoefficientSystem R} (e : ∀ n, X.level n ≅ Y.level n)
    (w : ∀ n, X.transition n ≫ (R n).map (e n).hom = (e (n+1)).hom ≫ Y.transition n) : X ≅ Y where
  hom := ⟨fun n ↦ (e n).hom,w⟩
  inv := ⟨fun n ↦ (e n).inv,fun n ↦ by
    rw [← cancel_epi (e (n+1)).hom,← Category.assoc,← w,Category.assoc,
      ← Functor.map_comp,Iso.hom_inv_id,Functor.map_id,Category.comp_id,Iso.hom_inv_id_assoc]⟩

  hom_inv_id := Hom.ext (by funext n; exact (e n).hom_inv_id)
  inv_hom_id := Hom.ext (by funext n; exact (e n).inv_hom_id)

variable (R) (F : ∀ n, C n ⥤ C n) (s : ∀ n, R n ⋙ F (n+1) ≅ F n ⋙ R n)

/-- The induced transform uses the given natural comparison on every transition. -/
@[expose] def transform : CoefficientSystem R ⥤ CoefficientSystem R where
  obj X := ⟨fun n ↦ (F n).obj (X.level n),
    fun n ↦ (F (n+1)).map (X.transition n) ≫ (s n).hom.app (X.level n)⟩
  map f := ⟨fun n ↦ (F n).map (f.app n),fun n ↦ by
    have h := (s n).hom.naturality (f.app n)
    dsimp only [Functor.comp_map] at h
    rw [Category.assoc,← h,← Category.assoc,← Functor.map_comp,f.naturality,
      Functor.map_comp,Category.assoc]⟩
  map_id _ := Hom.ext (by funext n; exact (F n).map_id _)
  map_comp _ _ := Hom.ext (by funext n; exact (F n).map_comp _ _)

/-- Compatible morphisms lift uniquely, and compatible targets have compatible
preimages, whenever every level functor is an equivalence. -/
theorem transform_isEquivalence [∀ n, (F n).IsEquivalence] : (transform R F s).IsEquivalence := by
  let G := transform R F s
  have : G.Faithful := ⟨fun {X Y} {f g} h ↦ Hom.ext (by
    funext n; exact (F n).map_injective (congrArg (fun p : G.obj X ⟶ G.obj Y ↦ p.app n) h))⟩
  have : G.Full := ⟨fun {X Y} g ↦ by
    refine ⟨⟨fun n ↦ (F n).preimage (g.app n),fun n ↦ ?_⟩, Hom.ext (by funext n; exact (F n).map_preimage _)⟩
    apply (F (n+1)).map_injective
    apply (cancel_mono ((s n).hom.app (Y.level n))).mp
    have h := (s n).hom.naturality ((F n).preimage (g.app n))
    dsimp only [Functor.comp_map] at h
    rw [Functor.map_preimage] at h
    rw [Functor.map_comp,Functor.map_comp,Category.assoc,h,Functor.map_preimage,Category.assoc]
    simpa only [G,transform,Category.assoc] using g.naturality n⟩
  have : G.EssSurj := ⟨fun Y ↦ by
    let X n := (F n).objPreimage (Y.level n)
    let e n := (F n).objObjPreimageIso (Y.level n)
    let u n : X (n+1) ⟶ (R n).obj (X n) := (F (n+1)).preimage
      ((e (n+1)).hom ≫ Y.transition n ≫ (R n).map (e n).inv ≫ (s n).inv.app (X n))
    refine ⟨⟨X,u⟩,⟨isoMk e (fun n ↦ ?_)⟩⟩
    change ((F (n+1)).map (u n) ≫ (s n).hom.app _) ≫ _ = _
    simp [u,Category.assoc]
    erw [Category.id_comp,← Functor.map_comp,Iso.inv_hom_id,Functor.map_id,Category.comp_id]⟩
  exact ⟨inferInstance,inferInstance,inferInstance⟩

/-- Every transition exhibits its target as the universal reduction of
its source in the given coefficient categories. -/
def hasUniversalReductions : ObjectProperty (CoefficientSystem R) :=
  fun X ↦ ∀ n, Nonempty (IsInitial (StructuredArrow.mk (X.transition n)))

instance : (hasUniversalReductions R).IsClosedUnderIsomorphisms where
  of_iso {X Y} e h n := by
    let E i := (evaluation (R := R) i).mapIso e
    let G := StructuredArrow.mapIso (T := R n) (E (n+1))
    let u := StructuredArrow.mk (X.transition n)
    let v := StructuredArrow.mk (Y.transition n)
    let c : G.functor.obj u ≅ v := StructuredArrow.isoMk (E n) (by
      change ((E (n+1)).inv ≫ X.transition n) ≫ (R n).map (e.hom.app n) = Y.transition n
      rw [Category.assoc,e.hom.naturality]
      exact (E (n+1)).inv_hom_id_assoc _)
    exact ⟨IsInitial.ofIso (IsInitial.isInitialObj G.functor u (h n).some) c⟩

/-- The system equivalence preserves and reflects all the universal reduction maps. -/
theorem transform_universal_iff [∀ n, (F n).IsEquivalence] (X : CoefficientSystem R) :
    hasUniversalReductions R ((transform R F s).obj X) ↔ hasUniversalReductions R X := by
  apply forall_congr'
  intro n
  let u := StructuredArrow.mk (X.transition n)
  let G := StructuredArrow.map₂ (𝟙 ((F (n+1)).obj (X.level (n+1)))) (s n).hom
  let v := StructuredArrow.mk (((transform R F s).obj X).transition n)
  let c : G.obj u ≅ v := StructuredArrow.isoMk (Iso.refl _) (by
    change (𝟙 _ ≫ _ ≫ _) ≫ (R n).map (𝟙 _) = _
    simp [u,v,transform])
  exact ((IsInitial.isInitialIffObj G u).trans (IsInitial.equivOfIso c)).nonempty_congr.symm

/-- Restriction of the system equivalence to systems satisfying universal reduction. -/
def universalReductionEquivalence [∀ n, (F n).IsEquivalence] :
    (hasUniversalReductions R).FullSubcategory ≌ (hasUniversalReductions R).FullSubcategory := by
  have := transform_isEquivalence R F s
  apply (transform R F s).asEquivalence.congrFullSubcategory
  funext X
  exact propext (transform_universal_iff R F s X)

end CoefficientSystem
end DimensionGrowth.Fourier
