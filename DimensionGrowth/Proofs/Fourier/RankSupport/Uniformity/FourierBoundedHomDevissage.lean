/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowTruncation
public import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegreeExt
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-! Finiteness of morphisms between two bounded complexes from the Ext
groups between their ordinary cohomology objects. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated Opposite
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe e w v u

section
variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ i : ℤ, (shiftFunctor D i).Additive] [Pretriangulated D]
private def allShifts (P : ObjectProperty D) : ObjectProperty D := fun X ↦ ∀ n : ℤ, P (X⟦n⟧)

private instance (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms] :
    (allShifts P).IsClosedUnderIsomorphisms where
  of_iso e h n := P.prop_of_iso ((shiftFunctor _ n).mapIso e) (h n)

private instance (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms] : (allShifts P).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun X h n ↦ P.prop_of_iso ((shiftFunctorAdd' D a n (a+n) rfl).app X) (h (a+n))⟩

private instance (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂] :
    (allShifts P).IsTriangulatedClosed₂ where
  ext₂' T dist h₁ h₃ := by
    apply ObjectProperty.le_isoClosure
    intro n
    exact P.ext_of_isTriangulatedClosed₂ _ (Triangle.shift_distinguished T dist n) (h₁ n) (h₃ n)

private def finiteFrom (X : D) : ObjectProperty D := fun Y ↦ Finite (X ⟶ Y)
private def finiteTo (Y : D) : ObjectProperty D := fun X ↦ Finite (X ⟶ Y)

private instance (X : D) : (finiteFrom X).IsClosedUnderIsomorphisms where
  of_iso e h := @Finite.of_equiv _ _ h (Iso.homCongr (Iso.refl X) e)

private instance (Y : D) : (finiteTo Y).IsClosedUnderIsomorphisms where
  of_iso e h := @Finite.of_equiv _ _ h (Iso.homCongr e (Iso.refl Y))

private instance (X : D) : (finiteFrom X).IsTriangulatedClosed₂ where
  ext₂' T dist h₁ h₃ := by
    apply ObjectProperty.le_isoClosure
    let W := (shortComplexOfDistTriangle T dist).map (preadditiveCoyoneda.obj (op X))
    have : Finite W.X₁ := h₁
    have : Finite W.X₃ := h₃
    exact ((preadditiveCoyoneda.obj (op X)).map_distinguished_exact T dist).ab_finite

private instance (Y : D) : (finiteTo Y).IsTriangulatedClosed₂ where
  ext₂' T dist h₁ h₃ := by
    apply ObjectProperty.le_isoClosure
    let W := (shortComplexOfDistTriangle T dist).op.map (preadditiveYoneda.obj Y)
    have : Finite W.X₁ := h₃
    have : Finite W.X₃ := h₁
    exact (preadditiveYoneda_map_distinguished T dist Y).ab_finite
end

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
local notation "S" p:arg => DerivedCategory.Plus.singleFunctor C p
local notation "H" p:arg => DerivedCategory.Plus.homologyFunctor C p

private theorem boundedStep (P : ObjectProperty (DerivedCategory.Plus C))
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂] (K : DerivedCategory.Plus C) (a : ℤ) (b : ℕ)
    (lo : K.IsGE a) (hi : K.IsLE (a+b)) (pieces : ∀ j : ℤ, a ≤ j → j ≤ a+b →
      ∀ n : ℤ, P (((S 0).obj ((H j).obj K))⟦n⟧)) : P K := by
  have all := DerivedCategory.Plus.prop_of_isGE_of_isLE (allShifts P) a b K lo hi pieces
  exact P.prop_of_iso ((shiftFunctorZero _ ℤ).app K) (all 0)

private theorem finiteSingleHom [HasExt.{e} C] (A B : C) (p q : ℤ)
    (ext : ∀ d : ℕ, Finite (Abelian.Ext.{e} A B d)) : Finite ((S p).obj A ⟶ (S q).obj B) := by
  by_cases h : q ≤ p
  · have := ext (p-q).toNat
    have : Finite ((DerivedCategory.singleFunctor C p).obj A ⟶ (DerivedCategory.singleFunctor C q).obj B) :=
      Finite.of_equiv _ (DerivedCategory.singleHomEquivExt.{e,w} A B p q (p-q).toNat (by omega)).symm
    have : Finite (DerivedCategory.Plus.ι.obj ((S p).obj A) ⟶ DerivedCategory.Plus.ι.obj ((S q).obj B)) :=
      Finite.of_equiv _ (Iso.homCongr ((DerivedCategory.Plus.singleFunctorιIso C p).app A)
        ((DerivedCategory.Plus.singleFunctorιIso C q).app B)).symm
    exact Finite.of_injective DerivedCategory.Plus.ι.map DerivedCategory.Plus.ι.map_injective
  · have : Subsingleton ((S p).obj A ⟶ (S q).obj B) := subsingleton_of_forall_eq 0
      (fun f ↦ DerivedCategory.Plus.TStructure.t.zero f p q (by omega))
    infer_instance

/-- For two bounded complexes it suffices to test ordinary Ext between
the cohomology objects in their actual cohomological windows. -/
theorem finiteHom_of_boundedCohomologyExt [HasExt.{e} C] (X Y : DerivedCategory.Plus C)
    (a c : ℤ) (b d : ℕ) (lx : X.IsGE a) (ux : X.IsLE (a+b)) (ly : Y.IsGE c) (uy : Y.IsLE (c+d))
    (ext : ∀ i : ℤ, a ≤ i → i ≤ a+b → ∀ j : ℤ, c ≤ j → j ≤ c+d →
      ∀ n : ℕ, Finite (Abelian.Ext.{e} ((H i).obj X) ((H j).obj Y) n)) : Finite (X ⟶ Y) := by
  apply boundedStep (finiteTo Y) X a b lx ux
  intro i ai ib s
  apply boundedStep (finiteFrom (((S 0).obj ((H i).obj X))⟦s⟧)) Y c d ly uy
  intro j cj jd t
  have := finiteSingleHom ((H i).obj X) ((H j).obj Y) (-s) (-t) (ext i ai ib j cj jd)
  exact Finite.of_equiv _ (Iso.homCongr
    (((DerivedCategory.Plus.singleFunctors C).shiftIso s (-s) 0 (by omega)).app ((H i).obj X)).symm
    (((DerivedCategory.Plus.singleFunctors C).shiftIso t (-t) 0 (by omega)).app ((H j).obj Y)).symm)

end DimensionGrowth.Fourier
