/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.FiniteField
public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.CategoryTheory.Simple

/-! The categorical argument of Laumon, Publ. Math. IHÉS 65 (1987),
Theorem 1.3.2.3 and Corollary 1.3.2.4, p. 147. The geometric inputs
are the normalized smooth kernel, affine direct images, comparison of
supports and Fourier inversion. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
namespace DimensionGrowth.Fourier

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- The shifted smooth pullback and tensor with the lisse character form
the kernel. The affine shriek and star bounds give the two halves of
t-exactness once their images on that kernel are identified. -/
theorem normalizedTransform_tExact (t : TStructure C) (s : TStructure D)
    (kernel : C ⥤ D) [kernel.CommShift ℤ] [kernel.IsTriangulated] [kernel.TExact t s]
    (shriek star : D ⥤ C) [shriek.CommShift ℤ] [star.CommShift ℤ]
    [shriek.IsTriangulated] [star.IsTriangulated] [shriek.LeftTExact s t] [star.RightTExact s t]
    (comparison : kernel ⋙ shriek ≅ kernel ⋙ star) : (kernel ⋙ shriek).TExact t t := by
  constructor
  · apply Functor.RightTExact.mk
    intro X hX
    have := Functor.isLE_obj kernel t s X 0
    have : t.IsLE ((kernel ⋙ star).obj X) 0 := Functor.isLE_obj star s t (kernel.obj X) 0
    exact t.isLE_of_iso (comparison.app X).symm 0
  · apply Functor.LeftTExact.mk
    intro X hX
    have := Functor.isGE_obj kernel t s X 0
    exact Functor.isGE_obj shriek s t (kernel.obj X) 0

/-- Orthogonality reflects the two halves along a faithful t-exact
functor. In particular Fourier inversion identifies the two hearts. -/
theorem heart_inverseImage (t : TStructure C) (s : TStructure D) (e : C ≌ D)
    [e.functor.CommShift ℤ] [e.functor.IsTriangulated] [e.functor.TExact t s] :
    s.heart.inverseImage e.functor = t.heart := by
  ext X
  change s.heart (e.functor.obj X) ↔ t.heart X
  rw [s.mem_heart_iff, t.mem_heart_iff]
  constructor
  · rintro ⟨hle, hge⟩
    constructor
    · apply (t.isLE_iff_orthogonal 0 1 rfl X).mpr
      intro Y f hY
      apply e.functor.map_injective
      rw [Functor.map_zero]
      exact s.zero_of_isLE_of_isGE _ 0 1 (by decide) hle (Functor.isGE_obj e.functor t s Y 1)
    · apply (t.isGE_iff_orthogonal (-1) 0 rfl X).mpr
      intro Y f hY
      apply e.functor.map_injective
      rw [Functor.map_zero]
      exact s.zero_of_isLE_of_isGE _ (-1) 0 (by decide) (Functor.isLE_obj e.functor t s Y (-1)) hge
  · rintro ⟨hle, hge⟩
    exact ⟨Functor.isLE_obj e.functor t s X 0, Functor.isGE_obj e.functor t s X 0⟩

def SimpleInHeart (t : TStructure C) (X : C) : Prop :=
  ∃ h : t.heart X, Simple (⟨X, h⟩ : t.heart.FullSubcategory)

/-- The two preservation assertions on one realization, using its
objects and its Fourier comparison. Simplicity follows from equivalence
of the hearts, without assuming the inverse is t-exact. -/
theorem preservesPerverse (H : EtaleData) {k : Type} [Field k] [Fintype k] {m : ℕ}
    (ψ : AddChar k ℂ) (t : TStructure C) (e : C ≌ C)
    [e.functor.CommShift ℤ] [e.functor.IsTriangulated] [e.functor.TExact t t]
    (realize : H.complex k m → C)
    (heart : ∀ L, H.perverse L ↔ t.heart (realize L))
    (simple : ∀ L, H.simplePerverse L ↔ SimpleInHeart t (realize L))
    (comparison : ∀ L, realize (H.fourier ψ L) ≅ e.functor.obj (realize L)) (L : H.complex k m) :
    (H.perverse L → H.perverse (H.fourier ψ L)) ∧
    (H.simplePerverse L → H.simplePerverse (H.fourier ψ L)) := by
  let eq := heart_inverseImage t t e
  let he := e.congrFullSubcategory eq
  have image (h : t.heart (realize L)) : t.heart (realize (H.fourier ψ L)) :=
    t.heart.prop_of_iso (comparison L).symm (he.functor.obj ⟨_, h⟩).property
  refine ⟨(heart _).mpr ∘ image ∘ (heart _).mp, ?_⟩
  intro h
  obtain ⟨hL, hs⟩ := (simple L).mp h
  have := simple_obj he.functor (⟨_, hL⟩ : t.heart.FullSubcategory)
  apply (simple _).mpr
  exact ⟨image hL, Simple.of_iso (Y := he.functor.obj ⟨_, hL⟩) (t.heart.isoMk (comparison L))⟩

end DimensionGrowth.Fourier
