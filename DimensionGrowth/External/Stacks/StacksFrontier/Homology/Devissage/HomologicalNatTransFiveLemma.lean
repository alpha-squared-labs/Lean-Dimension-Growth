/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.CategoryTheory.Triangulated.TriangleShift

/-! The five lemma for natural transformations of homological functors on distinguished
triangles. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Functor CategoryTheory.ObjectProperty
namespace StacksDraft.HomologicalDevissage
universe v v' u u'

/-! ### The long exact sequence of a triangle as a five-term row -/

section Rows

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {A : Type u'} [Category.{v'} A] [Abelian A]

/-- Five consecutive terms of the long exact sequence of a homological functor at a triangle:
`H(X₁) ⟶ H(X₂) ⟶ H(X₃) ⟶ H(X₁⟦1⟧) ⟶ H(X₂⟦1⟧)`. Every arrow is `H.map` of a morphism of the
triangle or of one of its rotations. -/
def homologyRow (H : D ⥤ A) (T : Triangle D) : ComposableArrows A 4 :=
  ComposableArrows.mk₄ (H.map T.mor₁) (H.map T.mor₂) (H.map T.mor₃) (H.map T.rotate.mor₃)

/-- The five-term row of a distinguished triangle is exact: its three interior positions are
the exactness of `H` at the triangle, at its rotation and at its double rotation. -/
lemma homologyRow_exact (H : D ⥤ A) [H.IsHomological] (T : Triangle D)
    (hT : T ∈ distTriang D) : (homologyRow H T).Exact :=
  ComposableArrows.exact_of_δ₀ (H.map_distinguished_exact T hT).exact_toComposableArrows
    (ComposableArrows.exact_of_δ₀
      (H.map_distinguished_exact T.rotate (rot_of_distTriang _ hT)).exact_toComposableArrows
      (H.map_distinguished_exact T.rotate.rotate
          (rot_of_distTriang _ (rot_of_distTriang _ hT))).exact_toComposableArrows)

variable {H H' : D ⥤ A} (θ : H ⟶ H')

/-- The comparison of the two five-term rows induced by `θ`: it is `θ` at each of the five
vertices, and each of its four squares is an instance of naturality. -/
def homologyRowHom (T : Triangle D) : homologyRow H T ⟶ homologyRow H' T :=
  ComposableArrows.homMk₄ (θ.app T.obj₁) (θ.app T.obj₂) (θ.app T.obj₃)
    (θ.app (T.obj₁⟦(1 : ℤ)⟧)) (θ.app (T.obj₂⟦(1 : ℤ)⟧))
    (θ.naturality _) (θ.naturality _) (θ.naturality _) (θ.naturality _)

end Rows

/-! ### The five lemma step -/

section FiveLemma

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {A : Type u'} [Category.{v'} A] [Abelian A]
  {H H' : D ⥤ A} [H.IsHomological] [H'.IsHomological] (θ : H ⟶ H')

/-- **The five lemma step.** `θ` is invertible at the third vertex of a distinguished triangle
as soon as it is invertible at the first two vertices and at their shifts by one. -/
theorem isIso_app_obj₃ (T : Triangle D) (hT : T ∈ distTriang D)
    (h₁ : IsIso (θ.app T.obj₁)) (h₂ : IsIso (θ.app T.obj₂))
    (h₁' : IsIso (θ.app (T.obj₁⟦(1 : ℤ)⟧))) (h₂' : IsIso (θ.app (T.obj₂⟦(1 : ℤ)⟧))) :
    IsIso (θ.app T.obj₃) := by
  have := h₁
  have := h₂
  have := h₁'
  have := h₂'
  refine Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (homologyRow_exact H T hT)
    (homologyRow_exact H' T hT) (homologyRowHom θ T) ?_ ?_ ?_ ?_
  · change Epi (θ.app T.obj₁)
    infer_instance
  · change IsIso (θ.app T.obj₂)
    infer_instance
  · change IsIso (θ.app (T.obj₁⟦(1 : ℤ)⟧))
    infer_instance
  · change Mono (θ.app (T.obj₂⟦(1 : ℤ)⟧))
    infer_instance

/-- The five lemma step, carried at every shift: if `θ` is invertible at every shift of the
first two vertices of a distinguished triangle, it is invertible at every shift of the third.
The shifted triangle is distinguished, so each degree is an instance of `isIso_app_obj₃`. -/
theorem isIso_app_shift_obj₃ (T : Triangle D) (hT : T ∈ distTriang D)
    (h₁ : ∀ n : ℤ, IsIso (θ.app (T.obj₁⟦n⟧))) (h₂ : ∀ n : ℤ, IsIso (θ.app (T.obj₂⟦n⟧)))
    (n : ℤ) : IsIso (θ.app (T.obj₃⟦n⟧)) :=
  isIso_app_obj₃ θ ((Triangle.shiftFunctor D n).obj T)
    (Triangle.shift_distinguished T hT n) (h₁ n) (h₂ n)
    ((NatTrans.isIso_app_iff_of_iso θ ((shiftFunctorAdd' D n 1 (n + 1) rfl).app T.obj₁)).mp (h₁
      (n + 1)))
    ((NatTrans.isIso_app_iff_of_iso θ ((shiftFunctorAdd' D n 1 (n + 1) rfl).app T.obj₂)).mp (h₂
      (n + 1)))

end FiveLemma

end StacksDraft.HomologicalDevissage

end
