/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilCompactificationBoundary
import StacksFrontier.AlgebraicGeometry.Divisors.SplitClosedImmersionIdeal

/-! The nested fibre products in the smooth boundary test are the closed
subschemes cut out by sums of the chosen ideals. They retain every scheme
structure, including intersections with repeated components. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {T S : Scheme.{0}} {ι : Type}

/-- The ideal defining one more scheme-theoretic intersection over the ambient. -/
theorem closedBoundaryIntersection_ker {X : Scheme.{0}} (g : X ⟶ T) [IsClosedImmersion g]
    (D : T.IdealSheafData) : (pullback.snd D.subschemeι g ≫ g).ker = D ⊔ g.ker := by
  have ker : (pullback.snd D.subschemeι g).ker = D.comap g := by
    rw [← Scheme.Hom.ker_comp_of_isIso (pullbackSymmetry g D.subschemeι).hom,
      pullbackSymmetry_hom_comp_snd]
    rfl
  rw [Scheme.Hom.ker_comp, ker, Stacks.IdealSheaf.map_comap_of_isClosedImmersion]

private theorem smoothIntersections_of_closed_ideals (B : ι → T.IdealSheafData) (f : T ⟶ S)
    (l : List ι) (P : T.IdealSheafData → Prop) (sm : ∀ D, P D → Smooth (D.subschemeι ≫ f))
    (nextIdeal : ∀ i ∈ l, ∀ D, P D → P (B i ⊔ D)) {X : Scheme.{0}} (g : X ⟶ T)
    [IsClosedImmersion g] (belongs : P g.ker) : smoothIntersections B f l g := by
  induction l generalizing X with
  | nil =>
    change Smooth (g ≫ f)
    have : Smooth (g.imageι ≫ f) := sm g.ker belongs
    rw [← g.toImage_imageι_assoc f]
    infer_instance
  | cons i tail ih =>
    have later : ∀ j ∈ tail, ∀ D, P D → P (B j ⊔ D) :=
      fun j hj ↦ nextIdeal j (List.mem_cons_of_mem i hj)
    refine ⟨ih later g belongs, ih later _ ?_⟩
    rw [closedBoundaryIntersection_ker]
    exact nextIdeal i List.mem_cons_self _ belongs

/-- It suffices to check each finite subset of the listed boundary ideals
on its explicitly defined closed subscheme. The empty subset checks the ambient. -/
theorem smoothIntersections_of_finiteSums (B : ι → T.IdealSheafData) (f : T ⟶ S) (l : List ι)
    (check : ∀ t : Finset ι, (∀ i ∈ t, i ∈ l) → Smooth ((t.sup B).subschemeι ≫ f)) :
    smoothIntersections B f l (𝟙 T) := by
  classical
  let P (D : T.IdealSheafData) := ∃ t : Finset ι, (∀ i ∈ t, i ∈ l) ∧ D = t.sup B
  apply smoothIntersections_of_closed_ideals B f l P
  · rintro _ ⟨t,sub,rfl⟩
    exact check t sub
  · rintro i hi _ ⟨t,sub,rfl⟩
    refine ⟨insert i t, ?_, Finset.sup_insert.symm⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | mem
    · exact hi
    · exact sub _ mem
  · exact ⟨∅, by simp, by simp⟩

/-- A chart with at most two distinct boundary equations needs only the
ambient, either divisor, and their joint scheme-theoretic intersection.
An absent component is represented by the unit ideal. -/
theorem smoothIntersections_of_two_equations (B : ι → T.IdealSheafData) (f : T ⟶ S)
    (l : List ι) (A D : T.IdealSheafData) (ambient : Smooth f)
    (first : Smooth (A.subschemeι ≫ f)) (second : Smooth (D.subschemeι ≫ f))
    (both : Smooth ((A ⊔ D).subschemeι ≫ f))
    (components : ∀ i ∈ l, B i = ⊤ ∨ B i = A ∨ B i = D) : smoothIntersections B f l (𝟙 T) := by
  let P (I : T.IdealSheafData) : Prop := I = ⊥ ∨ I = ⊤ ∨ I = A ∨ I = D ∨ I = A ⊔ D
  apply smoothIntersections_of_closed_ideals B f l P
  · rintro I (rfl | rfl | rfl | rfl | rfl)
    · infer_instance
    · infer_instance
    · exact first
    · exact second
    · exact both
  · rintro i hi I (rfl | rfl | rfl | rfl | rfl) <;>
      rcases components i hi with h | h | h <;>
      simp only [P,h,sup_top_eq,sup_bot_eq,sup_idem,sup_left_idem,sup_left_comm,sup_comm,
        true_or,or_true]
  · exact Or.inl (Scheme.Hom.ker_eq_bot_of_isIso _)

end DimensionGrowth.WeilDeformation
