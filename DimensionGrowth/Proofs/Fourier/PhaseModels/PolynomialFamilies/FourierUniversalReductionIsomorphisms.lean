/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientSystems
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierCoefficientSystems
public import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence

/-! Isomorphisms of universal-reduction coefficient systems from separately
chosen finite-level isomorphisms. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.Fourier.CoefficientSystem
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v u
variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)] {R : ∀ n, C n ⥤ C (n+1)}
    {X Y : CoefficientSystem R}

/-- A higher-level isomorphism descends along the original universal
transition arrows, with its semilinear compatibility square. -/
theorem exists_reductionIso (hX : hasUniversalReductions R X) (hY : hasUniversalReductions R Y)
    (n : ℕ) (e : X.level (n+1) ≅ Y.level (n+1)) :
    ∃ d : X.level n ≅ Y.level n,
      X.transition n ≫ (R n).map d.hom = e.hom ≫ Y.transition n := by
  let T := StructuredArrow.mapIso (T := R n) e
  let U := StructuredArrow.mk (X.transition n)
  let V := StructuredArrow.mk (Y.transition n)
  let i := IsInitial.isInitialObj T.functor U (hX n).some
  let a := i.uniqueUpToIso (hY n).some
  let d := (StructuredArrow.proj (Y.level (n+1)) (R n)).mapIso a
  refine ⟨d,?_⟩
  have w := StructuredArrow.w a.hom
  change (e.inv ≫ X.transition n) ≫ (R n).map d.hom = Y.transition n at w
  rw [←w,←Category.assoc,←Category.assoc,e.hom_inv_id,Category.id_comp]

/-- When every set of finite-level isomorphisms is finite, levelwise
isomorphism already implies isomorphism of the two universal systems.
No simultaneous choice of compatible maps is required in the input. -/
theorem nonempty_iso_iff_levels_of_finite (hX : hasUniversalReductions R X) (hY : hasUniversalReductions R Y)
    (finite : ∀ n, Finite (X.level n ≅ Y.level n)) :
    Nonempty (X ≅ Y) ↔ ∀ n, Nonempty (X.level n ≅ Y.level n) := by
  constructor
  · rintro ⟨i⟩ n
    exact ⟨(evaluation n).mapIso i⟩
  · intro levels
    let E n := X.level n ≅ Y.level n
    let reduce (n : ℕ) (e : E (n+1)) : E n := (exists_reductionIso hX hY n e).choose
    let F := Functor.ofOpSequence (C := Type v) (X := E) fun n ↦ ↾(reduce n)
    have (n : ℕᵒᵖ) : Finite (F.obj n) := finite n.unop
    have (n : ℕᵒᵖ) : Nonempty (F.obj n) := levels n.unop
    obtain ⟨s,hs⟩ := nonempty_sections_of_finite_inverse_system F
    let e (n : ℕ) : E n := s (op n)
    refine ⟨isoMk e (fun n ↦ ?_)⟩
    have step := hs (homOfLE (Nat.le_succ n)).op
    dsimp only [F] at step
    rw [Functor.ofOpSequence_map_homOfLE_succ] at step
    change reduce n (e (n+1)) = e n at step
    rw [←step]
    exact (exists_reductionIso hX hY n (e (n+1))).choose_spec

end DimensionGrowth.Fourier.CoefficientSystem
