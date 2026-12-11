/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.MarkedSpaceDimension
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceTangentTests

/-! In a five-dimensional affine sweep, the parentless four-spaces
through a marked point in a common rank-five tangent form a finite set. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- A chart of rank-four spaces in a sweep of affine dimension at most
five, with no member lying in a contained rank-five space, has affine
parameter dimension at most one. All tangent equations may vary with
the sweep; only this qualitative assertion uses their degrees. -/
theorem parentlessChart_dimension [IsAlgClosed k] [CharZero k] (U : Chart k 16)
    (e : Fin 4 ⊕ Fin 4 ≃ Fin 8) {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (Z : Set (Vec k 8)) (dim : dimAtMost Z 5)
    (spaces : ∀ W ∈ U.carrier, chartSection e W ⊆ Z ∧ (∀ y ∈ chartSection e W, eval y F = 0) ∧
      ¬∃ P : Submodule k (Vec k 8), finrank k P = 5 ∧ (∀ y ∈ P, eval y F = 0) ∧
        LinearMap.range (chartSectionMap e W) ≤ P) : dimAtMost U.carrier 1 := by
  apply markedSpaceChart_dimension (h := 0) U e Z dim (fun W hW ↦ (spaces W hW).1) 1 one_ne_zero (by decide)
  intro y _ L rank V mem
  let lift (W : Vec k 16) := LinearMap.range (chartSectionMap e W)
  have inj : Function.Injective lift := fun A B eq ↦ chartSection_injective e (by
    rw [← chartSectionMap_range,← chartSectionMap_range]
    exact congrArg (fun P : Submodule k (Vec k 8) ↦ (P : Set (Vec k 8))) eq)
  apply dimAtMost_zero_of_finite
  apply Set.Finite.of_injOn (f := lift) _ inj.injOn (parentlessSpaces_in_tangent hom L rank)
  intro W hW
  obtain ⟨hU,_,inside⟩ := mem W hW
  have data := spaces W hU
  exact ⟨(LinearMap.finrank_range_of_inj (chartSectionMap_injective e W)).trans (finrank_fin_fun _),
    inside,fun v hv ↦ data.2.1 v ((chartSectionMap_range e W).le hv),data.2.2⟩

end DimensionGrowth
