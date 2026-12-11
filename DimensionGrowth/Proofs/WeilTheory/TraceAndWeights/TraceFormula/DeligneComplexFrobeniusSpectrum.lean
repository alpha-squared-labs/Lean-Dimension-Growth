/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.EigenvalueAlgebraicity
public import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! The characteristic-polynomial form of Stacks 03VH yields a complex
spectrum counted with multiplicities, as required in the signed trace formula. -/

@[expose] public noncomputable section
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (ι : K →+* ℂ) (T : Module.End K V)

/-- The degree, the weights of all roots and their sum on the same operator.
The formula also covers the zero-dimensional space and nonsemisimple Frobenius. -/
theorem complexSpectrum_of_stacksMixed {q : ℕ} {i : ℤ} (weights : IsCharpolyMixedOfWeightLE q ι i T) :
    let roots := (T.charpoly.map ι).roots
    roots.card = Module.finrank K V ∧
      (∀ z ∈ roots, ∃ w : ℤ, w ≤ i ∧ IsAlgebraic ℚ z ∧ ‖z‖ = (q : ℝ) ^ ((w : ℝ) / 2)) ∧
      roots.sum = ι (LinearMap.trace K V T) := by
  classical
  let P := T.charpoly.map ι
  have monic : P.Monic := T.charpoly_monic.map ι
  have split := IsAlgClosed.splits P
  have degree := (Polynomial.natDegree_map_eq_of_injective ι.injective T.charpoly).trans T.charpoly_natDegree
  refine ⟨split.natDegree_eq_card_roots.symm.trans degree, ?_, ?_⟩
  · intro z hz
    obtain ⟨w,hw,h⟩ := weights z ((Polynomial.mem_roots monic.ne_zero).mp hz)
    exact ⟨w, hw, h.isAlgebraic, h.norm_eq⟩
  · have sum := split.nextCoeff_eq_neg_sum_roots_of_monic monic
    let b := Module.Free.chooseBasis K V
    have tr : LinearMap.trace K V T = -T.charpoly.nextCoeff := by
      rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix]
    rw [tr, map_neg, ← Polynomial.nextCoeff_map ι.injective]
    exact neg_eq_iff_eq_neg.mp sum.symm

end DimensionGrowth.Deligne
