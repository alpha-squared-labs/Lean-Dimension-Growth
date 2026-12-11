/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeGenerators
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import Mathlib.NumberTheory.Height.MvPolynomial

/-! The height of the point cut out by a fixed four-column frame.
The coefficients acting on the Plücker coordinates depend only on the
frame. This keeps the point-height bound uniform as the parent varies. -/

public noncomputable section
open Module Matrix
namespace DimensionGrowth

theorem transverseWitness_height {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    (J : Vec K 4 →ₗ[K] Vec K n) :
    ∃ c ≥ (1:ℝ), ∀ (W : Submodule K (Vec K n)), finrank K W + 3 = n → finrank K (W.comap J) = 1 →
      ∀ p : Point K 4, p.rep ∈ W.comap J → p.mulHeight ≤ c*planeHeight W := by
  classical
  let M := J.toMatrix'
  let coeff (j : (Fin 3 → Fin 4) × (Fin 3 → Fin n)) := ∏ i, M (j.2 i) (j.1 i)
  let c : ℝ := (Nat.card (Fin 3 → Fin n):ℝ)^Height.totalWeight K * Height.mulHeight coeff
  refine ⟨max 1 c,le_max_left ..,?_⟩
  intro W rank line p hp
  let N := coordinateAnnihilator W
  have total := coordinateAnnihilator_rank W
  let b := finBasisOfFinrankEq K N (show finrank K N = 3 by dsimp [N]; omega)
  let A := Matrix.of fun i : Fin 3 ↦ (b i : Vec K n)
  have ind : LinearIndependent K A.row := b.linearIndependent.map' N.subtype N.ker_subtype
  have ker : LinearMap.ker A.mulVecLin = W := by
    rw [← coordinateAnnihilator_frame,show Submodule.span K (Set.range A.row) = N from subspaceBasis_span b,
      coordinateAnnihilator_involutive]
  have ker' : LinearMap.ker (A*M).mulVecLin = W.comap J := by
    ext x
    change (A*M) *ᵥ x = 0 ↔ J x ∈ W
    rw [← Matrix.mulVec_mulVec,show M *ᵥ x = J x from J.toMatrix'_mulVec x,← ker]; rfl
  have ind' : LinearIndependent K (A*M).row := by
    have h := coordinateAnnihilator_rank (Submodule.span K (Set.range (A*M).row))
    rw [coordinateAnnihilator_frame,ker',line] at h
    change finrank K (Submodule.span K (Set.range (A*M).row)) + 1 = 4 at h
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change 3 = finrank K (Submodule.span K (Set.range (A*M).row)); omega
  have eq : K ∙ p.rep = W.comap J := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hp)) ((finrank_span_singleton p.rep_ne_zero).trans line.symm)
  rw [← planeHeight_pointSpan,eq,← ker',commonKernel_planeHeight _ ind',← ker,commonKernel_planeHeight _ ind]
  have expansion : rowMinor (A*M) = fun j ↦ ∑ i, coeff (j,i)*rowMinor A i := funext (rowMinor_mul_right A M)
  rw [expansion]
  exact (Height.mulHeight_linearMap_apply_le coeff (rowMinor A)).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Height.mulHeight_pos _).le)

end DimensionGrowth
