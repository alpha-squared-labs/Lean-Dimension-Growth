/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.ParameterDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.MainTheorem
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ParameterSurfaceHeights
import Mathlib.Tactic

/-! Exact endpoint. Adapted from ParameterSurfaceHeights. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpShift

theorem geometricCount (K : Type) [Field K] [NumberField K] (N M u : ℕ) (hn : u ≤ N+1)
    (a : ℕ)
    (estimates : varietyEstimate K N a (· = u) 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Ideal (Poly (Alg K) (N+1))) (d δ : ℕ),
      IsProjectiveIdeal P → DimDegree P d δ → 0 < δ → δ ≤ M → d ≤ u → (d = u → δ = a) →
      ∀ R : ℝ, 2 ≤ R → CardBound (atHeight (geometricIdealPoints K P) R) (C*R^u) := by
  classical
  obtain ⟨A,posA,boundA⟩ := estimates
  obtain ⟨G, posG, grid⟩ := geometricCover_height_bound K (N+1) M
  obtain ⟨D', posD, meet⟩ := nonDescendedComponent_height_count K (N+1) M
  let C := max (max G D') A
  have gc : G ≤ C := (le_max_left ..).trans (le_max_left ..)
  have dc : D' ≤ C := (le_max_right ..).trans (le_max_left ..)
  refine ⟨C, posG.trans_le gc, ?_⟩
  intro P d δ prime degree pos small dim nonlinear R hR
  have hR₁ : 1 ≤ R := by linarith
  have weaken (c : ℝ) (_hc : 0 ≤ c) (cc : c ≤ C) : c*R^u ≤ C*R^u :=
    mul_le_mul_of_nonneg_right cc (by positivity)
  by_cases top : d = u
  · subst d
    rcases parameterComponent_descent K P prime degree with ⟨I, hI, dI, eq⟩ | ⟨Q, hQ, dQ, diff, rational⟩
    · obtain rfl := nonlinear rfl
      have h := boundA I u hI dI rfl R hR
      rw [add_zero,Real.rpow_natCast] at h
      have ac : A ≤ C := le_max_right ..
      have sub : atHeight (geometricIdealPoints K P) R ⊆ atHeight (idealPoints I) R :=
        fun x hx ↦ ⟨geometricIdealPoints_map_subset K I (eq ▸ hx.1), hx.2⟩
      refine ⟨h.1.subset sub, (Nat.cast_le.mpr (Set.ncard_le_ncard sub h.1)).trans
        (h.2.trans (mul_le_mul_of_nonneg_right ac (by positivity)))⟩
    · exact (meet P Q u δ hn pos small prime hQ degree dQ diff rational R hR₁).weaken
        (weaken _ posD.le dc)
  · have h := grid (Alg K) (geometricIdealPoints K P) u hn [(P, d, δ)] (by simpa using small)
      (by rintro t ht; obtain rfl := List.mem_singleton.mp ht; exact ⟨prime, degree, pos, by dsimp; omega⟩)
      (fun x hx ↦ ⟨_, List.mem_singleton_self _, hx⟩) R hR₁
    exact h.weaken (weaken _ posG.le gc)

end DimensionGrowth.SharpShift
