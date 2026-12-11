/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseSchemeBoundary
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalChartTopDegree

/-! The high-dimensional original fibre, with its scheme-theoretic boundary,
the parallel sections and the leading characteristic group on the same charts. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- The equations cut out the boundary in the full affine closure. The data
and the characteristic cutoff are chosen before the smooth constant input. -/
theorem fourier_uniformOriginalSchemeBoundary (b : ℕ) :
    ∃ N, ∀ (k : Type) [Field k] [Fintype k], N < ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m), T.size b → ∀ z w (e : ℕ),
        ∀ dim : affineDim (T.domain z) = ↑(e+1), w ∉ T.levelExceptions (e+1) z →
        let S := T.domain z
        let P := T.phasePolynomial z w
        let I := {C | topComponent S C (e+1)}
        ∃ (y : I → Fin (e+1) → Poly (Alg k) n) (t : I → Fin (e+1)) (g : I → Poly (Alg k) (e+1)),
          FourierPhaseSchemeBoundary S dim y g ∧
          ∀ C, FourierPhaseProjectionChartData S C.val P (e+1) N C.property.2.1 (y C) (t C) (g C) ∧
            FourierPhaseAxisSections C.val P (y C) (t C) (g C) ∧
            (FourierStacksTopDegree (Alg k) (e+1) → FourierPhaseChartTopDegree C.val P (y C) (g C)) := by
  obtain ⟨N,h⟩ := fourier_uniformOriginalPhaseAxisSections b
  refine ⟨max 2 N,?_⟩
  intro k _ _ high p n m T size z w e dim out S P I
  choose y t g chart axis using fun C : I ↦ h k ((le_max_right ..).trans_lt high) p n m T size z w
    (e+1) (Nat.succ_pos e) dim out C.val C.property
  refine ⟨y,t,g,fourierPhaseCharts_closedBoundary dim y t g chart,fun C ↦ ?_⟩
  have top := (chart C).adicTopDegree (ne_of_gt ((le_max_left ..).trans_lt high))
  obtain ⟨mark,coords,ng,ind,finite,bound,rest⟩ := chart C
  exact ⟨⟨mark,coords,ng,ind,finite,bound.trans (le_max_right ..),rest⟩,axis C,top⟩

end DimensionGrowth
