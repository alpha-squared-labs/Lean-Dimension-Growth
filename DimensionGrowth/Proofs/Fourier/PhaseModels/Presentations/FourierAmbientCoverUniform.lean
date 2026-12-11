/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierAmbientCoverOriginal

/-! One compactified phase cover for all the marked components of a Fourier
fibre and the common complement cut out by their boundary equations. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

/-- For each original fibre and phase choose the proper ambient and its finite
cover before the dense charts. Restricting the one finite map recovers every
chart's regular system, its compact Shapiro groups and its top specialization. -/
theorem fourier_uniformOriginalAmbientCover (b : ℕ) :
    ∃ N, ∀ (k : Type) [Field k] [Fintype k], N < ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m), T.size b → ∀ z w (e : ℕ),
        ∀ dim : affineDim (T.domain z) = ↑(e+1), w ∉ T.levelExceptions (e+1) z →
        let S := T.domain z
        let P := T.phasePolynomial z w
        let I := {C | topComponent S C (e+1)}
        ∃ M : FourierAmbientCoverModel (k := k) (K := Alg k) (Ideal.Quotient.mk (vanishingIdeal (Alg k) S) P),
        ∃ (y : I → Fin (e+1) → Poly (Alg k) n) (t : I → Fin (e+1)) (g : I → Poly (Alg k) (e+1)),
          FourierPhaseSchemeBoundary S dim y g ∧
          ∀ C, FourierPhaseProjectionChartData S C.val P (e+1) N C.property.2.1 (y C) (t C) (g C) ∧
            FourierPhaseAxisSections C.val P (y C) (t C) (g C) ∧
            FourierAmbientChartCohomology (S := S) (C := C.val) (k := k) (P := P) (y := y C) (g := g C) dim C.property M := by
  obtain ⟨N,h⟩ := fourier_uniformOriginalPhaseAxisSections b
  refine ⟨max 2 N,?_⟩
  intro k _ _ high p n m T size z w e dim out S P I
  have odd : ringChar k ≠ 2 := ne_of_gt ((le_max_left ..).trans_lt high)
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  let M := fourierAmbientCoverModel (k := k) (K := Alg k) (Ideal.Quotient.mk (vanishingIdeal (Alg k) S) P)
  choose y t g chart axis using fun C : I ↦ h k ((le_max_right ..).trans_lt high) p n m T size z w
    (e+1) (Nat.succ_pos e) dim out C.val C.property
  refine ⟨M,y,t,g,fourierPhaseCharts_closedBoundary dim y t g chart,fun C ↦ ?_⟩
  have top := (chart C).ambientCohomology dim C.property M odd
  obtain ⟨mark,coords,ng,ind,finite,bound,rest⟩ := chart C
  exact ⟨⟨mark,coords,ng,ind,finite,bound.trans (le_max_right ..),rest⟩,axis C,top⟩

end DimensionGrowth
