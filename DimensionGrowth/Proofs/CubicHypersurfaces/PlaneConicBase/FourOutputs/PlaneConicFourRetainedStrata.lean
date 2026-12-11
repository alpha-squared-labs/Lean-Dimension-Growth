/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourGenericGeometry

/-! The geometric input to `Claim.fourierSupport` on a marked pair of four-output endpoints.
The three exceptional supports are measured in the original normal
displacement and output frequency, before the eight remaining twists. -/
public noncomputable section
open Module
namespace DimensionGrowth.PlaneConicFour

abbrev RetainedStrata {k : Type} [Field k] {n : ℕ} (E : Endpoint k n 4 4)
    (ind : LinearIndependent (Alg k) E.H) (c : ℕ) : Prop :=
  let M := endpointNormalForms E ind
  ∃ V W U : Set (Vec (Alg k) (4+4)),complexity V c ∧ complexity W c ∧ complexity U c ∧
    codimAtLeast V 2 ∧ codimAtLeast W 3 ∧ codimAtLeast U 6 ∧
    ∀ (p v : Vec (Alg k) 4),
      let D := LinePoint.retained E.normalOpen p (twoEndpointFiber M p v)
      let z := Fin.append p v
      let B := LinePoint.pairCoefficients M p
      dimAtMost D 4 ∧
      (z∉V → dimAtMost D 2) ∧ (z∉U → dimAtMost D 3) ∧
      (z∉W → affineDim D=3 → ∀ C,topComponent D C 3 → 4≤finrank (Alg k) (outputDirections B C)) ∧
      (affineDim D=4 → ∀ C,topComponent D C 4 → 5≤finrank (Alg k) (outputDirections B C))

end DimensionGrowth.PlaneConicFour
