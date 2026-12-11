/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.CubicQuotientRectangle

/-! The eight-variable quotient box in the count for codimension-two spans of maximal singular
components, using its smallest side as the common width. -/

public noncomputable section
namespace DimensionGrowth

/-- For an eight-variable quotient of a cubic in n original variables
the width loss can use the whole dimension of the long kernel. The
coefficient cutoff, frame and point count are all on the original model. -/
theorem eightWeight_rectangular (rect : Claim.rectangularCone) (six : Claim.cubicSixfolds)
    (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K] (n : ℕ)
    {A s : ℝ} (hn : 10 ≤ n) (hA : 1 ≤ A) (hs : 0 ≤ s) (cost : (19/25:ℝ)*s ≤ (n-8:ℕ)) :
    withEpsilon K n (fun F B ↦ coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (A*B) ∧
      ∃ (G : Poly K 8) (w : Vec ℝ 8) (p : Fin 8), quotientFrame F A G w ∧
        (∀ i, w p ≤ w i) ∧ (∑ i, w i)-2*w p ≤ s) := by
  have base : withEpsilon K 8 (fun _ _ ↦ True) := fun ε ep ↦
    cubicEstimate_of_variety (d := 6) (six K 7 ε ep)
  apply (cubicQuotient_paddedRectangle rect lattice K n 6 (by decide) (by omega) base hA hs cost).monoFamily
  rintro F B _ ⟨height,free,G,w,p,frame,least,budget⟩
  have weights := frame.choose_spec.2.2.1
  refine ⟨height,free,G,w,w p,frame,(weights.1 p).1,(weights.1 p).2,?_⟩
  simpa only [max_eq_left (least _)] using budget

end DimensionGrowth
