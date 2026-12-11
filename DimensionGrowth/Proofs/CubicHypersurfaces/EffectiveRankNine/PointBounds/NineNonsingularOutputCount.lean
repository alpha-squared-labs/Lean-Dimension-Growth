/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineNonsingularOutputHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.SmallSectionVertexProjective

/-! The original projective count for the single nonsingular binary
output in the quadric-span count in effective rank nine. The rank-nine witness is a geometric condition. -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- The section vertex has dimension n−4 and the height exponent
197/100 is below its two-short-direction threshold. The fixed
short-vector radius comes before the choice of the original cubic. -/
theorem nineNonsingularOutput_projective (det : Claim.hessianFlagHeight)
    (sectionBound : Claim.invariantVertexSmallHeight) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 10 ≤ n) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F=9 ∧ singularCodim F 3 ∧
      coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      (∃ x, 9 ≤ (hessian (geometric F) x).rank) ∧ ∃ (H : Submodule K (Vec K n))
        (E S : Submodule (Alg K) (Vec (Alg K) n)),
        oneBinaryOutput (geometric F) E S (baseSpace H) ∧ finrank (Alg K) S+3=n) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨D,one,height⟩ := nineNonsingularOutput_originalHeight det K n hn 1 le_rfl
  obtain ⟨M,m,sectionCount⟩ := smallInvariantSection_projective sectionBound K n D one
  refine ⟨M,m,?_⟩
  intro η pos
  obtain ⟨c,hc,count⟩ := sectionCount η pos
  refine ⟨c,hc,?_⟩
  rintro F geo B big ⟨eff,cod,low,free,generic,H,E,S,output,width⟩
  have bo : 1 ≤ B := by linarith
  have short : shortFree F (1*B) := fun x hx ↦ free x
    ⟨hx.1,hx.2.1,fun i w ↦ (hx.2.2 i w).trans (mul_le_mul_of_nonneg_right m (zero_le_one.trans bo))⟩
  obtain ⟨dim,budget⟩ := height F B H E S geo eff big short (by simpa only [one_mul] using low) generic output width
  have six : 6 ≤ finrank K (sectionVertexSpace F H) := by omega
  have exponent : (197/100:ℝ) ≤ (finrank K (sectionVertexSpace F H):ℝ)/3 := by
    have six' : (6:ℝ) ≤ finrank K (sectionVertexSpace F H) := by exact_mod_cast six
    linarith
  have normal : ¬singularCodim F 1 := by
    rintro ⟨i,hi,di⟩
    obtain ⟨j,hj,dj⟩ := cod
    have same : i=j := by exact_mod_cast hi.symm.trans hj
    omega
  apply count F geo B big
  exact ⟨normal,low,free,H,sectionVertexSpace F H,
    sectionVertex_invariant F H (by simpa only [baseSpace_finrank] using output.2.2.1),
    by omega,budget.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo exponent)
      (zero_le_one.trans one))⟩

end DimensionGrowth
