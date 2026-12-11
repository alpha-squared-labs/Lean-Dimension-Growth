/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryFullEndpoints

/-! The arithmetic transfer for the six independent ternary quadrics in the endpoint incidence
estimates for quadratic outputs. Their complete quadratic system has no geometric base point. The
two reduction primes both refer to the original integral cubic. -/

public noncomputable section
namespace DimensionGrowth

/-- The quarter-scale estimate at a pair of good primes gives the sharp
relative projective height bound over any fixed number field, with all
original vertex variables allowed. -/
theorem sixTernary_sharpOfPrimeBox (good : Claim.goodReduction)
    (K : Type) [Field K] [NumberField K] (n : ℕ)
    (box : baseFreeNormalPrimeBox K n 3 6 (3/4) (5/4)) :
    sharp K n (fun F _ ↦ geomNormal F 3 6 (fun _ ↦ True)) := by
  obtain ⟨C,pos,count⟩ := baseFreeNormal_sharpOfPrimeBox good K n 3 6 (3/4) (5/4)
    (by norm_num) (by norm_num) box
  exact ⟨C,pos,fun F geo B two ⟨M,model,_⟩ ↦ count F geo B two ⟨M,model,sixTernary_base_empty M⟩⟩

end DimensionGrowth
