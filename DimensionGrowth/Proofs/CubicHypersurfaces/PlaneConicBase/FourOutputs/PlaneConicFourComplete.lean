/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourRuledGeometry

/-! The full implication of the count for a maximal linear singular component and the sharp bound
on its four-output conic family, in the original number-field coordinates. -/
public noncomputable section
namespace DimensionGrowth.PlaneConicFour
open EllipticArtinSchreier

/-- The original `Claim.maximalLinearComponent` implication after both geometric projections and
every original-height range have been assembled. -/
theorem inference (good : Claim.goodReduction) (base : EtaleData) (ι : Coeff →+* ℂ) :
    Inference.maximalLinearComponent (base.withGeometricRanks ι) :=
  maximalLinearComponent_of_ruledStrata good base ι ruledMarkedStrata

/-- The four-output conic family, including the common-plane case,
has the sharp bound with arbitrary original vertices and all heights. -/
theorem conicSharp (good : Claim.goodReduction) (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (budget : Claim.arithmeticDisplacementBudget)
    (plane : Claim.planeInBase) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4 (fun M ↦ M.vanishesOnPlaneConic 2)) := by
  obtain ⟨a,pa,common⟩ := (plane K n).2
  obtain ⟨c,pc,count⟩ := markedSharp good base ι orth fourier budget ruledMarkedStrata K n
  refine ⟨max a c,pa.trans_le (le_max_left ..),?_⟩
  rintro F geo B hb ⟨cod,M,model,conic⟩
  have bp : 0≤B^((n:ℝ)-2+0) := Real.rpow_nonneg (by linarith) _
  by_cases hasPlane : containsPlane M.base
  · obtain ⟨fin,bd⟩ := common F geo B hb ⟨cod,M,model,hasPlane⟩
    exact ⟨fin,bd.trans (mul_le_mul_of_nonneg_right (le_max_left ..) bp)⟩
  · obtain ⟨fin,bd⟩ := count F geo B hb ⟨cod,M,model,conic,hasPlane⟩
    exact ⟨fin,bd.trans (mul_le_mul_of_nonneg_right (le_max_right ..) bp)⟩

end DimensionGrowth.PlaneConicFour
