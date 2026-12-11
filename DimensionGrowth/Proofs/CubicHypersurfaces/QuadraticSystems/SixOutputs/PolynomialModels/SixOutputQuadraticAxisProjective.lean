/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputQuadraticAxisRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputQuadraticAxisSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputZeroAxisReduction

/-! The sharp original-height bound and the remaining six-output family. -/
public noncomputable section
namespace DimensionGrowth

/-- All original heights and vertices for the polar condition on a
marked rank-one direction, uniformly in the geometrically integral cubic. -/
theorem sixOutput_quadraticAxis_sharp (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ geomNormal F 4 6 sixOutputQuadraticAxisSystem) :=
  sixOutput_singleLine_sharp_of_systemTests (fun _ _ ↦ sixOutputQuadraticAxisSystem)
    (fun _ _ _ _ m ↦ ⟨m.1,m.2.1,m.2.2.1⟩) sixOutput_quadraticAxis_systemTests sixOutput_quadraticAxis_rows K n

open Matrix in
/-- The remaining zero-axis presentations have a nonzero output with
vanishing quadratic polar on a line parallel to each marked axis. -/
theorem sixOutput_singleLine_iff_resonantAxis (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ singleLineSmallFibreModel 6 F) ↔
    sharp K n (fun F _ ↦ geomNormal F 4 6 (fun M ↦ sixOutputZeroAxisSystem M ∧
      ∀ p ≠ 0, M.mapValue p = 0 → (jacobian M.outputs p).rank = 1 →
        ∃ x, jacobian M.outputs p *ᵥ x = 0 ∧ x ⬝ᵥ gradientAt M.residual p = 0 ∧ M.mapValue x ≠ 0)) := by
  rw [sixOutput_singleLine_iff_zeroAxis_of_rows sixOutput_cubicAxis_rows]
  constructor
  · rintro ⟨a,pos,bound⟩
    exact ⟨a,pos,fun F geo B high ⟨M,model,shape,_⟩ ↦ bound F geo B high ⟨M,model,shape⟩⟩
  rintro ⟨a,pa,resonant⟩
  obtain ⟨c,_,polar⟩ := sixOutput_quadraticAxis_sharp K n
  refine ⟨max a c,lt_max_of_lt_left pa,?_⟩
  rintro F geo B high ⟨M,model,zero⟩
  by_cases marked : sixOutputQuadraticAxisSystem M
  · exact (polar F geo B high ⟨M,model,marked⟩).weaken
      (mul_le_mul_of_nonneg_right (le_max_right a c) (by positivity))
  apply CardBound.weaken _ (mul_le_mul_of_nonneg_right (le_max_left a c) (by positivity))
  apply resonant F geo B high
  refine ⟨M,model,zero,?_⟩
  intro p np on rank
  by_contra! no
  exact marked ⟨zero.1,zero.2.1,zero.2.2.1,p,np,on,rank,no⟩

end DimensionGrowth
