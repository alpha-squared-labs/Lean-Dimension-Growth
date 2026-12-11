/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryOppositeDisplacements
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightVariableOppositeRows
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! The opposite-scalar rows of `Claim.ternaryQuadricsOrRankOneSection` for every geometric five-quadric
presentation. The additive character and Fourier parameters are taken
over the original finite field. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- All nonzero opposite-scalar displacements satisfy the quarter-scale
table, with amplitude constant two and uniform constructible complexity. -/
theorem fiveTernary_oppositeRows :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 8) (ψ : AddChar k ℂ), F.IsHomogeneous 3 →
      geomNormal F 3 5 (fun _ ↦ True) → ψ≠1 → ringChar k≠2 →
      rows (fun z : Vec k (8+8) ↦ if front z=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
        (oppositeRankTable 8 eightVariableOppositeCost) b 2 := by
  obtain ⟨b,use⟩ := eightVariable_oppositeRows
  refine ⟨b,?_⟩
  intro k _ _ _ _ F ψ hom ⟨M,model,_⟩ nt odd
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))⟩
  obtain ⟨eff,low,middle⟩ := fiveTernary_oppositeGeometry M (geometric F) (hom.map φ) model
  exact use k F ψ hom ((effective_baseChange (E:=Alg k) F).symm.trans eff) nt odd low middle

end DimensionGrowth
