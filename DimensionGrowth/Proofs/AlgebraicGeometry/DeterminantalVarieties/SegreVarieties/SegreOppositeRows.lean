/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreDisplacementRanks
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightVariableOppositeRows
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantSectionEffective
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! The rank-one trace section of `Claim.ternaryQuadricsOrRankOneSection` over the actual residue field.
The two binary factors need only exist over its algebraic closure. -/

public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem rankOneSection_oppositeRows :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 8) (ψ : AddChar k ℂ), F.IsHomogeneous 3 → determinantSection (geometric F) 1 →
      ψ≠1 → ringChar k≠2 →
      rows (fun z : Vec k (8+8) ↦ if front z=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
        (oppositeRankTable 8 eightVariableOppositeCost) b 2 := by
  obtain ⟨b,estimate⟩ := eightVariable_oppositeRows
  refine ⟨b,?_⟩
  intro k _ _ _ _ F ψ hom det nt odd
  obtain ⟨M,model,tensor,_⟩ := rankOneSection_segreNormal det
  obtain ⟨low,mid⟩ := segreFour_displacementRanks (hom.map _) M model tensor
  exact estimate k F ψ hom (geometricDeterminantSection_effective F one_ne_zero det) nt odd low
    (codim_subset (Set.Subset.rfl) mid (by decide))

end DimensionGrowth
