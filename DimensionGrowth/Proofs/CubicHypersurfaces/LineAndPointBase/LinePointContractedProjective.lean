/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedPrimeBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointFourSmallProjective
import all DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointProjective
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointComponentGauss
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective

/-! The contracted four-output case over every fixed number field, including
arbitrary original vertices. Together with the smaller geometric fibres this
finishes the full the count with a base line and isolated points counting statement. -/
public noncomputable section
open Module NumberField MvPolynomial
namespace DimensionGrowth.LinePoint
open EllipticArtinSchreier

/-- The large nonzero fibre case has the sharp bound at all original relative heights. -/
theorem contractedSharp (good : Claim.goodReduction) (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (n : ℕ) : sharp K n (fun F _ ↦ contractedFamily F) := by
  by_cases hn : 8≤n
  · obtain ⟨c,pos,p,T,box⟩ := contractedPrimeBox base ι orth fourier budget K n hn
    let family (k : Type) [Field k] (F : Poly k n) := contractedFamily F
    apply sharp_of_scaledIntegralBoxes K n (family K) scale
    apply cubicIntegralBox_of_residueEstimate good K n p family (3/4) (5/4) (by norm_num) (by norm_num) _ ⟨c,pos,T,box⟩
    obtain ⟨d,certificate⟩ := contractedReductionCertificate K n
    refine ⟨d,?_⟩
    intro F T two hom width G geo shape
    obtain ⟨z,nz,norm,keep⟩ := certificate F T two hom width geo shape
    exact ⟨z,nz,norm,fun l _ ρ unit ↦ ⟨(keep l ρ unit).1,(keep l ρ unit).2.2⟩⟩
  refine ⟨1,one_pos,?_⟩
  rintro F _ B _ ⟨_,M,⟨L,onto,_⟩,_⟩
  exact (hn (by simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective onto)).elim

/-- The ten-coordinate interval left by the height reductions follows
from the sharp bound on the same original large-fibre family. -/
theorem contractedFourLargeMiddle (good : Claim.goodReduction) (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (budget : Claim.arithmeticDisplacementBudget) :
    fourLargeMiddle := by
  intro K _ _
  refine ⟨1,le_rfl,((contractedSharp good base ι orth fourier budget K 10).withEpsilon).monoFamily ?_⟩
  rintro F B _ ⟨cod,⟨M,present,shape,y,ny,large⟩,_⟩
  have gen := linePointSystem_genericallyFinite M (by decide) shape
  have big : 2≤affineDim (M.fiber y) :=
    affineDim_ge_succ_of_not_dimAtMost (a:=1) _ (fun h ↦ large.not_ge (affineDim_le_of_dimAtMost h))
  refine ⟨cod,M,present,gen,?_⟩
  rcases shape with ⟨U,two,line,fin,_⟩|⟨⟨U,two,line⟩,_⟩
  · exact ⟨U,two,line,fin,y,ny,big⟩
  · exact ⟨U,two,line ▸ Set.Subset.rfl,line ▸ (by simp),y,ny,big⟩

/-- The count with a base line and isolated points, including both base types and all four, five
and six output cases. -/
theorem complete (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget)
    (difference : Claim.twoPrimeDifference) (gauss : Claim.quadraticAndScalarSums)
    (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (support : Claim.fourNormalRows)
    (diagonal : Claim.fourNormalSingle) (seven : Claim.cubicSevenfolds)
    (single : Claim.fiveOutputsOneLine) (six : Claim.geometricSingularPlane) :
    Claim.lineAndIsolatedPoints :=
  (iff_fourLargeMiddle good budget difference gauss base ι orth fourier support diagonal seven single six).mpr
    (contractedFourLargeMiddle good base ι orth fourier budget)

end DimensionGrowth.LinePoint
