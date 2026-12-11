/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourPrimeBox
public import DimensionGrowth.DependencyTypes
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourGoodReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.MaximalLinearConicReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective
import all DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointProjective

/-! From the marked two-prime estimate to the original projective height
in every dimension over a fixed number field. -/
public noncomputable section
open Module NumberField MvPolynomial
namespace DimensionGrowth.PlaneConicFour
open EllipticArtinSchreier

/-- The marked four-output family after the common-plane case has the
sharp original-height estimate with any vertex. -/
theorem markedSharp (good : Claim.goodReduction) (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (budget : Claim.arithmeticDisplacementBudget)
    (ruled : RuledMarkedStrata) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ residualFamily F) := by
  by_cases hn : 8≤n
  · obtain ⟨c,pos,p,T,box⟩ := markedPrimeBox base ι orth fourier budget ruled K n hn
    let family (k : Type) [Field k] (F : Poly k n) := residualFamily F
    apply sharp_of_scaledIntegralBoxes K n (family K) LinePoint.scale
    apply cubicIntegralBox_of_residueEstimate good K n p family (3/4) (5/4) (by norm_num) (by norm_num) _ ⟨c,pos,T,box⟩
    obtain ⟨d,certificate⟩ := reductionCertificate K n
    refine ⟨d,?_⟩
    rintro F T two hom width G geo ⟨cod,shape⟩
    obtain ⟨z,nz,norm,keep⟩ := certificate F T two hom width geo cod shape
    exact ⟨z,nz,norm,fun l _ ρ unit ↦ ⟨(keep l ρ unit).1,(keep l ρ unit).2.2⟩⟩
  refine ⟨1,one_pos,?_⟩
  rintro F _ B _ ⟨_,M,⟨L,onto,_⟩,_⟩
  exact (hn (by simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective onto)).elim

/-- The six geometric counting parents and the three Fourier and arithmetic
parents of `Claim.maximalLinearComponent` give its full conclusion from the ruled marked strata. -/
theorem maximalLinearComponent_of_ruledStrata (good : Claim.goodReduction) (base : EtaleData) (ι : Coeff →+* ℂ)
    (ruled : RuledMarkedStrata) : Inference.maximalLinearComponent (base.withGeometricRanks ι) := by
  intro small finite plane skew points line fourier orth budget
  apply (maximalLinearComponent_iff_fourOutputConic small finite plane skew points line).mpr
  intro K _ _ n
  have main := markedSharp good base ι orth fourier budget.2 ruled K n
  apply ((plane K n).2.withEpsilon.union main.withEpsilon).monoFamily
  rintro F B _ ⟨cod,M,model,conic⟩
  by_cases common : containsPlane M.base
  · exact Or.inl ⟨cod,M,model,common⟩
  · exact Or.inr ⟨cod,M,model,conic,common⟩

end DimensionGrowth.PlaneConicFour
