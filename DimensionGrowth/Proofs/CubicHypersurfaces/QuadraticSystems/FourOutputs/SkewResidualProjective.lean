/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.SkewResidualPrimeBox
public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.SkewLinesGoodReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixProjective

/-! The first assertion of the count for a skew-line pair or plane conic in the base over every
fixed number field. -/

public noncomputable section
open NumberField MvPolynomial
namespace DimensionGrowth
open EllipticArtinSchreier

/-- Four independent quadrics through two geometric skew lines, with
arbitrary quaternary cubic residual and original vertex, give the
uniform sharp bound at every relative projective height. -/
theorem twoSkew_sharp (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι))
    (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget)
    (difference : Claim.twoPrimeDifference) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ geomNormal F 4 4 (fun M ↦ twoSkew M.base)) := by
  let family (k : Type) [Field k] (F : Poly k n) := geomNormal F 4 4 (fun M ↦ twoSkew M.base)
  obtain ⟨c,pos,p,B₀,box⟩ := twoSkew_primeBox base ι orth fourier budget difference K n
  apply sharp_of_scaledIntegralBoxes K n (family K)
  · intro F a geo nz model
    exact geomNormal_cubic_scale geo.1 nz model
  exact cubicIntegralBox_of_residueEstimate good K n p family (3/4) (5/4) (by norm_num) (by norm_num)
    (skewLines_reductionCertificate K n) ⟨c,pos,B₀,box⟩

end DimensionGrowth
