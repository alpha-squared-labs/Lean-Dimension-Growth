/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricImageProjective

/-! The projected cubic surface image in the original number-field
height, and the full surface-image conclusion of the single-line count with surface image. -/
public noncomputable section
namespace DimensionGrowth.SingleLineCubicScroll

/-- Uniform in the coefficients, with every original vertex and every height. -/
theorem cubicImage_sharp_of_open (good : Claim.goodReduction) (H : EtaleData)
    (hEndpointOrthogonality : EndpointOrthogonality.OpenEndpointOrthogonality H) (fourier : Claim.fourierSupport H)
    (fibre : GeometricFibreRanks H) :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4 NormalForms.singleLineCubicImage) :=
  sharp_of_reductionCertificate_of_open good H hEndpointOrthogonality fourier fibre reductionCertificate

theorem cubicImage_sharp (good : Claim.goodReduction) (H : EtaleData)
    (hEndpointOrthogonality : Claim.nonsplitOrthogonality H) (fourier : Claim.fourierSupport H)
    (fibre : GeometricFibreRanks H) :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4 NormalForms.singleLineCubicImage) :=
  cubicImage_sharp_of_open good H hEndpointOrthogonality fourier fibre

theorem singleLineSurfaceImage_of_open (finite : Claim.lineAndIsolatedPoints) (five : Claim.fiveOutputsOneLine)
    (good : Claim.goodReduction) (H : EtaleData) (hEndpointOrthogonality : EndpointOrthogonality.OpenEndpointOrthogonality H)
    (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) : Claim.singleLineSurfaceImage :=
  (singleLineSurfaceImage_iff_cubicImage_of_open finite five good H hEndpointOrthogonality fourier fibre).mpr
    (cubicImage_sharp_of_open good H hEndpointOrthogonality fourier fibre)

theorem singleLineSurfaceImage (finite : Claim.lineAndIsolatedPoints) (five : Claim.fiveOutputsOneLine)
    (good : Claim.goodReduction) (H : EtaleData) (hEndpointOrthogonality : Claim.nonsplitOrthogonality H)
    (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) : Claim.singleLineSurfaceImage :=
  singleLineSurfaceImage_of_open finite five good H hEndpointOrthogonality fourier fibre

/-- Both image degrees give the sharp four-output estimate, including every vertex, before
adjoining the other base-line cases in `Claim.lineAndIsolatedPoints` and
`Claim.fiveOutputsOneLine`. -/
theorem fourOutputSharp_of_open (good : Claim.goodReduction) (H : EtaleData)
    (hEndpointOrthogonality : EndpointOrthogonality.OpenEndpointOrthogonality H) (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4
        (fun M ↦ singleLine M.base ∧ affineDim (Set.range M.mapValue)=3)) :=
  singleLineFourOutputSharp_of_cubicImage good H hEndpointOrthogonality fourier fibre (cubicImage_sharp_of_open good H hEndpointOrthogonality fourier fibre)

/-- The single-line surface-image inference uses the descended open at both endpoints. -/
theorem inference_of_open (good : Claim.goodReduction) (H : EtaleData)
    (hEndpointOrthogonality : EndpointOrthogonality.OpenEndpointOrthogonality H) (fibre : GeometricFibreRanks H) :
    Inference.singleLineSurfaceImage H :=
  fun finite five _ fourier _ ↦ singleLineSurfaceImage_of_open finite five good H hEndpointOrthogonality fourier fibre

/-- The single-line surface-image inference takes geometric trace orthogonality and fibre
comparison on the same realization, together with the Fourier support hypothesis. -/
theorem inference (good : Claim.goodReduction) (H : EtaleData)
    (hEndpointOrthogonality : Claim.nonsplitOrthogonality H) (fibre : GeometricFibreRanks H) :
    Inference.singleLineSurfaceImage H :=
  inference_of_open good H hEndpointOrthogonality fibre

end DimensionGrowth.SingleLineCubicScroll
