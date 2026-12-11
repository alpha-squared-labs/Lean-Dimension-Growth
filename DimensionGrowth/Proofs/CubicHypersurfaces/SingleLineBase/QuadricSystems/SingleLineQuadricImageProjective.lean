/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricMixedClassification
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneManuscriptBound
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineSurfaceTranslationThreshold

/-! Uniform projective counting for the whole quadric surface image in the single-line count with
surface image. The remaining four-output problem is the cubic surface image. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth
open SingleLineOrdinaryRuling BinaryOutputCoordinates

/-- The geometric single base line and three binary square outputs suffice at
all original heights. The residual cubic and original vertex are arbitrary. -/
theorem singleLineQuadricImage_sharp_of_open (good : Claim.goodReduction) (H : EtaleData)
    (hEndpointOrthogonality : EndpointOrthogonality.OpenEndpointOrthogonality H) (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4
      (fun M ↦ singleLine M.base ∧ M.hasBinarySquareOutputs)) := by
  obtain ⟨c,pc,one⟩ := SingleLineRankOneQuadric.sharpOfOpenOrthogonality good H hEndpointOrthogonality fourier fibre K n
  obtain ⟨d,_,two⟩ := rankTwo_sharp_of_open good H hEndpointOrthogonality fourier fibre K n
  refine ⟨max c d,pc.trans_le (le_max_left ..),?_⟩
  rintro F geo B big ⟨cod,M,model,line,square⟩
  have pos : 0≤B^((n:ℝ)-2+0) := Real.rpow_nonneg (by linarith) _
  rcases squarePresentation_mixedCases model line square with rank|rank
  · exact (one F geo B big ⟨cod,rank⟩).weaken (mul_le_mul_of_nonneg_right (le_max_left ..) pos)
  · exact (two F geo B big ⟨cod,rank⟩).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) pos)

theorem singleLineQuadricImage_sharp (good : Claim.goodReduction) (H : EtaleData)
    (hEndpointOrthogonality : Claim.nonsplitOrthogonality H) (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4
      (fun M ↦ singleLine M.base ∧ M.hasBinarySquareOutputs)) :=
  singleLineQuadricImage_sharp_of_open good H hEndpointOrthogonality fourier fibre K n

/-- The sharp four-output surface estimate follows from the quadratic and
cubic image counts. It uses the original geometric base-line and image-dimension tests. -/
theorem singleLineFourOutputSharp_of_cubicImage (good : Claim.goodReduction) (H : EtaleData)
    (hEndpointOrthogonality : EndpointOrthogonality.OpenEndpointOrthogonality H) (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H)
    (h : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4 NormalForms.singleLineCubicImage)) :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4
        (fun M ↦ singleLine M.base ∧ affineDim (Set.range M.mapValue)=3)) := by
  intro K _ _ n
  obtain ⟨c,pc,cubic⟩ := h K n
  obtain ⟨d,_,quad⟩ := singleLineQuadricImage_sharp_of_open good H hEndpointOrthogonality fourier fibre K n
  refine ⟨max c d,pc.trans_le (le_max_left ..),?_⟩
  rintro F geo B big ⟨cod,M,model,shape⟩
  have pos : 0≤B^((n:ℝ)-2+0) := Real.rpow_nonneg (by linarith) _
  obtain ⟨line,d,P,hom,irr,ideal,branch⟩ := (singleLineSurfaceShapes_iff M).mpr shape
  rcases branch with ⟨_,_,sq⟩|⟨rfl,ternary⟩
  · exact (quad F geo B big ⟨cod,M,model,line,sq⟩).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) pos)
  · have spec : M.singleLineSurfaceShapes := ⟨line,3,P,hom,irr,ideal,Or.inr ⟨rfl,ternary⟩⟩
    exact (cubic F geo B big ⟨cod,M,model,spec,P,hom,irr,ideal⟩).weaken
      (mul_le_mul_of_nonneg_right (le_max_left ..) pos)

/-- The sole surface equation still requiring a sharp count has degree three. -/
theorem singleLineSurfaceImage_iff_cubicImage_of_open (finite : Claim.lineAndIsolatedPoints)
    (five : Claim.fiveOutputsOneLine) (good : Claim.goodReduction) (H : EtaleData)
    (hEndpointOrthogonality : EndpointOrthogonality.OpenEndpointOrthogonality H) (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) :
    Claim.singleLineSurfaceImage ↔ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4 NormalForms.singleLineCubicImage) := by
  constructor
  · intro h K _ _ n
    obtain ⟨c,pc,count⟩ := (singleLineSurfaceImage_iff_surfaceShapes finite five).mp h K n
    exact ⟨c,pc,fun F geo B big ⟨cod,M,model,shape,_⟩ ↦ count F geo B big ⟨cod,M,model,shape⟩⟩
  exact fun h ↦ (singleLineSurfaceImage_iff_fourSharp finite five).mpr
    (singleLineFourOutputSharp_of_cubicImage good H hEndpointOrthogonality fourier fibre h)

theorem singleLineSurfaceImage_iff_cubicImage (finite : Claim.lineAndIsolatedPoints)
    (five : Claim.fiveOutputsOneLine) (good : Claim.goodReduction) (H : EtaleData)
    (hEndpointOrthogonality : Claim.nonsplitOrthogonality H) (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H) :
    Claim.singleLineSurfaceImage ↔ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4 NormalForms.singleLineCubicImage) :=
  singleLineSurfaceImage_iff_cubicImage_of_open finite five good H hEndpointOrthogonality fourier fibre

/-- For a given pencil threshold, the remaining cubic-image family can also
exclude all the original square spaces whose height cube is within the box. -/
theorem singleLineSurfaceImage_iff_cubicImageAboveThreshold (finite : Claim.lineAndIsolatedPoints)
    (five : Claim.fiveOutputsOneLine) (good : Claim.goodReduction) (H : EtaleData)
    (hEndpointOrthogonality : Claim.nonsplitOrthogonality H) (fourier : Claim.fourierSupport H) (fibre : GeometricFibreRanks H)
    (A : ℝ) :
    Claim.singleLineSurfaceImage ↔ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      sharp K n (fun F B ↦ singularCodim F 3 ∧ geomNormal F 4 4 NormalForms.singleLineCubicImage ∧
        (∀ V,pencilDirections F V → A<planeHeight V) ∧ ∀ U,squareDirections F U → B<planeHeight U^3) := by
  rw [singleLineSurfaceImage_iff_aboveTranslationThreshold finite five A]
  constructor
  · exact fun h K _ _ n ↦ (h K n).1
  intro h K _ _ n
  obtain ⟨c,pc,quad⟩ := singleLineQuadricImage_sharp good H hEndpointOrthogonality fourier fibre K n
  exact ⟨h K n,c,pc,fun F geo B big ⟨cod,⟨M,model,shape,square⟩,_⟩ ↦
    quad F geo B big ⟨cod,M,model,shape.1,square⟩⟩

end DimensionGrowth
