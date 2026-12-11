/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedAllDimensions
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightActualDenseTowerDetection

/-! Top-weight detection on the common arithmetic étale realization. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius Topology MvPolynomial
namespace DimensionGrowth.Deligne
open BettiPhaseGraph BettiIncidenceBaseChange EllipticArtinSchreier KummerSign DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 850000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
attribute [local irreducible] characterOrder characterCoefficientField

variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "seed" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
local notation "H" => ((seed).withBettiGraphRanks ι).withGeometricRanks ι
local notation "loc" I:arg g:arg => Localization.Away (Ideal.Quotient.mk (I) (g))

/-- The signed compact towers on the arithmetic graph realize every
surviving row of the shared fourth-moment seed. -/
theorem arithmeticSeed_detectTopWeight : Claim.detectTopWeight (H) := by
  apply arithmeticSeed_detectTopWeight_of_openCharacterTowers raw ι
  intro k _ _ p n b A ψ i odd nt size desc hi K _ I g d R S f _ _ _ pos cut one a live w B _ T et J tr rows cmp
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  have : IsIntegral (Spec (.of R)) := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth f
  have : IsNormal (Spec (.of R)) := isNormal_of_smooth_over_field f
  let := ((algebraMap K R).comp (algebraMap k K)).toAlgebra
  obtain ⟨W,aff,⟨x,hx⟩,good⟩ := markedOrderCompactRows_allDimensions ((0 : Fin 2).natAdd n) w tr ι ψ odd f et J
  have : Nonempty W.toScheme := ⟨⟨x,hx⟩⟩
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  let y := geometricPointAt W.toScheme ⟨x,hx⟩
  exact ⟨W,aff,inferInstance,y,(good y i).2⟩

end DimensionGrowth.Deligne
