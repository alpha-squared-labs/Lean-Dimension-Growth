/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightActualMonodromyDetection
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightDenseTowerRestriction

/-! Top-weight detection from realizations of the restricted character-order
towers on the marked principal rows. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 620000
attribute [local instance] moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
attribute [local irreducible] characterOrder characterCoefficientField

/-- Realizability on an affine open of a given character-order diagram.
The smooth base supplies geometric unibranchness when applying this input. -/
@[expose] def characterTowerRealizableOnOpen {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (F : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X) : Prop :=
  ∃ (V : X.Opens) (_ : IsAffineOpen V) (_ : IrreducibleSpace V.toScheme) (u : GeometricPoint V.toScheme),
    isRealizableCharacterTower ι ψ u (V.ι ≫ f) (F ⋙ etaleModuleInverseImage (characterOrder ι ψ) V.ι)

variable (raw : EtaleData) (ι : Coeff →+* ℂ)
local notation "seed" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))
local notation "H" => ((seed).withBettiGraphRanks ι).withGeometricRanks ι

/-- The geometric input is required only on the surviving marked rows
of the original arithmetic principal refinement. -/
@[expose] def MarkedOrderPrincipalTowerRealizations : Prop :=
  OnMarkedOrderPrincipalRows raw ι <| @fun _ K R _ _ _ _ _ _ _ _ _ _ _ ψ _ _ _ _ F ↦
    characterTowerRealizableOnOpen (Spec.algebraMap K R) ι ψ F

/-- Realizability on some nonempty irreducible affine open of each marked
principal row suffices for detection on the original arithmetic model. -/
theorem arithmeticSeed_detectTopWeight_of_openCharacterTowers
    (realizations : MarkedOrderPrincipalTowerRealizations raw ι) : Claim.detectTopWeight (H) := by
  apply arithmeticSeed_detectTopWeight_of_markedOrderDenseRealizations raw ι
  intro k _ _ p n b A ψ i odd nt size desc hi K _ I g d R S f _ _ _ pos cut one a live w B _ T et J tr rows cmp
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  have : IsIntegral (Spec (.of R)) := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth f
  have : IsNormal (Spec (.of R)) := isNormal_of_smooth_over_field f
  obtain ⟨V,aff,irr,u,good⟩ := realizations A ψ i odd nt size desc hi K I g d pos cut one a live T et J cmp
  have : Smooth (V.ι ≫ f) := inferInstance
  have : IsNormal V.toScheme := isNormal_of_smooth_over_field (V.ι ≫ f)
  intro fin
  exact denseOpenIotaRealizable_of_restrictedCharacterTower ι ψ isGeometricallyUnibranch_of_isNormal f
    _ (rows i) (cmp.lisse i) V aff isGeometricallyUnibranch_of_isNormal u good

end DimensionGrowth.Deligne
