/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightDenseTowerRestriction
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightRadicialRealizability

/-! Descent of the actual character-order tower on a lisse arithmetic
stratum under the finite universal homeomorphism in smooth reduction. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
attribute [local instance] moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
attribute [local irreducible] characterOrder characterCoefficientField

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) {S T : Scheme.{0}} [IrreducibleSpace S] [IrreducibleSpace T]
    (hS : IsGeometricallyUnibranch S) (hT : IsGeometricallyUnibranch T)
    (f : S ⟶ Spec (.of K)) [LocallyOfFiniteType f] (g : T ⟶ S) [IsFinite g] [UniversalHomeomorphism g]
    (x : GeometricPoint S) (u : GeometricPoint T)
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) S)
local notation "O" => ↥(characterOrder ι ψ)
local notation "L" => ↥(characterCoefficientField ι ψ)
local notation "Q" => orderToCharacterField ι ψ
local notation "i₀" => ι.comp (algebraMap ℚ_[2] Coeff)
local notation "up" => D ⋙ etaleModuleInverseImage (O) g
local notation "M" => arithmeticMonodromyFraction (Q) x D
local notation "M'" => arithmeticMonodromyFraction (Q) u (up)
local notation "ρ" => restrictScalarsRep (Module.finBasis ℚ_[2] (L)) (monodromyMatrixRepresentation (M) (Module.finBasis (L) _))
local instance : LocallyOfFiniteType g := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType g).mp inferInstance).2

include hS hT in
/-- Realizability descends and ascends on the full inverse-image
coefficient diagram. Neither finiteness assumption at the marks is needed. -/
theorem characterTowerRealizable_iff_radicial
    (lc : ∀ n, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (O) S.smallEtaleTopology (D.obj n)) :
    isRealizableCharacterTower ι ψ u (g ≫ f) (up) ↔ isRealizableCharacterTower ι ψ x f D := by
  let P := (nonempty_finiteEtaleFiberFunctorIso S (u.map g) x).some
  let π := (etaleFundamentalGroupMulEquiv P).toMonoidHom.comp (etaleFundamentalGroupMap g u).toMonoidHom
  obtain ⟨e⟩ := characterTowerFraction_pullbackIso ι ψ hS x D lc hT g u P
  have deg := residueFieldMapDegree_of_finiteUniversalHomeomorphism f g
  constructor
  · rintro ⟨fin,m,τ,ct,real⟩
    have : Module.Finite (L) (M).V := Module.Finite.equiv e.symm.toLinearEquiv
    obtain ⟨_,pol⟩ := restrictedCharacterTower_closedCharpoly ι ψ hS f x D lc hT g deg u P
    refine ⟨inferInstance,(iotaRealizable_iff_of_finiteUniversalHomeomorphism f g x u P (i₀) (ρ)).mp ?_⟩
    refine ⟨m,τ,ct,fun v j ↦ ?_⟩
    let h := geometricFrobeniusFamily (g ≫ f) u v
    change (i₀) ((((ρ) (π h)).val.charpoly * (τ h).val.charpoly).coeff j) ∈ _
    rw [pol v]
    exact real v j
  · rintro ⟨fin,real⟩
    obtain ⟨fin',pol⟩ := restrictedCharacterTower_closedCharpoly ι ψ hS f x D lc hT g deg u P
    obtain ⟨m,τ,ct,roots⟩ := (iotaRealizable_iff_of_finiteUniversalHomeomorphism f g x u P (i₀) (ρ)).mpr real
    refine ⟨fin',m,τ,ct,fun v j ↦ ?_⟩
    rw [←pol v]
    exact roots v j

end DimensionGrowth.Deligne
