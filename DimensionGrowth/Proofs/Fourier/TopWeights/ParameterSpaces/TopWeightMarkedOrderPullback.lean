/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterTowerLissity
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightDenseTowerRestriction
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusTwistStalk

/-! Pullback of the finite-lisse and companion assertions at an arbitrary new
mark on any parameter chart preserving the residue fields of closed points. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 310000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y] (hX : IsGeometricallyUnibranch X)
    (hY : IsGeometricallyUnibranch Y) (x : GeometricPoint X) (g : Y ⟶ X) (y : GeometricPoint Y)
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X) (l : FiniteLissePrecisionAt ι ψ x D)
local notation "O" => ↥(characterOrder ι ψ)
local notation "D'" => D ⋙ etaleModuleInverseImage.{0,0} (O) g

omit [IrreducibleSpace Y] in
include hX l in
/-- Lissity on the whole base identifies all marked stalks at each precision,
so finiteness at one stalk is preserved by any inverse image. -/
theorem finiteLissePrecision_pullback : FiniteLissePrecisionAt ι ψ y (D') := by
  let z := y.map g
  let P := (nonempty_finiteEtaleFiberFunctorIso X z x).some
  have a := isIso_arithmeticMonodromyTowerToStalk hX x D l.lisse (Iso.refl (finiteEtaleFiberFunctor x))
  have b := isIso_arithmeticMonodromyTowerToStalk hX x D l.lisse P
  refine ⟨fun t ↦ isFiniteTypeLocallyConstant_sheafPullback X.smallEtaleTopology Y.smallEtaleTopology (O)
    (Stacks.EtaleCohomology.smallEtaleBaseChange g) (CoverPreserving.of_isContinuous _ _ _) _ (l.lisse t),?_⟩
  intro t
  have : Finite ((D ⋙ (Scheme.pointSmallEtale x.hom).sheafFiber (A:=ModuleCat.{1} (O))).obj t) := l.finite t
  let e := ((asIso (arithmeticMonodromyTowerToStalk x D (Iso.refl _))).symm ≪≫
    asIso (arithmeticMonodromyTowerToStalk x D P)).app t ≪≫ ((etaleModuleStalkPullbackIso (O) g y.hom).app (D.obj t)).symm
  exact Finite.of_equiv _ e.toLinearEquiv.toEquiv

variable (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    (deg : ∀ v : closedPoints Y, residueFieldMapDegree g v = 1)
local notation "C" => ↥(characterCoefficientField ι ψ)
local notation "A" => arithmeticMonodromyFraction (orderToCharacterField ι ψ) x D

include hX hY deg l in
/-- A residue-degree-one pullback preserves the Frobenius companion of the
original order tower, for any choices of marks on both bases. -/
theorem finiteRealizable_pullback_degree_one (r : isRealizableCharacterTower ι ψ x f D) :
    FiniteLissePrecisionAt ι ψ y (D') ∧ isRealizableCharacterTower ι ψ y (g ≫ f) (D') := by
  obtain ⟨fin,m,τ,ct,hτ⟩ := r
  let P := (nonempty_finiteEtaleFiberFunctorIso X (y.map g) x).some
  let π := (etaleFundamentalGroupMulEquiv P).toMonoidHom.comp (etaleFundamentalGroupMap g y).toMonoidHom
  let ρ := restrictScalarsRep (Module.finBasis ℚ_[2] (C)) (monodromyMatrixRepresentation (A) (Module.finBasis (C) _))
  obtain ⟨finite,pol⟩ := restrictedCharacterTower_closedCharpoly ι ψ hX f x D l.lisse hY g deg y P
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  refine ⟨finiteLissePrecision_pullback ι ψ hX x g y D l,finite,m,τ.comp π,ct.comp
    ((continuous_etaleFundamentalGroupMulEquiv P).comp (etaleFundamentalGroupMap g y).continuous),?_⟩
  intro v n
  have closed := g.closedPoints_subset_preimage_closedPoints v.property
  rw [←pol v]
  change (ι.comp (algebraMap ℚ_[2] Coeff)) (((((ρ.comp π) (geometricFrobeniusFamily (g ≫ f) y v)).val.charpoly) *
    ((τ.comp π) (geometricFrobeniusFamily (g ≫ f) y v)).val.charpoly).coeff n) ∈ _
  rw [coefficientCharpoly_pullback_pow f (g ≫ f) g x y P ρ v closed,
    coefficientCharpoly_pullback_pow f (g ≫ f) g x y P τ v closed,deg,pow_one,pow_one]
  exact hτ ⟨g v.val,closed⟩ n

end DimensionGrowth.Deligne
