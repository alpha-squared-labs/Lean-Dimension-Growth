/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericRadicialLisse
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightRadicialCharacterTowers
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedOrderPullback

/-! Topological invariance for the actual marked coefficient-order towers.
Both finite lisse precision and arithmetic realizability descend through a
finite universal homeomorphism. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 280000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {X Y : Scheme.{0}} [IrreducibleSpace X] [IrreducibleSpace Y] (hX : IsGeometricallyUnibranch X)
    (hY : IsGeometricallyUnibranch Y) (x : GeometricPoint X) (g : Y ⟶ X) [UniversalHomeomorphism g]
    (y : GeometricPoint Y) (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X)
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" => etaleModuleInverseImage.{0,0} (O) g
local notation "D'" => D ⋙ etaleModuleInverseImage.{0,0} (O) g

omit [IrreducibleSpace Y] in
include hX in
/-- Finite lisse precision at any given mark descends from the inverse image
along a universal homeomorphism, including the underlying finite stalks. -/
theorem finiteLissePrecision_radicialDescent (l : FiniteLissePrecisionAt ι ψ y (D')) : FiniteLissePrecisionAt ι ψ x D := by
  have := etaleModuleInverseImage_isEquivalence_of_universalHomeomorphism (O) g
  have := etaleModuleDirectImage_isEquivalence_of_universalHomeomorphism (O) g
  have lc (t : ℕᵒᵖ) := isFiniteTypeLocallyConstant_congr _ (O)
    ((asIso (etaleModuleInverseImageAdj (O) g).unit).app (D.obj t)).symm
    ((Fourier.radicialDirectImage_lisse (O) g ((pull).obj (D.obj t))).mpr (l.lisse t))
  let P := (nonempty_finiteEtaleFiberFunctorIso X (y.map g) x).some
  have := isIso_arithmeticMonodromyTowerToStalk hX x D lc (Iso.refl (finiteEtaleFiberFunctor x))
  have := isIso_arithmeticMonodromyTowerToStalk hX x D lc P
  refine ⟨lc,fun t ↦ ?_⟩
  let e := (etaleModuleStalkPullbackIso (O) g y.hom).app (D.obj t) ≪≫
    ((asIso (arithmeticMonodromyTowerToStalk x D P)).symm ≪≫ asIso (arithmeticMonodromyTowerToStalk x D (Iso.refl _))).app t
  have : Finite (((pull) ⋙ (Scheme.pointSmallEtale y.hom).sheafFiber (A:=ModuleCat.{1} (O))).obj (D.obj t)) := l.finite t
  exact Finite.of_equiv _ e.toLinearEquiv.toEquiv

variable [IsFinite g] (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local instance : LocallyOfFiniteType g := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType g).mp inferInstance).2

include hX hY in
/-- Descent of the original compact-row tower across a finite radicial
parameter change. No downstairs lissity or dimension is required. -/
theorem finiteRealizable_radicialDescent (l : FiniteLissePrecisionAt ι ψ y (D'))
    (r : isRealizableCharacterTower ι ψ y (g ≫ f) (D')) :
    FiniteLissePrecisionAt ι ψ x D ∧ isRealizableCharacterTower ι ψ x f D := by
  let ld := finiteLissePrecision_radicialDescent ι ψ hX x g y D l
  exact ⟨ld,(characterTowerRealizable_iff_radicial ι ψ hX hY f g x y D ld.lisse).mp r⟩

end DimensionGrowth.Deligne
