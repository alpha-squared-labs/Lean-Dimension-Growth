/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterTowerLissity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyZeroComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LowerShriekHomologyFiniteDirectImage

/-! A vanishing order tower has the zero-dimensional real companion.
This covers empty source pieces and compact rows outside their support. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf Matrix
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 330000
attribute [local instance] HasDerivedCategory.standard IrreducibleSpace.connectedSpace moduleCat_hasLimitsOfSize

variable {k K : Type} [Field k] [Fintype k] [Field K] [Finite K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {Y : Scheme.{0}} [IrreducibleSpace Y] (unib : IsGeometricallyUnibranch Y) (y : GeometricPoint Y)
    (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) Y)
local notation "O" => ↥(characterOrder ι ψ)
local notation "L" => ↥(characterCoefficientField ι ψ)
local notation "pt" => (Scheme.pointSmallEtale y.hom).sheafFiber (A:=ModuleCat.{1} (O))
local notation "M" => arithmeticMonodromyFraction (orderToCharacterField ι ψ) y D

include unib in
/-- Zero at every precision gives finite lisse stalks and realizability
of the original coefficient-order representation. -/
theorem zeroCharacterTower_realizable (hz : ∀ t, IsZero (D.obj t)) :
    FiniteLissePrecisionAt ι ψ y D ∧ isRealizableCharacterTower ι ψ y f D := by
  have lc (t : ℕᵒᵖ) := isFiniteTypeLocallyConstant_congr _ (O) (hz t).isoZero.symm
    (isFiniteTypeLocallyConstant_zero Y.smallEtaleTopology (O))
  have stalk (t : ℕᵒᵖ) := (pt).map_isZero (hz t)
  have zD : IsZero (D ⋙ (pt)) := Functor.isZero _ stalk
  let e := arithmeticMonodromyTowerToStalk y D (Iso.refl (finiteEtaleFiberFunctor y))
  have : IsIso e := isIso_arithmeticMonodromyTowerToStalk unib y D lc _
  have z : IsZero (arithmeticMonodromyTower y D).V := zD.of_iso (asIso e)
  have zz : IsZero (M).V := (ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)).map_isZero
    ((lim : (ℕᵒᵖ ⥤ ModuleCat.{1} (O)) ⥤ ModuleCat.{1} (O)).map_isZero z)
  have : Subsingleton (M).V := ModuleCat.isZero_iff_subsingleton.mp zz
  have finite : Module.Finite (L) (M).V := Module.Finite.of_finite
  refine ⟨⟨lc,fun t ↦ by have := ModuleCat.isZero_iff_subsingleton.mp (stalk t); infer_instance⟩,finite,?_⟩
  have empty : IsEmpty (Fin (Module.finrank (L) (M).V * Module.finrank ℚ_[2] (L))) := by
    rw [Module.finrank_zero_of_subsingleton,zero_mul]
    infer_instance
  refine ⟨0,1,by exact continuous_const,fun v a ↦ ?_⟩
  simp only [Matrix.charpoly_isEmpty,one_mul,Polynomial.coeff_one]
  split <;> simp

variable {X : Scheme.{0}} (g : X ⟶ Y) (J : CompactificationOf (Over.mk g))
    (P : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X)
local notation "row" a:arg => P ⋙ lowerShriekHomology (O) g J (a)

include unib in
/-- Compact rows on the empty piece have the zero companion in all degrees. -/
theorem emptySourceOrderRows [IsEmpty X] (i : ℤ) :
    FiniteLissePrecisionAt ι ψ y (row i) ∧ isRealizableCharacterTower ι ψ y f (row i) :=
  zeroCharacterTower_realizable ι ψ unib y f (row i) fun d ↦
    (lowerShriekHomology (O) g J i).map_isZero (isZero_etaleModules_of_isEmpty (O) X (P.obj d))

include unib in
/-- Negative degrees of the actual compact row of any order diagram
carry the zero companion, even over nonempty source pieces. -/
theorem negativeCompactOrderRows (i : ℤ) (hi : i < 0) :
    FiniteLissePrecisionAt ι ψ y (row i) ∧ isRealizableCharacterTower ι ψ y f (row i) := by
  apply zeroCharacterTower_realizable ι ψ unib y f (row i)
  intro t
  let A := (DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} (O) X) (0:ℤ)).obj (P.obj t)
  let H := derivedLowerShriek.{0,0} g J (O)
  have : (H.obj A).IsGE 0 := isGE_derivedLowerShriek_obj (O) g J A 0
  exact (DerivedCategory.Plus.isZero_homology_of_isGE (H.obj A) 0 i hi).of_iso
    ((lowerShriekHomologyIsoSingle (O) g J i).app (P.obj t))

end DimensionGrowth.Deligne
