/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightZeroCharacterTower
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericPrecisionRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightAdicRealizationDescent
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightCompactTowerIsogenies
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightFiniteEtaleRealizability

/-! Finite étale compact direct image of an actual torsion character-order tower
with realizable binary-adic model. The result holds on the entire chart. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
  Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 10000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
attribute [local irreducible] characterOrder characterCoefficientField

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (B : BigEtaleSite.{0}) {X Y : B.Scheme}
  [IsNoetherian X.obj] [IsNoetherian Y.obj] [IrreducibleSpace Y.obj]
  (unib : IsGeometricallyUnibranch Y.obj) (y : GeometricPoint Y.obj)
  (g : X ⟶ Y) [IsFinite (B.inclusion.map g)] [Etale (B.inclusion.map g)]
  (J : CompactificationOf (Over.mk (B.inclusion.map g)))
local notation "O" => ↥(characterOrder ι ψ)
variable (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X.obj)
local notation "row" i:arg => D ⋙ lowerShriekHomology (O) (B.inclusion.map g) J (i)
local notation "sourceLisse" => ∀ t, IsFiniteTypeLocallyConstant (O) X.obj.smallEtaleTopology (D.obj t)
local notation "tors" => ∀ t, ∃ n : ℕ, (2^n : ℕ) • 𝟙 (D.obj t) = 0
local notation "res" X:arg => etaleModuleRestrictScalars (algebraMap ℤ_[2] (O)) (X).obj

omit [AlgebraicGeometry.IsNoetherian X.obj] in
include unib in
/-- Lisse dyadically torsion levels stay finite and lisse, at any
chosen geometric stalk and in every integral cohomological degree. -/
theorem finiteEtaleOrderRows_finiteLisse (lc : sourceLisse) (kill : tors) (i : ℤ) :
    FiniteLissePrecisionAt ι ψ y (row i) := by
  have noeth : AlgebraicGeometry.IsNoetherian (B.inclusion.obj Y) := ‹AlgebraicGeometry.IsNoetherian Y.obj›
  let : CompactSpace (B.inclusion.obj Y) := noeth.toCompactSpace
  let : QuasiSeparatedSpace (B.inclusion.obj Y) := @IsLocallyNoetherian.quasiSeparatedSpace _ noeth.toIsLocallyNoetherian
  have ht (t : ℕᵒᵖ) : ∃ n : ℕ, 0 < n ∧ n • 𝟙 (D.obj t) = 0 := by
    obtain ⟨n,eq⟩ := kill t
    exact ⟨2^n,by positivity,eq⟩
  apply finiteLissePrecision_of_dyadicExponents ι ψ unib y (row i)
  · intro t
    by_cases hi : i = 0
    · subst i
      exact isFiniteTypeLocallyConstant_congr _ _ ((finite_compactRowZeroIso (B.inclusion.map g) J D ht).app t).symm
        (isFiniteTypeLocallyConstant_finiteEtalePushforward_modules.{0,0,0} (B.inclusion.map g) (O) _ (lc t))
    · exact isFiniteTypeLocallyConstant_congr _ _
        (finite_compactRow_isZero (B.inclusion.map g) J D ht i hi t).isoZero.symm (isFiniteTypeLocallyConstant_zero _ _)
  · intro t
    obtain ⟨n,h⟩ := kill t
    exact ⟨n,EtaleCompactSections.coefficientAnnihilator_map (lowerShriekHomology (O) (B.inclusion.map g) J i) h⟩

include unib in
/-- At a finite étale stage, a realizable lisse adic model gives
an arithmetic real companion of the actual order row without shrinking. -/
theorem finiteEtaleOrderRows_realizable (lc : sourceLisse) (kill : tors)
    (f : Y.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f] (G : LAdicSheaf.{0,1} B X 2)
    (lisse : G.IsLisse) (real : LAdicSheaf.IsIotaRealizable B X 2 (B.inclusion.map g ≫ f) G
      (ι.comp (algebraMap ℚ_[2] Coeff)))
    (prec : ℕᵒᵖ ⥤ ℕᵒᵖ) [prec.Initial] (model : DyadicallyIsogenous (LAdicSheaf.padicTower B X 2 G) (prec ⋙ D ⋙ res X))
    (i : ℤ) : isRealizableCharacterTower ι ψ y f (row i) := by
  cases i with
  | negSucc m => exact (negativeCompactOrderRows ι ψ unib y f (B.inclusion.map g) J D _ (Int.negSucc_lt_zero m)).2
  | ofNat i =>
    have sq : IsPullback (B.inclusion.map (𝟙 X)) (B.inclusion.map g) (B.inclusion.map g) (B.inclusion.map (𝟙 Y)) := by
      change IsPullback (𝟙 _) (B.inclusion.map g) (B.inclusion.map g) (𝟙 _)
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    let F := LAdicSheaf.higherDirectImageShriek B 2 g J (LAdicSheaf.inverseImage (𝟙 X) G) i
    have out := compactOrderTower_adicIsogeny (algebraMap ℤ_[2] (O)) B g J g J (𝟙 X) (𝟙 Y) sq G D prec i model
    let e : ((row i) ⋙ etaleModuleInverseImage (O) (B.inclusion.map (𝟙 Y))) ≅ (row i) :=
      Functor.isoWhiskerLeft (row i) (etaleModuleInverseImageIdIso (O) Y.obj) ≪≫ (row i).rightUnitor
    have out' := out.trans (DyadicallyIsogenous.of_iso (Functor.isoWhiskerLeft prec (Functor.isoWhiskerRight e (res Y))))
    have hreal := LAdicSheaf.IsIotaRealizable.inverseImage 2 (B.inclusion.map g ≫ f) (𝟙 X) real
      (fun s ↦ s.property)
    let loc := finiteEtaleOrderRows_finiteLisse ι ψ B unib y g J D lc kill i
    exact (characterTower_realizable_iff_adic_of_isogeny ι ψ B unib f y (row i) prec loc.lisse F out').mpr
      (finiteEtale_compactRows_lisseRealizable B g J (LAdicSheaf.inverseImage (𝟙 X) G) f _
        (lisse.inverseImage (𝟙 X)) hreal i).2

end DimensionGrowth.Deligne
