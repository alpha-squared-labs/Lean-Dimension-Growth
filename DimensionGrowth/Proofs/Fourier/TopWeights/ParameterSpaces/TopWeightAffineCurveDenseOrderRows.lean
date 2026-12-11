/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveOrderParameterOpen
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightCompactResidualPrecisionFamily
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightCommonRealizableOpen
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightZeroCharacterTower
import all DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedAllPrecisionOpen

/-! An actual smooth affine relative curve with a dyadic residual family
has finite lisse compact order rows and companions on a single marked open. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius Stacks.ConstantSheaf Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (p n : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card K = p^n) (away : 2 ≠ p)
    (B : BigEtaleSite.{0}) {X S : B.Scheme} [IsNoetherian X.obj] [IrreducibleSpace X.obj]
    (unib : IsGeometricallyUnibranch X.obj) (x : GeometricPoint X.obj)
    [IsNoetherian S.obj] [IsIntegral S.obj] [IsNormal S.obj]
    (g : X ⟶ S) [LocallyOfFiniteType (B.inclusion.map g)] [IsAffineHom (B.inclusion.map g)] [SmoothOfRelativeDimension 1 (B.inclusion.map g)]
    (J : CompactificationOf (Over.mk (B.inclusion.map g))) (f : S.obj ⟶ Spec (.of K))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X.obj)
    (d : ℕ) (resid : ResiduallyGeneratedPrecisionFamily (characterOrder ι ψ) (2^d) (fun _ : Unit ↦ D))
    (G : LAdicSheaf.{0,1} B X 2) (ls : G.IsLisse)
    (re : LAdicSheaf.IsIotaRealizable B X 2 (B.inclusion.map g ≫ f) G (ι.comp (algebraMap ℚ_[2] Coeff)))
    (weight : ℤ) (wt : LAdicSheaf.IsPointwiseMixedOfWeightLE B X 2 (B.inclusion.map g ≫ f) G (p^n) (ι.comp (algebraMap ℚ_[2] Coeff)) weight)
    (prec : ℕᵒᵖ ⥤ ℕᵒᵖ) [prec.Initial] (model : DyadicallyIsogenous (LAdicSheaf.padicTower B X 2 G)
      (prec ⋙ D ⋙ etaleModuleRestrictScalars (algebraMap ℤ_[2] (characterOrder ι ψ)) X.obj))
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" v:arg => etaleModuleInverseImage.{0,0} (O) (v)
local notation "row" i:arg => D ⋙ lowerShriekHomology (O) (B.inclusion.map g) J (i)

include unib x card away resid ls re wt model in
/-- The original compactification computes all integer degrees on the same
nonempty affine parameter open for every choice of its geometric point. -/
theorem affineCurve_denseCompactOrderRows :
    ∃ W : S.obj.Opens, IsAffineOpen W ∧ (W : Set S.obj).Nonempty ∧ ∀ [IrreducibleSpace W.toScheme] (y : GeometricPoint W.toScheme) (i : ℤ),
      finiteRealizableOnOpen ι ψ f (row i) W y := by
  have : Smooth (B.inclusion.map g) := SmoothOfRelativeDimension.smooth 1 _
  have : IsNoetherianRing (O) := IsNoetherianRing.of_finite ℤ_[2] (O)
  have : Finite ((O) ⧸ Ideal.span ({((2^d : ℕ) : O)} : Set (O))) := by
    simpa only [characterOrderLevel,Nat.cast_pow,Nat.cast_ofNat,Ideal.span_singleton_pow] using characterOrderLevel_finite ι ψ d
  let D₀ := fun _ : Unit ↦ D
  have src := finiteLissePrecision_of_residualFamily ι ψ unib x D₀ d resid ()
  have rt := (characterTower_realizable_iff_adic_of_isogeny ι ψ B unib (B.inclusion.map g ≫ f) x D prec src.lisse G model).mpr re
  have generic : genericPoint S.obj ∈ genericPoints S.obj := by rw [genericPoints_eq_singleton]; exact Set.mem_singleton _
  obtain ⟨A,ha,finite⟩ := residualPrecisionFamily_compactImage (O) B (B.inclusion.map g) J D₀ (2^d) (pow_pos (by decide) _) resid generic
  obtain ⟨C,hC,real⟩ := curveOrderRows_realizableOnOpen ι ψ p n card away B unib x g J f D₀ (fun _ ↦ G) (fun _ ↦ weight) prec
    (fun _ ↦ model) (fun _ ↦ src) (fun _ ↦ rt) (fun _ ↦ ls) (fun _ ↦ wt)
  obtain ⟨s,hs⟩ := nonempty_preirreducible_inter A.isOpen C.isOpen ⟨_,ha⟩ hC
  obtain ⟨W,aff,mem,sub⟩ := exists_isAffineOpen_mem_and_subset (show s ∈ A ⊓ C from hs)
  have range : Set.range W.ι.base ⊆ (A : Set S.obj) := by rw [Scheme.Opens.range_ι]; exact le_trans sub inf_le_left
  refine ⟨W,aff,⟨s,mem⟩,?_⟩
  intro ir y i
  have ub : IsGeometricallyUnibranch W.toScheme := isGeometricallyUnibranch_of_isNormal
  have hf := finite ub y W.ι range
  have lf : FiniteLissePrecisionAt ι ψ y ((row i) ⋙ pull W.ι) := finiteLissePrecision_of_residualFamily ι ψ ub y _ d hf ((),i)
  cases i with
  | ofNat j => exact ⟨lf,real W (le_trans sub inf_le_right) ub y () j lf⟩
  | negSucc j =>
    apply zeroCharacterTower_realizable ι ψ ub y (W.ι ≫ f)
    intro t
    exact (pull W.ι).map_isZero ((Fourier.compactSingle_negative (B.inclusion.map g) J (D.obj t) (Int.negSucc_lt_zero j)).of_iso
      ((lowerShriekHomologyIsoSingle (O) (B.inclusion.map g) J _).app (D.obj t)))

end DimensionGrowth.Deligne
