/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericOneDenseCurveRows
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericPureSmoothTests
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericNormalCompactification
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DimensionFormula

/-! A nonempty smooth open in an irreducible family of generic relative
dimension at most one can also have relative dimension zero. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius Stacks.ConstantSheaf Topology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 320000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace qsNoetherian
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (p n : ℕ) [Fact p.Prime] [CharP K p] (card : Fintype.card K = p^n) (away : 2 ≠ p)
    (B : BigEtaleSite.{0}) {X S : B.Scheme} [IsNoetherian X.obj] [IrreducibleSpace X.obj]
    [IsIntegral S.obj] [IsNormal S.obj] [IsAffine S.obj]
    (g : X ⟶ S) [LocallyOfFiniteType (B.inclusion.map g)] [IsSeparated (B.inclusion.map g)]
    (J : CompactificationOf (Over.mk (B.inclusion.map g))) (f : S.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X.obj)
    (kill : ∀ t, ∃ n : ℕ, (2^n : ℕ) • 𝟙 (D.obj t) = 0)
    (d : ℕ) (resid : ResiduallyGeneratedPrecisionFamily (characterOrder ι ψ) (2^d) (fun _ : Unit ↦ D))
    (G : LAdicSheaf.{0,1} B X 2) (ls : G.IsLisse)
    (re : LAdicSheaf.IsIotaRealizable B X 2 (B.inclusion.map g ≫ f) G (ι.comp (algebraMap ℚ_[2] Coeff)))
    (weight : ℤ) (wt : LAdicSheaf.IsPointwiseMixedOfWeightLE B X 2 (B.inclusion.map g ≫ f) G (p^n) (ι.comp (algebraMap ℚ_[2] Coeff)) weight)
    (prec : ℕᵒᵖ ⥤ ℕᵒᵖ) [prec.Initial] (model : DyadicallyIsogenous (LAdicSheaf.padicTower B X 2 G)
      (prec ⋙ D ⋙ etaleModuleRestrictScalars (algebraMap ℤ_[2] (characterOrder ι ψ)) X.obj))
local notation "O" => ↥(characterOrder ι ψ)
local notation "pull" v:arg => etaleModuleInverseImage.{0,0} (O) (v)
local notation "row" i:arg => D ⋙ lowerShriekHomology (O) (B.inclusion.map g) J (i)

include card away kill resid ls re wt model in
/-- A nonempty smooth open suffices without specifying its relative
dimension. In relative dimension zero, density recovers the generic
dimension of the whole source. -/
theorem genericOne_smoothOpen_compactOrderRows
    (dim : topologicalKrullDim ((B.inclusion.map g).fiber (genericPoint S.obj)) ≤ 1)
    (C : X.obj.Opens) (ne : (C : Set X.obj).Nonempty) [Smooth (C.ι ≫ B.inclusion.map g)] :
    ∃ W : S.obj.Opens, IsAffineOpen W ∧ (W : Set S.obj).Nonempty ∧ ∀ [IrreducibleSpace W.toScheme] (y : GeometricPoint W.toScheme) (i : ℤ),
      finiteRealizableOnOpen ι ψ f (row i) W y := by
  have : IsNoetherian (B.inclusion.obj X) := ‹IsNoetherian X.obj›
  have : IsLocallyNoetherian S.obj := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian S.obj := ⟨⟩
  have : IsNoetherian (B.inclusion.obj S) := ‹IsNoetherian S.obj›
  have : IsIntegral (B.inclusion.obj S) := ‹IsIntegral S.obj›
  have : QuasiCompact (B.inclusion.map g) := quasiCompact_of_compactSpace _
  have : Nonempty C.toScheme := ne.to_subtype
  have : IrreducibleSpace C.toScheme := C.ι.isOpenEmbedding.irreducibleSpace
  have : IsDominant C.ι := ⟨by change Dense (Set.range C.ι.base); rw [C.range_ι]; exact C.isOpen.dense ne⟩
  have same := Fourier.genericFiber_dimension_denseOpen (S:=S.obj) C.ι (B.inclusion.map g)
  obtain ⟨r,le,rel⟩ := Fourier.exists_pureSmoothDimension_le_of_genericFiber (S:=S.obj) (C.ι ≫ B.inclusion.map g) (n:=1)
    (by simpa only [Nat.cast_one] using same.symm.le.trans dim)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le with rfl | rfl
  · apply genericZero_compactOrderRows ι ψ B g J f D (resid.choose ()) kill G ls re prec model
    apply same.le.trans
    simpa only [Nat.cast_zero] using topologicalKrullDim_fiber_le_of_smoothOfRelativeDimension 0 (C.ι ≫ B.inclusion.map g) (genericPoint S.obj)
  · exact genericOne_denseCurve_compactOrderRows ι ψ p n card away B g J f D kill d resid G ls re weight wt prec model dim C ne

end DimensionGrowth.Deligne
