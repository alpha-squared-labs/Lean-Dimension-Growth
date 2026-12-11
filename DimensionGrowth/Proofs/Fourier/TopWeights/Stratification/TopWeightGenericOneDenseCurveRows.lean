/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightAffineCurveDenseOrderRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightZeroBoundaryExcision
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightDenseCurveBoundary
public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightResidualPrecisionTransport
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal

/-! The generic-dimension-one induction step on an irreducible source with
a dense smooth curve open. All three compact rows use their actual source
coefficients, and the ambient row uses the specified original compactification. -/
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
/-- A single nonempty smooth relative curve open suffices on this irreducible
source of generic fibre dimension at most one. Neither its closed complement
nor the whole source is assumed smooth. -/
theorem genericOne_denseCurve_compactOrderRows
    (dim : topologicalKrullDim ((B.inclusion.map g).fiber (genericPoint S.obj)) ≤ 1)
    (C : X.obj.Opens) (ne : (C : Set X.obj).Nonempty) [SmoothOfRelativeDimension 1 (C.ι ≫ B.inclusion.map g)] :
    ∃ W : S.obj.Opens, IsAffineOpen W ∧ (W : Set S.obj).Nonempty ∧ ∀ [IrreducibleSpace W.toScheme] (y : GeometricPoint W.toScheme) (i : ℤ),
      finiteRealizableOnOpen ι ψ f (row i) W y := by
  let g₀ : X.obj ⟶ S.obj := B.inclusion.map g
  have : IsNoetherian (B.inclusion.obj X) := ‹IsNoetherian X.obj›
  obtain ⟨A,aff,⟨v,hv⟩,_,affMap,smooth,Z,z,closed,cover,low⟩ := exists_affineCurve_with_zeroBoundary g₀ dim C ne
  have : IsLocallyNoetherian S.obj := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian S.obj := ⟨⟩
  have : IsNoetherian (B.inclusion.obj S) := ‹IsNoetherian S.obj›
  have : QuasiCompact (B.inclusion.map g) := quasiCompact_of_compactSpace _
  have : IsAffine A.toScheme := aff
  have : Nonempty A.toScheme := ⟨⟨v,hv⟩⟩
  have : IrreducibleSpace A.toScheme := A.ι.isOpenEmbedding.irreducibleSpace
  have : IsLocallyNoetherian A.toScheme := isLocallyNoetherian_of_isOpenImmersion A.ι
  have : IsNoetherian A.toScheme := ⟨⟩
  have : Smooth (A.ι ≫ g₀) := SmoothOfRelativeDimension.smooth 1 _
  have : IsNormal A.toScheme := AlgebraicGeometry.isNormal_of_smooth (A.ι ≫ g₀)
  have : LocallyOfFiniteType z := ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mp ((IsClosedImmersion.iff_isFinite_and_mono _).mp closed).1).2
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian z
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace z
  have : IsNoetherian Z := ⟨⟩
  let U' := B.obj A.toScheme (BigEtaleOver.contains_opens B X.property A)
  let Z' := B.obj Z (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact z X.property)
  let u : U' ⟶ X := ObjectProperty.homMk A.ι
  let z' : Z' ⟶ X := ObjectProperty.homMk z
  let a := u ≫ g
  have : IsOpenImmersion (B.inclusion.map u) := inferInstanceAs (IsOpenImmersion A.ι)
  have : IsClosedImmersion (B.inclusion.map z') := closed
  have : IsNoetherian Z'.obj := ‹IsNoetherian Z›
  have : IsNoetherian U'.obj := ‹IsNoetherian A.toScheme›
  have : IrreducibleSpace U'.obj := ‹IrreducibleSpace A.toScheme›
  have : IsNormal U'.obj := ‹IsNormal A.toScheme›
  have : LocallyOfFiniteType (B.inclusion.map a) := locallyOfFiniteType_comp A.ι g₀
  have : IsAffineHom (B.inclusion.map a) := affMap
  have : SmoothOfRelativeDimension 1 (B.inclusion.map a) := smooth
  have : QuasiCompact f := quasiCompact_of_compactSpace _
  have : IsSeparated f := inferInstanceAs (IsSeparated f)
  have : IsNoetherianRing (O) := IsNoetherianRing.of_finite ℤ_[2] (O)
  have hcl := mem_closedPoints_of_isOpenImmersion (B.inclusion.map u) (B.inclusion.map g ≫ f)
  have ra := LAdicSheaf.IsIotaRealizable.inverseImage 2 (B.inclusion.map g ≫ f) u re hcl
  have wa := LAdicSheaf.IsPointwiseMixedOfWeightLE.inverseImage X 2 u (B.inclusion.map g ≫ f) wt hcl
  have eq : B.inclusion.map u ≫ B.inclusion.map g ≫ f = B.inclusion.map a ≫ f := (Category.assoc _ _ _).symm
  simp only [eq] at ra wa
  let x := geometricPointAt A.toScheme ⟨v,hv⟩
  let L := J.restrictOpen A.ι
  obtain ⟨W,_,⟨q,hq⟩,good⟩ := affineCurve_denseCompactOrderRows ι ψ p n card away B isGeometricallyUnibranch_of_isNormal x a L f
    (D ⋙ pull A.ι) d (resid.inverseImage A.ι) (LAdicSheaf.inverseImage u G) (ls.inverseImage u) ra weight wa prec
    (orderModel_inverseImage (algebraMap ℤ_[2] (O)) B u G D prec model)
  have : Nonempty W.toScheme := ⟨⟨q,hq⟩⟩
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  let y := geometricPointAt W.toScheme ⟨q,hq⟩
  exact compactOrderRows_of_zeroBoundary ι ψ B u z' cover g J L (J.restrictClosed z) f D (resid.choose ()) kill G ls re prec model low
    ⟨W,inferInstance,y,good y⟩

end DimensionGrowth.Deligne
