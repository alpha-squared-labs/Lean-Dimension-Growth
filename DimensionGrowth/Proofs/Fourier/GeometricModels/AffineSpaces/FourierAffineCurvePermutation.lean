/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveGenericComparison
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierOpenCurveBinaryVanishing
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageExact
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleIntegralParameterCoverCohomology

/-! Ordinary cohomology of binary permutation coefficients on the affine
parameter curve. The normalization surjects onto the projective line, so
at least one point at infinity is available in its divisor calculation. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace DimensionGrowth
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] finiteCoverNormalization_open

variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    (D : Polynomial K) {V : Scheme.{0}} [IsIntegral V]
    (h : V ⟶ parameterOpen D) [IsFinite h] [Etale h]
local notation "c" => parameterCompactification K D
local notation "v" => h ≫ (c).j
local notation "i" => (v).toNormalization
local notation "g" => (v).fromNormalization
local notation "Ab₀" => AddCommGrpCat.{0}
local notation "push" => (etaleBaseChange h).sheafPushforwardContinuous Ab₀ (parameterOpen D).smallEtaleTopology V.smallEtaleTopology
local notation "coeff" a:arg => (constantSheaf V.smallEtaleTopology Ab₀).obj (AddCommGrpCat.of (ZMod (2^a)))

omit [IsAlgClosed K] [NeZero (2 : K)] in
/-- The completed cover has a closed point over infinity. -/
theorem fourierParameterCover_closedOverInfinity :
    ∃ o : closedPoints (v).normalization, (g) o.val = parameterInfinity K := by
  have : IsFinite (g) := ParameterProjectiveLine.parameterCover_normalization_finite K D h
  have : IsIntegral (c).Xbar := ParameterProjectiveLine.lineIntegral K
  have : IsDominant (v) := (v).isDominant_of_isOpenMap (v).isOpenMap
  have : IsDominant ((i) ≫ (g)) := by rw [Scheme.Hom.toNormalization_fromNormalization]; infer_instance
  have : IsDominant (g) := IsDominant.of_comp (i) (g)
  obtain ⟨x,hx⟩ := (surjective_of_isDominant_of_isClosed_range (g) (g).isClosedMap.isClosed_range).surj (parameterInfinity K)
  have : CompactSpace (v).normalization := QuasiCompact.compactSpace_of_compactSpace ((g) ≫ (c).p)
  have closed := (ParameterProjectiveLine.infinityClosedPoint K).property.preimage (g).continuous
  obtain ⟨o,over,cl⟩ := closed.exists_closed_singleton ⟨x,hx⟩
  exact ⟨⟨o,cl⟩,over⟩

include h in
/-- The ordinary groups on the original integral affine cover vanish in
every degree at least two, at every binary precision. -/
theorem fourierParameterCover_ordinaryBinaryHigher (a d : ℕ) :
    Subsingleton (ordinaryTwoPowerCohomology V a (d+2)) := by
  have : IsFinite (g) := ParameterProjectiveLine.parameterCover_normalization_finite K D h
  obtain ⟨o,over⟩ := fourierParameterCover_closedOverInfinity D h
  obtain ⟨dim,sm⟩ := integralParameterCover_smooth D h
  apply fourierOpenCurve_binaryHigher ((g) ≫ (c).p) (i) dim o _ a d
  rintro ⟨y,hy⟩
  apply (notMem_parameterLineChart_iff K _).mpr rfl
  refine ⟨parameterInclusion D (h y),?_⟩
  exact (congrArg (fun f : V ⟶ (c).Xbar ↦ f y) (v).toNormalization_fromNormalization).symm.trans
    ((congrArg (g) hy).trans over)

/-- The finite direct image of the constant cyclic sheaf therefore has
the same affine vanishing, including for covers of even degree. -/
theorem fourierAffineCurve_permutationHigher (a d : ℕ) :
    Subsingleton (Sheaf.H.{0} ((push).obj (coeff a)) (d+2)) := by
  have := fourierParameterCover_ordinaryBinaryHigher D h a d
  exact (finiteDirectImageCohomology h (EtaleBaseChange.finite_coverLiftNeighborhoods h) (coeff a) (d+2)).injective.subsingleton

section Generic
variable [IsIntegral (parameterOpen D)]
local notation "Φ" => (Scheme.pointSmallEtale (geometricPoint (genericPoint (parameterOpen D)))).sheafFiber (A := Ab₀)

/-- A global comparison with a permutation sheaf need only be an
isomorphism generically. No condition on its closed stalks is required. -/
theorem fourierAffineCurve_genericallyPermutationHigher {F : Sheaf (parameterOpen D).smallEtaleTopology Ab₀}
    (a : ℕ) (u : F ⟶ (push).obj (coeff a)) (generic : IsIso ((Φ).map u)) (d : ℕ) :
    Subsingleton (Sheaf.H.{0} F (d+2)) := by
  have : IsIntegral (c).Xbar := ParameterProjectiveLine.lineIntegral K
  have dim := openCurve_dimension (c).p (ParameterProjectiveLine.lineDimension K) (c).j
  have := fourierAffineCurve_permutationHigher D h a d
  exact (fourierCurve_genericIso_cohomology ((c).j ≫ (c).p) dim.le u generic d).injective.subsingleton
end Generic

end DimensionGrowth
