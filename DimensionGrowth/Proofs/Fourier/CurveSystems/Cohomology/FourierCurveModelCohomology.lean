/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveModelComparison
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveComponentVanishing
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageExact
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySplitThickeningBaseChange

/-! Compact cohomology on any proper model of a shared curve chart, with
arbitrary module coefficients and without a normality assumption on the target. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U X Y : Scheme.{0}} (i : U ⟶ X) (j : U ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    {R : Type} [CommRing R]

/-- A finite modification which is an isomorphism over the given open
preserves its compact cohomology in every degree. -/
def sharedOpen_compactCohomology (h : X ⟶ Y) [IsFinite h] (sq : IsPullback (𝟙 U) i j h)
    (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} R)) (n : ℕ) :
    compactCohomology j F n ≃+ compactCohomology i F n := by
  let idIso := Functor.sheafPushforwardContinuousId' (EndpointOrthogonality.thickeningSiteId U) (ModuleCat.{0} R) U.smallEtaleTopology
  let cmp := (extensionByZero j R).mapIso (idIso.symm.app F) ≪≫ properDirectImageExtensionByZeroIso sq F
  let H := sheafCompose Y.smallEtaleTopology (forget₂ (ModuleCat R) AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} Y.smallEtaleTopology n
  exact (H.mapIso cmp).addCommGroupIsoToAddEquiv.trans
    (finiteDirectImageCohomology h (EtaleBaseChange.finite_coverLiftNeighborhoods h) (compactAbelianSheaf i F) n)

variable {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)] [IsIntegral U] [CompactSpace U]
    (D : K[X]) (π : U ⟶ parameterOpen D) [IsFinite π] [Etale π]
    (p : Y ⟶ Spec (.of K)) [IsProper p]
local notation "C" => parameterCompactification K D
local notation "v" => π ≫ (C).j
local notation "N" => (v).normalization
local notation "u" => (v).toNormalization
attribute [local instance] finiteCoverNormalization_open

/-- The cohomology of the original proper model agrees with that of the
finite cover's normalization, for every module sheaf on the chart. -/
def parameterCurve_compactModelEquiv
    (over : π ≫ parameterStructure D = j ≫ p)
    (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} R)) (n : ℕ) :
    compactCohomology j F n ≃+ compactCohomology u F n := by
  have : IsFinite (v).fromNormalization := ParameterProjectiveLine.parameterCover_normalization_finite K D π
  have : IsIntegral N := inferInstanceAs (IsIntegral (Scheme.Hom.normalization (X := U) (Y := (C).Xbar) (v)))
  let f := (v).fromNormalization ≫ (C).p
  have : IsNoetherian N := {
    toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f }
  obtain ⟨dim,sm⟩ := integralParameterCover_smooth D π
  have fac : u ≫ f = j ≫ p := by
    dsimp only [f]
    rw [← Category.assoc,Scheme.Hom.toNormalization_fromNormalization,Category.assoc,(C).obj.ι_π]
    exact over
  let ex := smoothProperCurve_sharedOpen u j f dim p fac
  let h := ex.choose
  have : IsFinite h := ex.choose_spec.1
  exact sharedOpen_compactCohomology u j h ex.choose_spec.2.2 F n

end DimensionGrowth.EtaleCompactSections
