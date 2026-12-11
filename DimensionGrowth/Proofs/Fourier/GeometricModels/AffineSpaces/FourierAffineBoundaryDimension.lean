/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierZariskiLeray
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierZariskiAffineRestriction
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleCurveTopSupport
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierZariskiSpaceDimension

/-! For `Claim.fourierSupport` the general ordinary dimension bound reduces to its affine
case.  There is no restriction on the number of irreducible components
or the affine covering of the actual compactified boundary. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open scoped EtaleCompactSections.BoundaryCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The geometric affine bound from Stacks 0F0V at a fixed upper
dimension d, in the universe of the original finite-field fibres. -/
def FourierAffineDimensionBound (K : Type) [Field K] (d : ℕ) : Prop :=
  ∀ (Y : Scheme.{0}) [IsAffine Y] (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f],
    topologicalKrullDim Y ≤ d → Y.etaleCohomologicalDimension ≤ d

/-- The ordinary étale bound on all finite-type schemes follows from the
affine bound by change of topology and Zariski dimension vanishing. -/
theorem fourierFiniteTypeDimensionBound_of_affine {K : Type} [Field K] [IsSepClosed K]
    (d : ℕ) (affine : FourierAffineDimensionBound K d) : FourierFiniteTypeDimensionBound K d := by
  intro X f _ _ _ dim
  rw [EtaleNearbyCycles.geometricField_cohomologicalDimension K,add_zero]
  apply X.etaleCohomologicalDimension_le
  intro F tors q high
  apply fourierEtaleCohomology_zero_of_zariskiAffineSections X d d _ F _ q
    (by exact_mod_cast (show ((d+d : ℕ) : ℕ∞) < q by simpa [two_mul] using high))
  · intro G n hn
    have : SpectralSpace X := {}
    let J := Opens.grothendieckTopology X
    let : HasSheafify J AddCommGrpCat.{1} :=
      GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,0} J
    have : EnoughInjectives (Sheaf J AddCommGrpCat.{1}) :=
      (Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J AddCommGrpCat.{1}).enoughInjectives
    let : HasExt.{1} (Sheaf J AddCommGrpCat.{1}) := hasExt_of_enoughInjectives.{1} _
    exact fourierZariskiCohomology_zero_of_dimension X d G n dim hn
  intro U aff i hi
  have : IsAffine U.toScheme := aff
  have bound := affine U.toScheme (U.ι ≫ f)
    (U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans dim)
  exact fourierZariskiAffineSections_zero_of_etaleDimension X U F tors d i bound hi

/-- The untwisted support statement on the original parameter and
frequency space, using affine geometric bounds only in positive boundary
dimension and smooth constant top groups only in dimension at least two. -/
theorem fourierSupport_of_affineBoundaryTopRank (H : EtaleData) (fourier : Claim.perverseFourierInput H)
    (affine : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e,
      FourierAffineDimensionBound (Alg k) (e+1))
    (top : ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 → ∀ e,
      FourierStacksExtTopDegree (Alg k) (e+2))
    (compare : FourierConstructibleTopRankComparison H) : supportStatement H false :=
  fourierSupport_of_constructibleTopRank_from_surfaces H fourier
    (fun k _ _ odd e ↦ fourierFiniteTypeDimensionBound_of_affine _ (affine k odd e)) top compare

end DimensionGrowth
