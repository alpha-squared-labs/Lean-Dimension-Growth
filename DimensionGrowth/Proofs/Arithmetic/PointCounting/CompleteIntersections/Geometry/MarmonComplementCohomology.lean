/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonLefschetzComplement
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricAffineVanishing
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic

/-! Ordinary étale cohomology of the open complement of homogeneous
equations, over a separably closed field and at every binary precision. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.EtaleCohomology.MayerVietoris
namespace DimensionGrowth.Marmon
open EtaleCompactSections
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- For the complement of `r+1` hypersurfaces in projective `n`-space,
the ordinary étale cohomology of any sheaf killed by `2^a` vanishes
above `n+r`. The opens and the coefficient sheaf are taken on the
geometric complement itself. -/
theorem projectiveComplement_binaryVanishing {k : Type} [Field k] [IsSepClosed k] [NeZero (2 : k)]
    {n r : ℕ} (fs : Fin (r+1) → Poly k (n+1)) (ds : Fin (r+1) → ℕ)
    (hom : ∀ i, (fs i).IsHomogeneous (ds i+1)) (a : ℕ) :
    FourierAnnihilatorBound (projectiveComplement fs).toScheme (2^a) (n+r) := by
  let 𝒜 := homogeneousSubmodule (Fin (n+1)) k
  let P := AlgebraicGeometry.Proj 𝒜
  let U := projectiveComplement fs
  let π := Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))
  have : Algebra.FiniteType (𝒜 0) (Poly k (n+1)) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  have onto : Function.Surjective (algebraMap k (𝒜 0)) := by
    intro f
    have homogeneous := (MvPolynomial.mem_homogeneousSubmodule _ _).mp f.property
    exact ⟨_,Subtype.ext (((totalDegree_eq_zero_iff_eq_C).mp
      ((totalDegree_zero_iff_isHomogeneous (p := f.val)).mpr homogeneous)).symm)⟩
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)))) :=
    IsClosedImmersion.spec_of_surjective _ onto
  have : LocallyOfFiniteType π := inferInstanceAs (LocallyOfFiniteType (_ ≫ _))
  have dim : topologicalKrullDim P ≤ n := by
    simpa [P,𝒜] using Stacks.ProjectiveSpace.topologicalKrullDim_le k (Fin (n+1))
  intro F ann q high
  let e := Functor.IsDenseSubsite.sheafEquiv (topology U.toScheme) U.toScheme.smallEtaleTopology
    (AsSmall.down : Site U.toScheme ⥤ U.toScheme.Etale) AddCommGrpCat.{1}
  have : e.symm.functor.Additive := ⟨rfl⟩
  have : e.inverse.Additive := ‹e.symm.functor.Additive›
  let G := e.inverse.obj F
  have kill := coefficientAnnihilator_map e.inverse ann
  have : Subsingleton (Sheaf.H.{1} G q) := by
    apply projectiveComplement_vanishing fs ds hom G _ q high
    intro V aff inside j hj
    let W := U.ι ⁻¹ᵁ V
    have : IsAffine W.toScheme := aff.preimage_of_isOpenImmersion U.ι (by simpa [U] using inside)
    let f := W.ι ≫ U.ι
    have dimW := f.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans dim
    have bound := fourierGeometricAffineVanishing n k (f ≫ π) dimW a
    let restrict := opensRestriction U.toScheme W
    have : restrict.Additive := ⟨rfl⟩
    have := fourierMayerVietoris_modelVanishing W.toScheme bound _ (coefficientAnnihilator_map restrict kill) j hj
    exact (h'OpensAddEquivH U.toScheme W G j).injective.subsingleton
  exact (fourierMayerVietoris_siteComparison U.toScheme F q).symm.injective.subsingleton

end DimensionGrowth.Marmon
