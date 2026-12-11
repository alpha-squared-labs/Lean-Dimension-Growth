/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryCohomology
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierChartUnionBoundary
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseGraphCompactification
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension

/-! The complement inside the affine fibre may acquire points at infinity.
Its schematic image still has the dimension of the interior boundary,
on any proper compactification of the original fibre closure. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections
open scoped EtaleCompactSections.BoundaryCoefficients
set_option quotPrecheck false
variable {K R : Type} [Field K] [CommRing R] {U V Z X : Scheme.{0}}

/-- The finite-type bound of SGA 4, X, Corollary 4.3, as formulated by
`Scheme.etaleCohomologicalDimension_le_two_mul_add` in AxiomMath/Stacks. The input concerns ordinary cohomology and uses no
hypotheses on a choice of dense open or compactification. -/
def FourierFiniteTypeDimensionBound (K : Type) [Field K] (e : ℕ) : Prop :=
  ∀ (Y : Scheme.{0}) (f : Y ⟶ Spec (.of K)) [CompactSpace Y] [QuasiSeparatedSpace Y]
    [LocallyOfFiniteType f], topologicalKrullDim Y ≤ e →
      Y.etaleCohomologicalDimension ≤ ((2*e : ℕ) : ℕ∞) + (Spec (.of K)).etaleCohomologicalDimension

/-- The scheme-theoretic closure of a closed part of the interior has the
same dimension, even when that part is reducible or empty. -/
theorem compactBoundaryClosure_dimension (i : Z ⟶ V) [IsClosedImmersion i]
    (j : V ⟶ X) [IsOpenImmersion j] (f : X ⟶ Spec (.of K)) [IsProper f] :
    topologicalKrullDim (i ≫ j).image = topologicalKrullDim Z := by
  let h := i ≫ j
  let π := h.imageι ≫ f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have : TopologicalSpace.NoetherianSpace V := j.isOpenEmbedding.isInducing.noetherianSpace
  have : TopologicalSpace.NoetherianSpace Z := i.isClosedEmbedding.isInducing.noetherianSpace
  have : QuasiCompact h := inferInstance
  have : IsOpenImmersion h.toImage := inferInstance
  exact le_antisymm (topologicalKrullDim_le_of_isOpenImmersion_of_denseRange K π h.toImage
    h.toImage.denseRange)
    h.toImage.isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- Excision in degrees 2e+2 and above when the closed interior boundary
has Krull dimension at most e. The only dimension input is for ordinary
étale cohomology of schemes of finite type over the ground field. -/
def compactCohomology_exciseLowerDimension [IsSepClosed K]
    (u : U ⟶ V) (j : V ⟶ X) [IsOpenImmersion u] [IsOpenImmersion j]
    (i : Z ⟶ V) [IsClosedImmersion i] (f : X ⟶ Spec (.of K)) [IsProper f]
    (outside : (Set.range u)ᶜ ⊆ Set.range i) (e : ℕ) (dim : topologicalKrullDim Z ≤ e)
    (bound : FourierFiniteTypeDimensionBound K e) (F : Sheaf V.smallEtaleTopology (ModuleCat.{0} R))
    (N : ℕ) (pos : 0 < N) (ann : N • 𝟙 F = 0) (q : ℕ) (high : 2*e < q) :
    compactCohomology j F (q+1) ≃+ compactCohomology (u ≫ j)
      ((arithmeticPullback u (ModuleCat.{0} R)).obj F) (q+1) := by
  let h := i ≫ j
  let W := h.image
  let π := h.imageι ≫ f
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace π
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsNoetherian W := {}
  have cd := bound W π ((compactBoundaryClosure_dimension i j f).trans_le dim)
  rw [EtaleNearbyCycles.geometricField_cohomologicalDimension K,add_zero] at cd
  apply compactCohomology_interiorBoundary u j h.imageι _ F N pos ann (2*e) q cd high
  intro v hv
  obtain ⟨z,rfl⟩ := outside hv
  exact ⟨h.toImage z,congrArg (fun (a : Z ⟶ X) ↦ a z) h.toImage_imageι⟩

end DimensionGrowth
