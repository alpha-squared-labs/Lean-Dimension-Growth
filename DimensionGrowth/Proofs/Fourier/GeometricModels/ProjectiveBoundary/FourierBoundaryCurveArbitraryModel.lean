/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryCurvePhase

/-! Higher compact cohomology of the actual regular phase sheaf on an
affine integral curve, on every original proper model. Neither the
phase nor the extension of its cover across infinity is prescribed. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] finiteCoverNormalization_open

/-- Arbitrary module sheaves on an integral affine curve give the same
compact cohomology in all degrees at least two on any two proper models. -/
def fourierAffineCurve_compareModels {K A R : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)]
    [CommRing R] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] (dim : ringKrullDim A=1)
    {X Y : Scheme.{0}} (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] (p : X ⟶ Spec (.of K)) [IsProper p]
    (over : j ≫ p=Spec.algebraMap K A) (i : Spec (.of A) ⟶ Y) [IsOpenImmersion i]
    (g : Y ⟶ Spec (.of K)) [IsProper g] (over' : i ≫ g=Spec.algebraMap K A)
    (F : Sheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} R)) (d : ℕ) :
    compactCohomology j F (d+2) ≃+ compactCohomology i F (d+2) := by
  apply Classical.choice
  obtain ⟨t,nt,D,_,π,fin,et,line,small⟩ := CurveInterpolation.exists_finite_etale_specAway K A dim
  have : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors nt)
  let u := Spec.algebraMap A (Localization.Away t)
  have ran : Set.range u=(PrimeSpectrum.basicOpen t : Set (PrimeSpectrum A)) := PrimeSpectrum.localization_away_comap_range _ _
  have finite : Finite {x : Spec (.of A) // x ∉ Set.range u} := by
    change Finite (↥((Set.range u)ᶜ : Set (Spec (.of A))))
    apply Set.Finite.to_subtype
    rw [ran,PrimeSpectrum.basicOpen_eq_zeroLocus_compl,compl_compl];exact small
  have base : π ≫ parameterStructure D=u ≫ Spec.algebraMap K A := by
    have hs : parameterStructure D=Spec.algebraMap K (Localization.Away D) := by
      rw [parameterStructure,parameterInclusion,←Spec.map_comp]
      apply congrArg Spec.map
      ext z
      exact (IsScalarTower.algebraMap_apply K (Polynomial K) (Localization.Away D) z).symm
    rw [hs,line]
    change Spec.algebraMap K (Localization.Away t)=Spec.map _ ≫ Spec.map _
    rw [←Spec.map_comp]
    apply congrArg Spec.map
    ext z
    exact IsScalarTower.algebraMap_apply K A (Localization.Away t) z
  let F' := (arithmeticPullback u (ModuleCat.{0} R)).obj F
  refine ⟨?_⟩
  exact ((compactCohomology_cofiniteInterior u j p F d).trans
    (parameterCurve_compactModelEquiv (u ≫ j) D π p (by rw [Category.assoc,over];exact base) F' (d+2))).trans
    (((compactCohomology_cofiniteInterior u i g F d).trans
      (parameterCurve_compactModelEquiv (u ≫ i) D π g (by rw [Category.assoc,over'];exact base) F' (d+2))).symm)

/-- All finite levels of the regular additive character on every affine
integral curve, with arbitrary phase and arbitrary proper ambient model. -/
theorem fourierAffinePhaseCurve_anyModelHigher {k K A : Type} [Field k] [Fintype k] [Field K]
    [IsAlgClosed K] [NeZero (2:K)] [Algebra k K] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra K A] [Algebra.FiniteType K A] (r : A) (dim : ringKrullDim A=1)
    {X : Scheme.{0}} (j : Spec (.of A) ⟶ X) [IsOpenImmersion j] (p : X ⟶ Spec (.of K)) [IsProper p]
    (over : j ≫ p=Spec.algebraMap K A) (a d : ℕ) :
    Subsingleton (topTwistAdicLevel (k:=k) r j a (d+3)) := by
  let M := fourierAmbientCoverModel (k:=k) (K:=K) r
  let e := fourierAffineCurve_compareModels dim j p over M.base.j M.base.p M.base.obj.ι_π
    (levelSheaf r (finiteEtale_fibre k A r).1 a) (d+1)
  have van := fourierAffinePhaseCurve_modelHigher r dim.le M a d
  exact ⟨fun x y ↦ e.injective (van.elim _ _)⟩

end DimensionGrowth
