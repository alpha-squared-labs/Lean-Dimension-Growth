/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierProjectiveCubeDimension
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension

/-! An integral dense compactification of a Noether normalization chart
which is finite over the compactified coordinate space. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- Extend a finite surjection from an integral scheme over a quasi-compact open,
then take its schematic image to obtain an integral compactification. -/
theorem fourierIntegralFiniteOpenExtension {S U W : Scheme.{0}} [IsNoetherian S] [CompactSpace U]
    [IsIntegral W] (j : U ⟶ S) [IsOpenImmersion j] (π : W ⟶ U) [IsFinite π] [Surjective π] :
    ∃ (Z : Scheme.{0}) (_ : IsIntegral Z) (h : Z ⟶ S) (_ : IsFinite h) (i : W ⟶ Z) (_ : IsOpenImmersion i),
      DenseRange i ∧ i ≫ h = π ≫ j := by
  let a := j.isoOpensRange
  obtain ⟨V,p,fin,_,u,eq⟩ := Stacks.FiniteFactorization.exists_finite_surjective_extension
    j.opensRange (isCompact_range j.continuous) (π ≫ a.hom)
  let i := u.inv ≫ pullback.fst p j.opensRange.ι
  have square : IsPullback i π p j := by
    refine (IsPullback.of_hasPullback p j.opensRange.ι).of_iso u (Iso.refl _) a.symm (Iso.refl _)
      (by simp [i]) ?_ (by simp) (by simp [a])
    simpa [Category.assoc] using congrArg (· ≫ a.inv) eq.symm
  have : IsOpenImmersion i := MorphismProperty.of_isPullback (P := @IsOpenImmersion) square.flip inferInstance
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian j
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian π
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace π
  have : IsNoetherian W := {}
  have : QuasiCompact i := quasiCompact_of_noetherianSpace_source i
  exact ⟨i.image,inferInstance,i.imageι ≫ p,inferInstance,i.toImage,inferInstance,i.toImage.denseRange,
    (Scheme.Hom.toImage_imageι_assoc i p).trans square.w⟩

/-- Every integral proper variety and a finite model of the product of glued
projective lines contain the same dense affine open over the ground field. -/
theorem fourierProper_finiteCubeSharedOpen {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Spec (.of K)) [IsProper p]
    (d : ℕ) (dim : topologicalKrullDim X = d) :
    ∃ (W Z : Scheme.{0}) (_ : IsIntegral W) (_ : IsAffine W) (_ : IsIntegral Z)
      (u : W ⟶ X) (_ : IsOpenImmersion u) (i : W ⟶ Z) (_ : IsOpenImmersion i)
      (h : Z ⟶ (fourierGluedCube K d).Xbar) (_ : IsFinite h),
      DenseRange u ∧ DenseRange i ∧ topologicalKrullDim Z = d ∧ i ≫ h ≫ (fourierGluedCube K d).p = u ≫ p := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨W,_,_,u,_,du,g,_,π,_,_,fac⟩ := fourierIntegral_finiteEtaleAffineChart p d dim
  let A := MvPolynomial (Fin d) K
  let R := Localization.Away g
  let l := Spec.algebraMap A R
  have : Nonempty (Spec (.of R)) := Nonempty.map π inferInstance
  have : IsIntegral (Spec (.of R)) := isIntegral_of_isOpenImmersion l
  have dom : DenseRange π := π.isOpenMap.isOpen_range.dense (Set.range_nonempty _)
  have : Surjective π := ⟨Set.range_eq_univ.mp (π.isClosedMap.isClosed_range.closure_eq.symm.trans dom.closure_range)⟩
  let P := fourierGluedCube K d
  let j := l ≫ (AffineSpace.SpecIso (Fin d) (.of K)).inv ≫ P.j
  have : IsLocallyNoetherian P.Xbar := LocallyOfFiniteType.isLocallyNoetherian P.p
  have : CompactSpace P.Xbar := QuasiCompact.compactSpace_of_compactSpace P.p
  have : IsNoetherian P.Xbar := {}
  obtain ⟨Z,_,h,_,i,_,di,eq⟩ := fourierIntegralFiniteOpenExtension j π
  have dimW := (topologicalKrullDim_le_of_isOpenImmersion_of_denseRange K p u du).antisymm
    u.isOpenEmbedding.isInducing.topologicalKrullDim_le
  have dimZ := (topologicalKrullDim_le_of_isOpenImmersion_of_denseRange K (h ≫ P.p) i di).antisymm
    i.isOpenEmbedding.isInducing.topologicalKrullDim_le
  refine ⟨W,Z,‹_›,‹_›,‹_›,u,‹_›,i,‹_›,h,‹_›,du,di,dimZ.trans (dimW.symm.trans dim),?_⟩
  rw [← Category.assoc,eq,Category.assoc,← fac]
  congr 1
  change (l ≫ (AffineSpace.SpecIso (Fin d) (.of K)).inv ≫ P.j) ≫ P.p = _
  rw [Category.assoc,Category.assoc,show P.j ≫ P.p = _ from P.obj.ι_π,AffineSpace.SpecIso_inv_over]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun x ↦ (IsScalarTower.algebraMap_apply K A R x).symm)

end DimensionGrowth
