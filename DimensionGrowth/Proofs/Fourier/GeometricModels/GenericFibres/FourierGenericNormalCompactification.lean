/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSmoothLocus
public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseProperAlterationModel
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.CompositeFibre
import StacksFrontier.AlgebraicGeometry.Perfect.BaseChangeFour.ClosedImmersionBaseChangeOffImage
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ProjectiveCompletion

/-! Normal proper models with the same generic fibre dimension. The
generic fibre of a dense open immersion is dense, including if empty. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Generic dimension is unchanged on passing to a dense open of a
finite-type scheme over an integral base. -/
theorem genericFiber_dimension_denseOpen {X Y S : Scheme.{0}} [IsIntegral S] [IsLocallyNoetherian Y]
    (j : X ⟶ Y) [IsOpenImmersion j] [IsDominant j] (p : Y ⟶ S) [LocallyOfFiniteType p] [QuasiCompact p] :
    topologicalKrullDim (p.fiber (genericPoint S)) = topologicalKrullDim ((j ≫ p).fiber (genericPoint S)) := by
  let η := genericPoint S
  let u := fiberMapOfSourceHom j p η
  let sq := fiberMapOfSourceHom_isPullback j p η
  have : IsOpenImmersion u := MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip inferInstance
  have d := dense_sourceOpen_genericFiber p j.opensRange
    (show Dense (Set.range j.base) from (inferInstance : IsDominant j).denseRange)
  have h : Dense (Set.range u.base) := by
    rw [Stacks.Cohomology.ClosedImmersionBaseChange.range_eq_preimage_range_of_isPullback sq]
    exact d.preimage (p.fiberHomeo η).isOpenMap
  have : LocallyOfFiniteType (p.fiberToSpecResidueField η) :=
    MorphismProperty.pullback_snd _ _ (inferInstanceAs (LocallyOfFiniteType p))
  have : QuasiCompact (p.fiberToSpecResidueField η) :=
    MorphismProperty.pullback_snd _ _ (inferInstanceAs (QuasiCompact p))
  have : IsLocallyNoetherian (p.fiber η) := LocallyOfFiniteType.isLocallyNoetherian (p.fiberToSpecResidueField η)
  have : CompactSpace (p.fiber η) := QuasiCompact.compactSpace_of_compactSpace (p.fiberToSpecResidueField η)
  have : IsNoetherian (p.fiber η) := ⟨⟩
  have w := fiberMapOfSourceHom_fiberToSpecResidueField j p η
  have : LocallyOfFiniteType ((j ≫ p).fiberToSpecResidueField η) := by rw [← w]; infer_instance
  exact le_antisymm (Stacks.CurveProjectiveCompletion.topologicalKrullDim_le_of_dense_isOpenImmersion
    (S.residueField η) u _ _ w h) u.isOpenEmbedding.isInducing.topologicalKrullDim_le

/-- The normal proper compactification of an integral source smooth
over k preserves its dimension over the generic point of the affine base. -/
theorem exists_normalProperModel_genericDimension (k : Type) [Field k] {X S : Scheme.{0}}
    [IsIntegral X] [IsIntegral S] [IsAffine S] (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (f : X ⟶ S) [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Smooth (f ≫ s)] :
    ∃ (Y : Scheme.{0}) (j : X ⟶ Y) (p : Y ⟶ S), IsOpenImmersion j ∧ IsDominant j ∧
      IsProper p ∧ IsIntegral Y ∧ IsNormal Y ∧ IsNoetherian Y ∧ j ≫ p = f ∧
      topologicalKrullDim (p.fiber (genericPoint S)) = topologicalKrullDim (f.fiber (genericPoint S)) := by
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  let g := f ≫ S.isoSpec.hom
  let a := S.isoSpec.inv ≫ s
  have : Smooth (g ≫ a) := by simpa [g,a] using (inferInstance : Smooth (f ≫ s))
  obtain ⟨Y,j,π,oj,dj,pp,iy,ny,yn,fac,_⟩ := exists_normalProperCompactification k a g
  let p := π ≫ S.isoSpec.inv
  have eq : j ≫ p = f := by rw [← Category.assoc,fac]; simp [g]
  have : IsLocallyNoetherian Y := yn.toIsLocallyNoetherian
  exact ⟨Y,j,p,oj,dj,inferInstance,iy,ny,yn,eq,by
    rw [← eq]
    exact genericFiber_dimension_denseOpen j p⟩

end DimensionGrowth.Fourier
