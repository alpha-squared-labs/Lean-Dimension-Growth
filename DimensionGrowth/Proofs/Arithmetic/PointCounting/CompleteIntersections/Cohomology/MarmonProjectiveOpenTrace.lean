/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonOpenBinaryPairing
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.GoodTraceExistence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.SmoothProperPoincareDuality

/-! Geometric mod-two duality on a nonempty open in projective space. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart
namespace DimensionGrowth.Marmon
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra
private theorem projectiveOpen_structure {K : Type} [Field K] {N : ℕ}
    (U : (AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (N+1)) K)).Opens) (pt : Nonempty U.toScheme) :
    ∃ base : AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (N+1)) K) ⟶ Spec (.of K),
      IsProper base ∧ SmoothOfRelativeDimension N (U.ι ≫ base) ∧
      TopologicalSpace.NoetherianSpace U.toScheme ∧ IrreducibleSpace U.toScheme ∧
      topologicalKrullDim (AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (N+1)) K)) ≤ N := by
  let X := AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (N+1)) K)
  let base := projToSpecCoeff K N
  have hproper : IsProper base := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff K N
  have : SmoothOfRelativeDimension N base := smoothOfRelativeDimension_projToSpecCoeff K N
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian base
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace base
  have : IsNoetherian X := {}
  have : IrreducibleSpace X := irreducibleSpace_proj K N
  exact ⟨base, hproper, by simpa using smoothOfRelativeDimension_comp (n := 0) (m := N) U.ι base,
    U.ι.isOpenEmbedding.isInducing.noetherianSpace, inferInstance, by simpa using Stacks.ProjectiveSpace.topologicalKrullDim_le K (Fin (N+1))⟩

open CategoryTheory.Abelian Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
attribute [local instance] HasDerivedCategory.standard

/-- The dense-open mod-two Poincaré theorem and the top compact point-class theorem
over the field. The same two propositions serve every open in every dimension. -/
def OpenBinaryDualityInputs (K : Type) [Field K] [IsAlgClosed K] : Prop :=
  PoincareDualityCore 2 K ∧ TopCohomologyPointClass 2 K

private theorem geometricOpenBinaryTrace_of_inputs {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    (core : PoincareDualityCore 2 K) (top : TopCohomologyPointClass 2 K)
    {U : Scheme.{0}} (d : ℕ) (f : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension d f]
    [TopologicalSpace.NoetherianSpace U] [IrreducibleSpace U]
    (j : CompactificationOf (Over.mk f)) (dim : topologicalKrullDim j.space ≤ d) :
    let L := constantModuleSheaf (ZMod 2) j.space.smallEtaleTopology
    let M := (etaleModuleExtensionByZero.{0,0} (ZMod 2) j.immersion).obj
      (constantModuleSheaf (ZMod 2) U.smallEtaleTopology)
    ∃ tr : Ext L M (2*d) →+ ZMod 2, Ext.IsDualityPerfect L M (2*d) tr M := by
  have unit : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr (NeZero.ne _)
  let tr := ((top d U f j).1.some).toAddMonoidHom
  exact ⟨tr, (isDualityPerfect_unitSheaf_of_isGoodTrace 2 (Purity.localPurity (k := K) (ℓ := 2) unit) core d f j dim tr
    (isGoodTraceAux_of_injective unit top d d U f j tr (top d U f j).1.some.injective)).1⟩


/-- The two field-wide geometric duality inputs give the compact Yoneda trace
on every nonempty open in projective space, using its given compactification. -/
theorem projectiveOpenTrace {K : Type} [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    (inputs : OpenBinaryDualityInputs K) {N : ℕ}
    (U : (AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (N+1)) K)).Opens) (pt : Nonempty U.toScheme) :
    let L := constantModuleSheaf (ZMod 2) (AlgebraicGeometry.Proj (homogeneousSubmodule (Fin (N+1)) K)).smallEtaleTopology
    let M := (etaleModuleExtensionByZero.{0,0} (ZMod 2) U.ι).obj
      (constantModuleSheaf (ZMod 2) U.toScheme.smallEtaleTopology)
    ∃ tr : Ext L M (2*N) →+ ZMod 2, Ext.IsDualityPerfect L M (2*N) tr M := by
  obtain ⟨base, hp, hs, hn, hi, dim⟩ := projectiveOpen_structure U pt
  let j : CompactificationOf (Over.mk (U.ι ≫ base)) :=
    ⟨StructuredArrow.mk (Over.homMk U.ι rfl : Over.mk (U.ι ≫ base) ⟶ Over.mk base),
      ⟨inferInstanceAs (IsOpenImmersion U.ι), hp⟩⟩
  exact geometricOpenBinaryTrace_of_inputs inputs.1 inputs.2 N (U.ι ≫ base) j dim

end DimensionGrowth.Marmon
