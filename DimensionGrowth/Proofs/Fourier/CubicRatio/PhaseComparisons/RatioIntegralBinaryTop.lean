/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierCubeModification
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierProperTopBinary
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierStacksExtIntegralModel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension

/-! The binary compact top class on an integral interior in an arbitrary
proper model, including a model with extra boundary components. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.RatioLeray
open EtaleCompactSections
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Over an algebraically closed field of characteristic different from
two the top binary compact group has order two on every integral chart
of positive dimension, for the stated open immersion. -/
theorem integralChart_compactBinaryTop {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)]
    {U X : Scheme.{0}} [IsIntegral U] (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (p : X ⟶ Spec (.of K)) [IsProper p] (e : ℕ) (dim : topologicalKrullDim U = (e+1 : ℕ)) :
    Nonempty (compactCohomology j ((constantSheaf U.smallEtaleTopology (ModuleCat.{0} (ZMod 2))).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))) (2*(e+1)) ≃+ ZMod 2) := by
  let h := j.imageι ≫ p
  let _ : IsProper h := inferInstanceAs (IsProper (j.imageι ≫ p))
  let _ : IsIntegral j.image := inferInstance
  let i := j.toImage
  have d : topologicalKrullDim j.image = (e+1 : ℕ) :=
    (le_antisymm (topologicalKrullDim_le_of_isOpenImmersion_of_denseRange K h i j.toImage.denseRange)
      j.toImage.isOpenEmbedding.isInducing.topologicalKrullDim_le).trans dim
  obtain ⟨c⟩ := fourierCompactTop_eq_properOrdinary i h e d.le
  obtain ⟨t⟩ := fourierProper_top_of_cubeModification (fourierCubeModification_exists K) h e d
  let q := 2*(e+1)
  exact ⟨(fourierStacksConstantCompactEquiv j (ZMod 2) q).trans ((fourierStacksConstantCompactExtEquiv j (ZMod 2) q).trans
    ((fourierStacksExtSchematicClosure j (ZMod 2) q).trans (c.trans t)))⟩

end DimensionGrowth.RatioLeray
