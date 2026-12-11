/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSmoothInduction
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericPureSmoothTests
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericNormalCompactification
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericNormalCurveImages
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension

/-! Generic constructibility for every immersion of generic fibre dimension
at most one, with arbitrary constructible binary coefficients. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [IsAlgClosed k] [NeZero (2 : k)]

/-- Generic ordinary direct images of constructible binary sheaves on
immersed generic curves are constructible in every degree on one base open. -/
theorem genericOrdinaryImagesBelow_two : GenericOrdinaryImagesBelow k (ZMod 2) 2 := by
  apply genericOrdinaryImagesBelow_of_smoothLisse k (ZMod 2) 1 (by decide) (n := 1)
  apply smoothLisseOrdinaryImages_of_connectedConstant k 2
  apply smoothConnectedConstantImagesThrough_of_pure k 2
  intro X S _ _ _ r d _ le s _ _ f _ _ _ _
  have : Smooth s := SmoothOfRelativeDimension.smooth d s
  have : Smooth f := SmoothOfRelativeDimension.smooth r f
  have : Smooth (f ≫ s) := SmoothOfRelativeDimension.smooth (r + d) _
  obtain ⟨Y,j,π,openJ,_,proper,integral,normal,_,fac,dim⟩ :=
    exists_normalProperModel_genericDimension k s f
  have bound : topologicalKrullDim (π.fiber (genericPoint S)) ≤ 1 := by
    rw [dim]
    exact (topologicalKrullDim_fiber_le_of_smoothOfRelativeDimension r f _).trans (by exact_mod_cast le)
  simpa only [fac] using genericCurveImages_normalProperModel k s π j bound

end DimensionGrowth.Fourier
