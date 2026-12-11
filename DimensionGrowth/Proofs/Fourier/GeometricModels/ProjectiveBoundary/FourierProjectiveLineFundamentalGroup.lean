/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.EtaleFundamentalGroup
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.ProjectiveLine
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GenusZeroSimplyConnected
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed

/-! The étale fundamental group of the geometric polynomial projective line. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Fourier
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type) [Field K] [IsAlgClosed K]
local notation "X" => AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)

/-- Riemann–Hurwitz excludes nontrivial connected finite étale Galois covers
of the geometric projective line (SGA 1, X 3.10). -/
theorem genusZero_projectiveLine_fundamentalGroup [IsIntegral (X)]
    (dim : topologicalKrullDim (X) = 1) (x : GeometricPoint (X)) :
    Subsingleton (EtaleFundamentalGroup (X) x) := by
  let f := Stacks.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff K 1
  have : IsProper f := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff K 1
  have : Smooth f := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff K 1
  have : IsCurve K f := { topologicalKrullDim_eq_one := dim }
  have : GeometricallyIrreducible f := geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed K _ f
  exact subsingleton_etaleFundamentalGroup_of_genus_eq_zero K f (Stacks.Curves.genus_projToSpecCoeff_one K) x

end DimensionGrowth.Fourier
