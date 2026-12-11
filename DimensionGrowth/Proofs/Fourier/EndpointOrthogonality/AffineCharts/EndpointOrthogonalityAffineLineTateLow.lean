/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricTateSheaf
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySingleBoundaryLow
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineLineTateImage

/-! Vanishing of the two low compact cohomology groups of the geometric affine
line at every invertible Tate modulus, including the actual higher-image stalks. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K] (m : ℕ) (pos : 0 < m) (unit : (m : K) ≠ 0)
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local notation "j" => parameterLineChart K
local notation "F" => etaleRoots P m
local notation "point" => Scheme.pointSmallEtale (𝟙 (Spec (.of K)))
local notation "Tate" => compactAbelianSheaf (j) (openIntegralModel (j) (F))
local instance (priority := 3000) : IsIntegral P := lineIntegral K
local instance (priority := 3000) : IsProper (lineBase K) := lineProper K
local instance (priority := 3000) : LocallyOfFiniteType (lineBase K) := (lineProper K).toLocallyOfFiniteType

include pos unit in
/-- Both low compact groups vanish for the genuine roots-of-unity coefficient sheaf. -/
theorem affineLineTate_zeroOne :
    Subsingleton (affineLineTateGroup K m 0) ∧ Subsingleton (affineLineTateGroup K m 1) := by
  let p := curveClosedPoint (lineBase K) (infinityClosedPoint K)
  have : NeZero m := ⟨pos.ne'⟩
  let c := geometricRootsConstantIso (lineBase K) m pos unit
  apply singleBoundary_compactLow p (j) _ (F) (germBijective_of_iso p c
    (finiteConstantGerm_bijective p (AddCommGrpCat.of (Additive (rootsOfUnity m K)))))
    (projectiveLineKummer_first K m pos unit)
  intro x
  have hp : p default = parameterInfinity K :=
    pointOfClosedPoint_apply (lineBase K) _ (infinityClosedPoint K).property default
  rw [hp]
  exact notMem_parameterLineChart_iff K x

include pos unit in
/-- The geometric stalk of the compact higher image is zero in degrees 0 and 1. -/
theorem affineLineTateLowHigherImage (d : ℕ) (low : d < 2) :
    IsZero ((point).sheafFiber.obj (((abelianEtalePush (lineBase K)).rightDerived d).obj (Tate))) := by
  have van : Subsingleton (affineLineTateGroup K m d) := by
    interval_cases d
    · exact (affineLineTate_zeroOne K m pos unit).1
    · exact (affineLineTate_zeroOne K m pos unit).2
  let e := geometricPointCompactHigher (lineBase K) (Tate) d
  exact (AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (affineLineTateGroup K m d))).of_iso e

end DimensionGrowth.EndpointOrthogonality
