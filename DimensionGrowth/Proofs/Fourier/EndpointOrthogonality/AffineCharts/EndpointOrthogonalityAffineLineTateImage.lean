/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineLineTateTrace
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricCompactFibre

/-! The degree-two geometric stalk of the genuine higher compact image of the free
line at every invertible Tate modulus. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] [IsAlgClosed K]
local notation "P" => Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
local notation "j" => parameterLineChart K
local notation "point" => Scheme.pointSmallEtale (𝟙 (Spec (.of K)))
local notation "Tate" n:arg => compactAbelianSheaf (j) (openIntegralModel (j) (etaleRoots P n))

/-- The degree-two stalk of `R p_* j_! μ_m` is cyclic of order `m`. -/
def affineLineTateHigherImage (m : ℕ) (pos : 0 < m) (unit : (m : K) ≠ 0) :
    (point).sheafFiber.obj (((abelianEtalePush (lineBase K)).rightDerived 2).obj (Tate m)) ≅
      AddCommGrpCat.of (ZMod m) :=
  geometricPointCompactHigher (lineBase K) (Tate m) 2 ≪≫ (affineLineTateTrace K m pos unit).toAddCommGrpIso

end DimensionGrowth.EndpointOrthogonality
