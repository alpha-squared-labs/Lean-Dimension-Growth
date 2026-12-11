/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricNormalizationMultiplicity

/-! The permutation case of Euler–Poincaré on the original open curve. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open scoped IntermediateField TensorProduct Classical ENNReal WithZero
namespace DimensionGrowth.Fourier
open Stacks.Curves Stacks.EtaleCohomology EtaleCompactSections.ParameterProjectiveLine EtaleCompactSections EtaleBaseChange EllipticArtinSchreier ArtinSchreierInfinity
open Stacks.AlgebraicGeometry.ProjPolyChart FixedSquareEllipticOpen CurveRamification
attribute [local instance] MvPolynomial.gradedAlgebra CurveReduction.ring CurveReduction.localRing
  CurveReduction.coefficients CurveReduction.residueFinite CurveReduction.residueCharacteristic
  CurveReduction.additive CurveReduction.moduleSpace CurveReduction.free CurveReduction.finite
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T}
local notation "F₀" => RatFunc (Alg k)
local notation "Ω" => GenericPoint (Alg k)
local notation "S" => IsLocalRing.ResidueField Q.R
local notation "res" N:arg => (AlgEquiv.restrictNormalHom (F := F₀) (K₁ := Ω) N)
variable (D : DescendedCurveCohomology Q)

variable (C : CommonConductorCover Q)
variable (J : Subgroup (C.N ≃ₐ[RatFunc (Alg k)] C.N))
variable (B : SubgroupPermutationCover D C J)
local notation "G" => Gal(C.N/(F₀))
local notation "U" => (coordinatePuncturedLine (Alg k) P).toScheme
local notation "X₀" => ((G) ⧸ J)
local notation "A₀" => sheetPermutationAction (S) (G) (X₀)
local notation "V₀" => (⟨Over.mk B.cover.hom, inferInstanceAs (Etale B.cover.hom)⟩ : (U).Etale)
local notation "M₀" => ModuleCat.{0} (S)
local notation "const₀" => (constantSheaf (Scheme.smallEtaleTopology (U)) (M₀)).obj (ModuleCat.of (S) (S))
local notation "perm₀" => (coverDirectImage (M₀) (V₀)).obj ((const₀).over (V₀))
local notation "Hc" i:arg => (fourierCompactModuleFunctor D.u (S) i).obj (perm₀)
local instance : ConnectedSpace B.cover.left := B.connected
local instance : ConnectedSpace ((𝟭 Scheme).obj B.cover.left) := B.connected
local instance : IsIntegral (binaryProjectiveLine (Alg k)) := lineIntegral (Alg k)
local instance : IsProper (projToSpecCoeff (Alg k) 1) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff _ _
local instance : Smooth (projToSpecCoeff (Alg k) 1) := smooth_projToSpecCoeff _ _
local instance : IsCurve (Alg k) (projToSpecCoeff (Alg k) 1) := { topologicalKrullDim_eq_one := lineDimension _ }


local notation "sw" p:arg => (coefficientSwan (F := F₀) («S» := S) (V := (X₀) → (S))
      (Q.O p) ((A₀).comp (res C.N))).toReal

/-- Euler–Poincaré with the original absolute Swan contributions for the
permutation sheaf of every subgroup of the common finite Galois quotient. -/
theorem SubgroupPermutationCover.euler_withSwan [NeZero (2 : Alg k)] :
    (finrank (S) (Hc 0) : ℝ) - finrank (S) (Hc 1) + finrank (S) (Hc 2) =
      (J.index : ℝ) * (2 - P.card) - ∑ p : P, sw p :=
by
  obtain ⟨Z⟩ := B.hasCompactification D C J
  exact B.euler_of_branchDifferents D C J Z (B.geometricNormalizationDifferent D C J Z)

end DimensionGrowth.Fourier
