/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupPermutationEuler
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedBoundaryOrbits
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPermutationDifferentDegree
import all DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticTwistedWildStalk

/-! All punctures of a nonnormal quotient are counted on the original
compactification. Both Euler formulas cancel the tame terms globally, leaving
the single comparison of geometric and arithmetic different degrees. -/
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
local notation "ρ" => extendLattice (S) Q.ρ
local notation "res" N:arg => (AlgEquiv.restrictNormalHom (F := F₀) (K₁ := Ω) N)
variable (D : DescendedCurveCohomology Q)

variable (C : CommonConductorCover Q)
variable (J : Subgroup (C.N ≃ₐ[RatFunc (Alg k)] C.N))
variable (B : SubgroupPermutationCover D C J)
local notation "G" => Gal(C.N/(F₀))
local notation "U" => (coordinatePuncturedLine (Alg k) P).toScheme
local notation "x₀" => curveGeometricGenericPoint (Alg k) D.u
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


local notation "z₀" p:arg => (D.boundary p).val
local notation "Dₚ" p:arg => (C.w p).valuationSubring.decompositionSubgroup (F₀)
local notation "Orb" p:arg => Quotient (MulAction.orbitRel (Dₚ p) (X₀))
local notation "δ" p:arg => subgroupDifferentMultiplicity (C.w p) (C.normalized p)
local notation "sw" p:arg => (coefficientSwan (F := F₀) («S» := S) (V := (X₀) → (S))
      (Q.O p) ((A₀).comp (res C.N))).toReal
variable (Z : CoverCompactification (Alg k) (projToSpecCoeff (Alg k) 1) D.u B.cover.hom)

/-- A local calculation only has to identify the different exponent at
each labelled branch. Its contribution and the whole permutation conductor
then follow on the original marked line. -/
theorem SubgroupPermutationCover.euler_of_branchDifferents [NeZero (2 : Alg k)]
    (branches : ∀ p : P, ∃ e : {x : Z.Vb // Z.fb x = z₀ p} ≃ Orb p,
      ∀ x, differentMultiplicity Z.fb x.val = (δ p) (MulAction.stabilizer (Dₚ p) (e x).out)) :
    (finrank (S) (Hc 0) : ℝ) - finrank (S) (Hc 1) + finrank (S) (Hc 2) =
      (J.index : ℝ) * (2 - P.card) - ∑ p : P, sw p := by
  classical
  let (p : P) := Fintype.ofFinite (Orb p)
  let e (p : P) := Classical.choose (branches p)
  let (p : P) := Fintype.ofEquiv (Orb p) (e p).symm
  let bd := {x : Z.Vb // x ∉ Set.range Z.j}
  have : Finite bd := Z.finite_compl.to_subtype
  let := Fintype.ofFinite bd
  apply (B.euler_iff_differentDegree D C J Z).mpr
  let s := Z.finite_compl.toFinset
  let toPoints : s ≃ bd := Equiv.subtypeEquivRight (fun _ ↦ Z.finite_compl.mem_toFinset)
  have ddeg : CoverCompactification.differentDegree D.u B.cover.hom Z =
      ∑ x : bd, differentMultiplicity Z.fb x.val := by
    rw [CoverCompactification.differentDegree_eq_boundarySum D.u B.cover.hom Z]
    exact (Finset.sum_coe_sort s (fun x ↦ differentMultiplicity Z.fb x)).symm.trans
      (Fintype.sum_equiv toPoints _ _ (fun _ ↦ rfl))
  have div (p : P) : ∑ x : {x : Z.Vb // Z.fb x = z₀ p}, differentMultiplicity Z.fb x.val =
        ∑ t : Orb p, (δ p) (MulAction.stabilizer (Dₚ p) t.out) :=
    Fintype.sum_equiv (e p) _ _ (Classical.choose_spec (branches p))
  have sum := Fintype.sum_equiv (B.boundaryFibres D C J Z)
    (fun s ↦ differentMultiplicity Z.fb s.2.val) (fun x ↦ differentMultiplicity Z.fb x.val)
    (fun ⟨p,x⟩ ↦ congrArg (differentMultiplicity Z.fb) (B.boundaryFibres_apply D C J Z p x).symm)
  rw [Fintype.sum_sigma] at sum
  exact_mod_cast ddeg.trans (sum.symm.trans (Finset.sum_congr rfl (fun p _ ↦ div p)))

end DimensionGrowth.Fourier
