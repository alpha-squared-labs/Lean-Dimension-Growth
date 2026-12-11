/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupPermutationEuler
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedBoundaryOrbits
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierOrbitDifferentDegree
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

include D in
/-- The absolute Swan integral of the original coset representation at each
puncture uses the orbit different exponents, even for nonnormal quotients. -/
theorem CommonConductorCover.subgroupSwan_eq_differentDegree (p : P) :
    letI := Fintype.ofFinite (Orb p)
    sw p = (∑ t : Orb p, ((δ p) (MulAction.stabilizer (Dₚ p) t.out) : ℝ)) +
      Nat.card (Orb p) - J.index := by
  classical
  let := Fintype.ofFinite (Orb p)
  have := coordinatePlaceResidue_closed p.val
  have eq := coefficientSwan_eq_of_finiteHerbrand (Q.O p) C.N (C.w p) (C.above p)
    (fun t _ {_ _} le ↦ finiteRestriction_map_upper _ (parameterPlace p.val)
      (parameterPlace_surjective p.val) (D.above p) t le)
    ((A₀).comp (res C.N)) (A₀) (Representation.Equiv.refl _)
  have : IsAlgClosed (IsLocalRing.ResidueField ((C.w p).valuationSubring.comap (algebraMap (F₀) C.N))) := by
    rw [← C.above p,levelAbove (Q.O p) C.N _ (D.above p)]
    exact coordinatePlaceResidue_closed p.val
  rw [eq]
  exact quotientPermutationSwan_eq_differentDegree (C.w p) (C.normalized p) (S) (X₀)

/-- For the actual subgroup sheaf over the original punctured line, the
Euler–Poincaré conductor identity is equivalent to equality of the two total
different degrees. All ramification-index terms cancel without a branchwise
ramification-index comparison. -/
theorem SubgroupPermutationCover.euler_iff_differentDegree [NeZero (2 : Alg k)] :
    letI (p : P) := Fintype.ofFinite (Orb p)
    ((finrank (S) (Hc 0) : ℝ) - finrank (S) (Hc 1) + finrank (S) (Hc 2) =
      (J.index : ℝ) * (2 - P.card) - ∑ p : P, sw p) ↔
    (CoverCompactification.differentDegree D.u B.cover.hom Z : ℝ) =
      ∑ p : P, ∑ t : Orb p, ((δ p) (MulAction.stabilizer (Dₚ p) t.out) : ℝ) := by
  classical
  let (p : P) := Fintype.ofFinite (Orb p)
  let := Fintype.ofEquiv P D.boundary
  have bdcard := B.boundaryCard_eq_orbits D C J Z
  have coeCard : Nat.card {x : Z.Vb // x ∉ Set.range Z.j} = Z.finite_compl.toFinset.card := by
    rw [←Set.ncard_eq_toFinset_card _ Z.finite_compl]
    exact Nat.card_coe_set_eq ((Set.range Z.j)ᶜ)
  have pcard : Nat.card (punctures (Alg k) D.u) = P.card := by
    rw [← Nat.card_congr D.boundary, Nat.card_eq_fintype_card, Fintype.card_coe]
  have geo := B.compactEuler D C J Z
  have dd := CoverCompactification.differentDegree_eq_boundarySum D.u B.cover.hom Z
  have ee := CoverCompactification.boundaryIndexSum D.u B.cover.hom Z
  rw [pcard,B.degree D C J Z] at ee
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,mul_one,←Nat.cast_sum,←dd,ee,←coeCard,bdcard] at geo
  have geoR := congrArg (Int.cast : ℤ → ℝ) geo
  push_cast at geoR
  simp only [C.subgroupSwan_eq_differentDegree D J, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  constructor <;> intro h <;> linarith only [geoR,h]


end DimensionGrowth.Fourier
