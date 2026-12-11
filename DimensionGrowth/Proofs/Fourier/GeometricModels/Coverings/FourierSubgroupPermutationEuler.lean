/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupPermutationCover
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPermutationConductor
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPermutationCoverEuler
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTameGaloisKernel
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPermutationConductor
import all DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticTwistedWildStalk
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierConstantCurve
import Mathlib.FieldTheory.Galois.Infinite

/-! The compact and ramification calculations for every coset action use a
single Galois extension, chosen as the fixed field of the full residual
representation kernel. This choice ensures that the coset covers are étale
on the original open, even for subgroups that are not normal. -/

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

/-- The compactification used in the Euler formula exists on the original projective line. -/
theorem SubgroupPermutationCover.hasCompactification :
    Nonempty (CoverCompactification (Alg k) (projToSpecCoeff (Alg k) 1) D.u B.cover.hom) :=
  nonempty_puncturedLine_coverCompactification D.u B.cover

/-- The degree of each subgroup quotient is its index, also for nonnormal subgroups. -/
theorem SubgroupPermutationCover.degree
    (Z : CoverCompactification (Alg k) (projToSpecCoeff (Alg k) 1) D.u B.cover.hom) :
    CoverCompactification.coverDegree D.u B.cover.hom Z = J.index := by
  have : IsNormal (binaryProjectiveLine (Alg k)) :=
    isNormal_of_isRegular _ (isRegular_of_smooth_over_field (projToSpecCoeff (Alg k) 1))
  have : IsIntegral Z.Vb := Z.isCurve.toIsVariety.toIsIntegral
  have : IsDominant Z.fb := CoverCompactification.dominant_of_etale_cover D.u B.cover.hom Z
  let d := CoverCompactification.coverDegree D.u B.cover.hom Z
  have : Stacks.Morphisms.IsFiniteLocallyFreeOfRank Z.fb d :=
    isFiniteLocallyFreeOfRank_degreeOver_of_not_constant Z.q (projToSpecCoeff (Alg k) 1) Z.fb Z.hq
      (not_constant_of_isDominant Z.q (projToSpecCoeff (Alg k) 1) Z.fb Z.hq)
  have hr : Stacks.Morphisms.IsFiniteLocallyFreeOfRank B.cover.hom d :=
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback Z.isPullback
  have hf := isFiniteLocallyFreeOfRank_natCard_finiteEtaleFiber (x₀) B.cover
  let u := Classical.arbitrary (U)
  exact (((Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq B.cover.hom _).mp hr) u).symm.trans
    (((((Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq B.cover.hom _).mp hf) u)).trans
      (Nat.card_congr B.sheets))

/-- Shapiro and Riemann–Hurwitz on every subgroup quotient with its actual
Kähler different, with unrestricted ramification and the original coefficients. -/
theorem SubgroupPermutationCover.compactEuler [NeZero (2 : Alg k)]
    (Z : CoverCompactification (Alg k) (projToSpecCoeff (Alg k) 1) D.u B.cover.hom) :
    (finrank (S) (Hc 0) : ℤ) - finrank (S) (Hc 1) + finrank (S) (Hc 2) =
      (J.index : ℤ) * (2 - (P.card : ℤ)) -
      ∑ x ∈ Z.finite_compl.toFinset, ((differentMultiplicity Z.fb x : ℤ) + 1 - index Z.fb x) := by
  have : ConnectedSpace (V₀).left := B.connected
  have : ConnectedSpace ((𝟭 Scheme).obj (V₀).left) := B.connected
  have : IsFinite (V₀).hom := inferInstanceAs (IsFinite B.cover.hom)
  have : Etale (V₀).hom := inferInstanceAs (Etale B.cover.hom)
  let := Fintype.ofEquiv P D.boundary
  have r := CoverCompactification.permutationEuler («S» := S) D.u (V₀) Z
  have card : Nat.card (punctures (Alg k) D.u) = P.card := by
    rw [←Nat.card_congr D.boundary,Nat.card_eq_fintype_card,Fintype.card_coe]
  have eq : CoverCompactification.coverDegree D.u (V₀).hom Z = J.index := SubgroupPermutationCover.degree D C J B Z
  rw [eq,card] at r
  exact r

include D in
/-- The absolute Swan integral of the corresponding generic coset permutation module
on the same finite quotient, computed by the lower groups acting on those cosets. -/
theorem CommonConductorCover.subgroupPermutationSwan (x : P) :
    coefficientSwan (F := F₀) («S» := S) (V := (X₀) → (S)) (Q.O x) ((A₀).comp (res C.N)) =
      ∑ i ∈ Finset.range (C.cutoff x),
        ((Nat.card (X₀) - Nat.card (Quotient (MulAction.orbitRel (lowerGroup (F₀) (C.w x) (i+1)) (X₀))) : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal ((Nat.card (TauCeti.IsLocalRing.ramificationGroup
          ((C.w x).valuationSubring.decompositionSubgroup (F₀)) (C.w x).valuationSubring (i+1:ℕ)) : ℝ) /
          Nat.card (TauCeti.IsLocalRing.ramificationGroup
            ((C.w x).valuationSubring.decompositionSubgroup (F₀)) (C.w x).valuationSubring 0)) := by
  have := coordinatePlaceResidue_closed x.val
  have eq := coefficientSwan_eq_of_finiteHerbrand (Q.O x) C.N (C.w x) (C.above x)
    (fun t _ {_ _} le ↦ finiteRestriction_map_upper _ (parameterPlace x.val)
      (parameterPlace_surjective x.val) (D.above x) t le)
    ((A₀).comp (res C.N)) (A₀) (Representation.Equiv.refl _)
  rw [eq,quotientUpperSwan_eq_lowerConductorSum _ _ (C.cutoff x)
    (Classical.choose_spec (exists_lowerConductorCutoff (F := F₀) (C.w x) (C.normalized x)))]
  exact lowerConductorSum_permutation (C.w x) (A₀) (LinearEquiv.refl (S) ((X₀) → (S)))
    (fun _ _ _ ↦ rfl) (C.cutoff x)

end DimensionGrowth.Fourier
