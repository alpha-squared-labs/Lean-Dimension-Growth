/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierFixedNormalizationMultiplicity
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupPunctureMultiplicity
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierConjugateBranchDifferent
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierPermutationBranchConductor
import all DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupPunctureFibre
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.Valuation.Surjective
import TauCeti.Algebra.GroupWithZero.Range

/-! The closed-point different on each original geometric quotient equals the
different at its labelled sheet orbit. This computes the Euler characteristic
for permutation modules even at wild punctures. -/

public noncomputable section
open scoped Pointwise WithZero IntermediateField
namespace DimensionGrowth.Fourier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- The Kähler length of the restricted valuation is the fixed-ring different
of its sheet stabilizer, for the supplied prolongation of the same base place. -/
theorem valuationLength_eq_sheetDifferent {K N : Type} [Field K] [Field N] [Algebra K N]
    [FiniteDimensional K N] [IsGalois K N] (v : Valuation K ℤᵐ⁰) (nv : Function.Surjective v)
    [IsAlgClosed (IsLocalRing.ResidueField (↥v.valuationSubring))]
    (w : Valuation N ℤᵐ⁰) (nw : Function.Surjective w)
    (above : w.valuationSubring.comap (algebraMap K N) = v.valuationSubring)
    (H : Subgroup (N ≃ₐ[K] N)) (g : N ≃ₐ[K] N) (U : ValuationSubring (IntermediateField.fixedField H))
    (eq : U = (g⁻¹ • w.valuationSubring).comap (algebraMap (IntermediateField.fixedField H) N))
    (i : (↥v.valuationSubring) →+* (↥U))
    (comm : ∀ x, (i x : IntermediateField.fixedField H) = algebraMap K (IntermediateField.fixedField H) (x : K)) :
    let := i.toAlgebra
    ∀ [Module.Finite U (KaehlerDifferential (↥v.valuationSubring) (↥U))],
      (Module.length (↥U) (↥U ⧸ fittingIdeal (R:=↥U) (M:=KaehlerDifferential (↥v.valuationSubring) (↥U)) 0)).toNat =
        subgroupDifferentMultiplicity w nw
          (MulAction.stabilizer (w.valuationSubring.decompositionSubgroup K)
            (QuotientGroup.mk g : (N ≃ₐ[K] N) ⧸ H)) := by
  let A := v.valuationSubring
  let V := g⁻¹ • w.valuationSubring
  let F := IntermediateField.fixedField H
  have : Nontrivial v.valueGroup := v.nontrivial_valueGroup_of_surjective nv
  have : IsDiscreteValuationRing (↥A) := v.valuationSubring_isDiscreteValuationRing
  let : Algebra A N := ((algebraMap K N).comp (algebraMap (↥A) K)).toAlgebra
  have : IsScalarTower (↥A) K N := .of_algebraMap_eq fun _ ↦ rfl
  have moved : V.comap (algebraMap K N) = A := by
    rw [show V = _ from rfl, ValuationSubring.comap_algebraMap_pointwise_smul,above]
  let h (T : ValuationSubring N) (q : T.comap (algebraMap K N) = A) :=
    (algebraMap K N).restrict A T fun _ ha ↦ ValuationSubring.mem_comap.mp (q.symm ▸ ha)
  let := (h w.valuationSubring above).toAlgebra
  have : IsScalarTower (↥A) (↥w.valuationSubring) N := .of_algebraMap_eq fun _ ↦ rfl
  let := (h V moved).toAlgebra
  have : IsScalarTower (↥A) (↥V) N := .of_algebraMap_eq fun _ ↦ rfl
  let := i.toAlgebra
  dsimp only
  intro fin
  let : Algebra (↥A) (↥(IntermediateField.fixedField H)) := (IntermediateField.fixedField H).algebra'
  have hu : IsScalarTower (↥A) (↥U) (↥(IntermediateField.fixedField H)) := .of_algebraMap_eq fun a ↦ (comm a).symm
  have hn : U ≠ ⊤ := by
    intro ht
    have restriction : U.comap (algebraMap K (↥F)) = A := by
      rw [eq,ValuationSubring.comap_comap,←IsScalarTower.algebraMap_eq]
      exact moved
    rw [ht] at restriction
    apply v.valuationSubring_ne_top_of_surjective nv
    exact restriction.symm.trans (by ext; rfl)
  exact (NormalizationBranch.restrictedFixedValuation_kaehlerLength (↥A) K N V H U (towerV := hu) hn eq).trans
    (NormalizationBranch.originalDifferent_eq_subgroupDifferentMultiplicity (↥A) K N w nw H g)

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped IntermediateField Pointwise
open EllipticArtinSchreier EtaleCompactSections.ParameterProjectiveLine EtaleCompactSections
open FixedSquareEllipticOpen Stacks.AlgebraicGeometry.ProjPolyChart Stacks.EtaleCohomology Stacks.Curves
open CurveRamification Stacks.DiscreteValuationRing.Ramification
attribute [local instance] MvPolynomial.gradedAlgebra CurveReduction.ring CurveReduction.localRing
  CurveReduction.coefficients CurveReduction.residueFinite CurveReduction.residueCharacteristic
  CurveReduction.additive CurveReduction.moduleSpace CurveReduction.free CurveReduction.finite
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
  {T : E.curveSystem k P} {Q : CurveReduction E T} (D : DescendedCurveCohomology Q)
  (C : CommonConductorCover Q) (H : Subgroup (C.N ≃ₐ[RatFunc (Alg k)] C.N))
  (B : SubgroupPermutationCover D C H)
local notation "F₀" => RatFunc (Alg k)
local notation "M" => IntermediateField.fixedField H
local notation "Y" => binaryProjectiveLine (Alg k)
local instance : ConnectedSpace B.cover.left := B.connected
local instance : ConnectedSpace ((𝟭 Scheme).obj B.cover.left) := B.connected
local instance : Nonempty B.cover.left := B.connected.toNonempty
local instance : IsIntegral (Y) := lineIntegral (Alg k)
local instance : IsProper (projToSpecCoeff (Alg k) 1) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff _ _
local instance : Smooth (projToSpecCoeff (Alg k) 1) := smooth_projToSpecCoeff _ _
local instance : IsCurve (Alg k) (projToSpecCoeff (Alg k) 1) := { topologicalKrullDim_eq_one := lineDimension _ }
variable (Z : CoverCompactification (Alg k) (projToSpecCoeff (Alg k) 1) D.u B.cover.hom)
local instance : IsIntegral Z.Vb := Z.isCurve.toIsVariety.toIsIntegral
local instance : IsDominant Z.fb := CoverCompactification.dominant_of_etale_cover D.u B.cover.hom Z
local instance : Z.Vb.IsSeparated := ⟨by rw [← terminal.comp_from Z.q]; infer_instance⟩
local notation "z₀" p:arg => (D.boundary p).val
local notation "W₀" p:arg => (C.w p).valuationSubring
local notation "G" => Gal(C.N/(F₀))

local notation "Dₚ" p:arg => (W₀ p).decompositionSubgroup (F₀)
local notation "orb" p:arg => Quotient (MulAction.orbitRel (Dₚ p) ((G) ⧸ H))
local notation "δ" p:arg => subgroupDifferentMultiplicity (C.w p) (C.normalized p)

/-- Simultaneously for the labelled punctures, geometric different multiplicity
is the arithmetic different of the orbit representative on the common cover. -/
theorem SubgroupPermutationCover.geometricNormalizationDifferent :
    ∀ p : P, ∃ e : {x : Z.Vb // Z.fb x = z₀ p} ≃ orb p,
      ∀ x, differentMultiplicity Z.fb x.val = (δ p) (MulAction.stabilizer (Dₚ p) (e x).out) := by
  obtain ⟨_,_,models⟩ := B.punctureStalkMultiplicities D C H Z
  intro p
  obtain ⟨e,he⟩ := models p
  refine ⟨e,fun x ↦ ?_⟩
  obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (e x).out
  let U := (cosetOrbitsEquivValuationExtensions (W₀ p) H (e x)).val
  let i := branchValuationMap D C H p (e x)
  let := i.toAlgebra
  obtain ⟨_,_,_,_,_,fin,d,_⟩ := he x
  have lab : e x = Quotient.mk _ (QuotientGroup.mk g) := by rw [hg,Quotient.out_eq]
  have eq : U = (g⁻¹ • (W₀ p)).comap (algebraMap (M) C.N) := by
    dsimp only [U]
    rw [lab,cosetOrbitsEquivValuationExtensions_apply]
  have above : (W₀ p).comap (algebraMap (F₀) C.N) = (parameterPlace p.val).valuationSubring := by
    rw [←C.above p,ValuationSubring.comap_comap,← IsScalarTower.algebraMap_eq,D.above p]
  have := coordinatePlaceResidue_closed p.val
  rw [←hg]
  exact d.trans (valuationLength_eq_sheetDifferent (parameterPlace p.val) (parameterPlace_surjective p.val)
    (C.w p) (C.normalized p) above H g U eq i (fun _ ↦ rfl))
end DimensionGrowth.Fourier
