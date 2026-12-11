/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiWeightedGraphCompact
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityCanonicalSelectorStability
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneResidueUnifiedSignedRank
import all DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSpaceComparison

/-! The two graph coordinates give the original compact coefficient for any
bounded constructible polynomial support, including its nested boundaries. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Topology
namespace DimensionGrowth.Fourier
open EtaleCompactSections FourierConstructibleCurve EllipticArtinSchreier
open ArtinSchreierTwist.FiniteCoefficients KummerSign BettiPhaseGraph Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
    (S : Set (Vec (Alg k) n)) (P Q : Poly (Alg k) n)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "G" => graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)
local notation "X₀" => coordinate (k := k) (n := n) 0
local notation "X₁" => coordinate (k := k) (n := n) 1
variable (cx : ∃ b, complexity S b) (cg : ∃ b, complexity (graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)) b)
    (nz : ∀ x ∈ S, eval x Q ≠ 0) (pt : S.Nonempty)
local notation "pt₁" => graph_nonempty S P Q pt
local notation "P₀" => polynomialConstructibleModel S P cx pt
local notation "U₀" => polynomialConstructibleModel S Q cx pt
local notation "P₁" => polynomialConstructibleModel (G) (X₀) cg (pt₁)
local notation "U₁" => polynomialConstructibleModel (G) (X₁) cg (pt₁)
local notation "τ" => unitProjection S P Q

/-- The weighted polynomial compact module on each nonempty original
support always has the signed unit-chart compact model. -/
def weightedPolynomialSignedIso (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    geometricWeightedPolynomialCompactModule S P Q cx nz odd ι ψ i ≅
      (P₀).signCompactModule (U₀) nz odd ι ψ i := by
  classical
  unfold geometricWeightedPolynomialCompactModule
  split
  · rename_i one
    exact (geometricPolynomialCompactModule_onConstructibleModel S P cx pt odd ι ψ i).some ≪≫
      trivialUnitCompactIso (P₀) (U₀) cx.choose_spec odd nz one ι ψ i
  · exact Iso.refl _

/-- The canonical source and graph selectors, applied to the complete
signed diagrams, have isomorphic compact modules on arbitrary supports. -/
def constructibleSignedGraphIso (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    (P₀).signCompactModule (U₀) nz odd ι ψ i ≅
      (P₁).signCompactModule (U₁) (graphUnit_nonzero S P Q nz) odd ι ψ i := by
  let nz₁ := graphUnit_nonzero S P Q nz
  let := (U₀).unitChart_nontrivial nz
  let := (U₁).unitChart_nontrivial nz₁
  let := ((algebraMap Ω (U₀).unitChart).comp (algebraMap k Ω)).toAlgebra
  let := ((algebraMap Ω (U₁).unitChart).comp (algebraMap k Ω)).toAlgebra
  let π₀ := Spec.algebraMap (fourierComponentRing S) (U₀).unitChart
  let π₁ := Spec.algebraMap (fourierComponentRing (G)) (U₁).unitChart
  let pb := arithmeticPullback (τ) (ModuleCat.{0} (Λ))
  let H := signedTower (k := k) (algebraMap _ (U₀).unitChart (P₀).phase)
    (algebraMap _ (U₀).unitChart (U₀).phase) ((U₀).unitChartEtale odd nz)
  let C := (U₀).unitCompactification odd
  have fac : (τ) ≫ Spec.algebraMap Ω (U₀).unitChart = Spec.algebraMap Ω (U₁).unitChart := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (unitChartEquiv_scalar S P Q)))
  let C' := C.precomp (τ) fac
  have select : (U₀).unitChartCut ⋙ pb ≅ pb ⋙ (U₁).unitChartCut := by
    change (U₀).phaseChartSelector π₀ ⋙ pb ≅ pb ⋙ (U₁).phaseChartSelector π₁
    rw [(U₀).phaseChartSelector_eq _ cx.choose_spec, (U₁).phaseChartSelector_eq _ cg.choose_spec]
    exact EndpointOrthogonality.chartSelector_openMapIso (Λ) S (G) cx.choose_spec cg.choose_spec π₀ π₁ (τ)
      (τ).isOpenEmbedding.isOpenMap (unitProjection_domain S P Q cx.choose_spec cg.choose_spec).symm
  let diagram := cutCoefficientTowerIso (@unitGraphTower k _ _ n S P Q ((U₀).unitChart_nontrivial nz)
    ((U₁).unitChart_nontrivial nz₁) ((U₀).unitChartEtale odd nz) ((U₁).unitChartEtale odd nz₁)) select
  let cmp := Functor.isoWhiskerLeft (H ⋙ (U₀).unitChartCut) (interiorCompact C (τ) fac (Λ) i) ≪≫
    Functor.isoWhiskerRight diagram (fourierCompactModuleFunctor C'.j (Λ) i)
  exact ConstructiblePhaseModel.signCompactOnModel (U := U₀) (P := P₀) nz odd C ι ψ i ≪≫
    (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (HasLimit.isoOfNatIso cmp) ≪≫
    (ConstructiblePhaseModel.signCompactOnModel (U := U₁) (P := P₁) nz₁ odd C' ι ψ i).symm

/-- Full joint graph invariance, also when the input is not locally closed
and the source and graph ambient affine dimensions differ by two. -/
def constructibleWeightedGraphIso (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) :
    geometricWeightedPolynomialCompactModule S P Q cx nz odd ι ψ i ≅
      geometricWeightedPolynomialCompactModule (G) (X₀) (X₁) cg (graphUnit_nonzero S P Q nz) odd ι ψ i :=
  weightedPolynomialSignedIso S P Q cx nz pt odd ι ψ i ≪≫
    constructibleSignedGraphIso S P Q cx cg nz pt odd ι ψ i ≪≫
    (weightedPolynomialSignedIso (G) (X₀) (X₁) cg (graphUnit_nonzero S P Q nz) (pt₁) odd ι ψ i).symm

end DimensionGrowth.Fourier
