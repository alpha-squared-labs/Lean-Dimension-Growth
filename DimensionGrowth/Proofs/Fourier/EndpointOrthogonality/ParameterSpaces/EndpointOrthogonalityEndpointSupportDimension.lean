/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointIncidenceCutComparison
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointIncidenceCutSupport
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedSupportTower

/-! The highest residual degree of a constructible `Claim.nonsplitOrthogonality` endpoint with
arbitrary reduced support, independently of all auxiliary affine charts. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality Deligne EtaleCompactSections EtaleLinearHom FourierConstructibleCurve
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
attribute [local instance] chartCoefficientAlgebra
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (pair : Bool) (size : ∃ b, complexity E.openSet b)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "T" => E.scalarZeroSection ⁻¹' E.originalScalarDomain h pair
local notation "S" => (E.reduced h l pair).domain 0
local notation "Q" => fourierComponentRing (S)
local notation "sp" x:arg => Spec.map (CommRingCat.ofHom x)

/-- If the reduced incidence mask has closure of dimension
at most d+1, its actual q-th compact module computes the original module
in degree 2f+q for q>2d+1. No condition on the original cut layers or
the components of the full incidence chart is needed. -/
theorem scalarCompactShift_of_supportDimension
    (d : ℕ) (dim : affineDim (S) ≤ (d+1 : ℕ)) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (q : ℕ) (high : 2*d+1 < q) :
    Nonempty (E.originalScalarCompactModule h l pair size odd ι ψ (2*f+q) ≅
      E.reducedScalarCompactModule h l pair size odd ι ψ q) := by
  classical
  by_cases pt₀ : (E.originalScalarDomain h pair).Nonempty
  case neg => exact E.scalarCompactModuleShift_empty h l pair size pt₀ odd ι ψ q
  obtain ⟨gens,gen⟩ := (vanishingIdeal Ω (T)).fg_of_isNoetherianRing
  let D : Chart Ω (t+2) := ⟨gens.toList,[]⟩
  have den : D.inequations = [] := rfl
  have eqs : chartEquations D = vanishingIdeal Ω (T) := by simpa [chartEquations,D] using gen
  let v := E.freeCoefficientPolynomial h l
  let Z := incidenceChart D v
  let aZ := sp (chartMap Z)
  let τ := ((canonicalSupportCut Ω (T) (2+n+1)).pull (sp (chartMap D))).pull (affineIncidenceParameterInclusion D v)
  let σ := (canonicalSupportCut Ω (S) (t+2+1)).pull aZ
  have inside : (S) ⊆ Z.carrier := E.reducedDomain_subset_incidenceChart h l pair D den eqs
  have car : D.carrier = MvPolynomial.zeroLocus Ω (vanishingIdeal Ω (T)) := by
    rw [←gen,zeroLocus_span]
    ext z
    simp [D,Chart.carrier,aeval_eq_eval]
  obtain ⟨x,hx⟩ := pt₀
  let y := E.scalarFrameEquiv.symm x
  let a : Vec Ω f := front y
  let z : Vec Ω (t+2) := back y
  have lift : E.scalarLift a z = x := (E.scalarFrameEquiv_append a z).symm.trans
    ((congrArg E.scalarFrameEquiv (show Fin.append a z = y from Fin.append_castAdd_natAdd)).trans
      (E.scalarFrameEquiv.apply_symm_apply x))
  have hit : z ∈ (T) := (E.scalarLift_domain h l pair 0 z).mpr ((E.scalarLift_domain h l pair a z).mp (lift.symm ▸ hx))
  obtain ⟨ρ,_⟩ := chartMap_point D z (car ▸ zeroLocus_vanishingIdeal_le (T) hit)
  have : Nontrivial (chartRing D) := ρ.domain_nontrivial
  let : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  let C := absoluteFreeChartModel D f
  rcases subsingleton_or_nontrivial (chartRing Z) with trivial | live
  · have empty : ¬ (S).Nonempty := by
      rintro ⟨w,hw⟩
      obtain ⟨φ,_⟩ := chartMap_point Z w (inside hw)
      exact (not_nontrivial_iff_subsingleton.mpr trivial) φ.domain_nontrivial
    let O := (canonicalSupportCut Ω (T) (2+n+1)).pull (sp (chartMap D))
    let coeff := (E.originalScalarCompact_onParameterChart h l pair size D den eqs ⟨x,hx⟩ C odd ι ψ (2*f+q)).some
    have zero := (E.constructibleChart_emptyIncidence h l D O C odd ι ψ nt (2*f+q)).of_iso coeff
    rw [reducedScalarCompactModule,geometricPolynomialCompactModule,dite_eq_right empty]
    exact ⟨zero.isoZero⟩
  · let V := absoluteChartParameterModel Z
    let c := sp (constructibleChartClosureMap Z (S) den inside)
    have : IsClosedImmersion c := IsClosedImmersion.spec_of_surjective _ (constructibleChartClosureMap_surjective Z (S) den inside)
    let cx := E.reducedDomain_constructible h l pair size
    let residual := fourierIntegralLevelDiagram (k := k) (chartMap Z (E.scalarSlicePolynomial h l 0))
    have ann (s : ℕᵒᵖ) : ∃ power : ℕ, 2^power • 𝟙 (residual.obj s) = 0 :=
      ⟨s.unop,fourierIntegralLevelDiagram_annihilator (k := k) _ s.unop⟩
    have chartDim : topologicalKrullDim (Spec (.of (Q))) ≤ (d+1 : ℕ) :=
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (Q)).trans_le dim
    let comp := (compactTower_compareCuts_onClosedSupport (Z := Spec (.of (Q))) τ σ
      (E.incidenceCut_support_eq h l pair size D) residual ann _ (stacksCompactification V) c
      (constructibleChartClosure_contains Z (S) den inside cx) d chartDim q high).some
    let orig := (E.originalScalarCompact_restrictedResidual h l pair size D den eqs ⟨x,hx⟩ C odd ι ψ nt q V).some
    let red := (E.reducedScalarCompact_onIncidenceTree h l pair size D den eqs V odd ι ψ q).some
    exact ⟨orig ≪≫ (ModuleCat.extendScalars _).mapIso (lim.mapIso comp) ≪≫ red.symm⟩

end DimensionGrowth.Endpoint
