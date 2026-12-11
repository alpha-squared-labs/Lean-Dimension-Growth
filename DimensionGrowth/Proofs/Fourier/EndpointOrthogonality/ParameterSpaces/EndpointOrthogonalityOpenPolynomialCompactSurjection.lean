/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenCutTowerSurjection
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalitySmallDiscrepancyCut
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPhaseCompactExcision
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalitySmallDiscrepancyCut
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiMarkedInterior
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityEndpointIncidenceCutComparison
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineParameterModels

/-! The compact module of a constructible mask is a quotient of its open part
in every degree strictly above twice the dimension of the deleted boundary. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Topology
namespace DimensionGrowth.EndpointOrthogonality
open CurveMarkedIdeal BettiPhaseGraph Deligne EtaleCompactSections EtaleLinearHom FourierConstructibleCurve
  EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] Endpoint.chartCoefficientAlgebra
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {m : ℕ}
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "sp" g:arg => Spec.map (CommRingCat.ofHom g)

/-- Keeping the smaller mask disjoint from the closure of the deleted
boundary improves the first comparison degree by one for surjectivity. -/
theorem geometricPolynomialCompactModule_openSurjection (S T Z : Set (Vec (Alg k) m))
    (cx : ∃ b, complexity S b) (cy : ∃ b, complexity T b) (P : Poly (Alg k) m)
    (agree : ∀ x∉Z, x∈S ↔ x∈T) (disj : ∀ x∈T,x∉zeroLocus (Alg k) (vanishingIdeal (Alg k) Z))
    (odd : ringChar k≠2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (d q : ℕ) (dim : dimAtMost Z d) (high : 2*d < q) :
    ∃ φ : geometricPolynomialCompactModule T P cy odd ι ψ q ⟶ geometricPolynomialCompactModule S P cx odd ι ψ q,
      Function.Surjective φ := by
  classical
  let D : Chart Ω m := ⟨[],[]⟩
  have full (x : Vec Ω m) : x∈D.carrier := by simp [D,Chart.carrier]
  let ρ := chartLift D (RingHom.id (Poly Ω m)) (by simp [D]) (by simp [D])
  have left : Function.LeftInverse ρ (chartMap D) := fun p ↦ chartLift_chartMap .. 
  let e := RingEquiv.ofBijective (chartMap D) ⟨left.injective,chartMap_surjective_of_noDen D rfl⟩
  have : Nontrivial (chartRing D) := ρ.domain_nontrivial
  have : NeZero (2:Ω) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  let C := absoluteChartParameterModel (k:=k) D
  let g := sp (chartMap D)
  let c := constructibleChartClosureMap D Z rfl (fun x _ ↦ full x)
  let i := sp c
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _
    (constructibleChartClosureMap_surjective D Z rfl (fun x _ ↦ full x))
  let U : (Spec (.of (chartRing D))).Opens := ⟨(Set.range i)ᶜ,i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have outside : Set.range i = (Set.range U.ι)ᶜ := by rw [Scheme.Opens.range_ι]; exact (compl_compl _).symm
  have fac : i ≫ g = sp (Ideal.Quotient.mk (vanishingIdeal Ω Z)) := by
    rw [←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (constructibleChartClosureMap_poly D Z rfl (fun x _ ↦ full x))))
  have opn : IsOpenMap g := (PrimeSpectrum.homeomorphOfRingEquiv e).symm.isOpenMap
  have avoid (x : U.toScheme) : (U.ι ≫ g) x ∉ PrimeSpectrum.zeroLocus (vanishingIdeal Ω Z : Set (Poly Ω m)) := by
    intro hx
    have ran : Set.range (sp (Ideal.Quotient.mk (vanishingIdeal Ω Z))).base =
        PrimeSpectrum.zeroLocus (vanishingIdeal Ω Z : Set (Poly Ω m)) := by
      change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (vanishingIdeal Ω Z)))=_
      simpa only [Ideal.mk_ker] using range_comap_of_surjective _ (Ideal.Quotient.mk (vanishingIdeal Ω Z)) Ideal.Quotient.mk_surjective
    obtain ⟨w,hw⟩ := ran.symm ▸ hx
    have eq : g (i w)=g (U.ι x) :=
      (congrArg (fun φ : Spec (.of (fourierComponentRing Z)) ⟶ _ ↦ φ w) fac).trans hw
    exact x.property ⟨w,(PrimeSpectrum.comap_injective_of_surjective _ (chartMap_surjective_of_noDen D rfl)) eq⟩
  let A := (canonicalSupportCut Ω S (m+1)).pull g
  let B := (canonicalSupportCut Ω T (m+1)).pull g
  let L := fourierIntegralLevelDiagram (k:=k) (chartMap D P)
  have same : A.pull U.ι=B.pull U.ι := by
    simp only [A,B,OpenClosedCut.pull_comp]
    exact canonicalCuts_agree_away S T Z cx cy agree (U.ι ≫ g) (opn.comp U.ι.isOpenEmbedding.isOpenMap) avoid _
  have bd : topologicalKrullDim (Spec (.of (fourierComponentRing Z)))≤d :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans_le (affineDim_le_of_dimAtMost dim)
  obtain ⟨W,cons,points⟩ := cutMaskModel T cy
  have no : ∀ y∈W,y∉PrimeSpectrum.zeroLocus (vanishingIdeal Ω Z : Set (Poly Ω m)) := by
    intro y hy hz
    have closed := ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible
      (PrimeSpectrum.isClosed_zeroLocus (vanishingIdeal Ω Z : Set (Poly Ω m))).isOpen_compl).of_compl
    obtain ⟨x,hx,root⟩ := closedWitness (cons.inter closed) ⟨y,hy,hz⟩
    exact disj x ((points x).mp hx) root
  have inside : B.support⊆Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro y hy ⟨z,rfl⟩
    change i z∈((canonicalSupportCut Ω T (m+1)).pull g).support at hy
    rw [OpenClosedCut.support_pull,canonicalSupportCut_eq T cy W cons points] at hy
    apply no _ hy
    have eq := congrArg (fun h : Spec (.of (fourierComponentRing Z)) ⟶ _ ↦ h z) fac
    change g (i z) = _ at eq
    rw [eq]
    intro r hr
    change Ideal.Quotient.mk _ r ∈ z.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
    exact z.asIdeal.zero_mem
  have : LocallyOfFiniteType (sp ((chartMap D).comp MvPolynomial.C)) := chartParameter_locallyOfFiniteType D
  have finite (s : ℕᵒᵖ) : Finite (((L ⋙ B.selector (Λ)) ⋙ fourierCompactModuleFunctor C.j (Λ) q).obj s) := by
    have : Finite (regularLevelModule k s.unop) := finite_level k _
    have lc := (regularLevel_locallyConstant (k:=k) (chartMap D P) s.unop).mono
      (Q:=fun G : ModuleCat.{0} (Λ) ↦ Finite G) (fun _ ⟨e⟩ ↦ Finite.of_injective _ e.toLinearEquiv.injective)
    exact compactFinite_of_finiteCut C _ (B.selector_finite (Λ)) _ lc 2 s.unop
      (fourierIntegralLevelDiagram_annihilator (k:=k) (chartMap D P) s.unop) q
  obtain ⟨φ,onto⟩ := compactOpenCut_surjection U.ι C.j A B L i C.p outside d q bd high
    (fun s ↦ ⟨s.unop,fourierIntegralLevelDiagram_annihilator (k:=k) (chartMap D P) s.unop⟩) inside
    (eqToIso (congrArg (fun tree ↦ tree.selector (Λ)) same)) finite
  let specializeCoeffs := ModuleCat.extendScalars (specialize k ι ψ)
  have : Epi φ := (ModuleCat.epi_iff_surjective _).mpr onto
  let et := (constructibleChartCompactModule D T rfl (fun x _ ↦ full x) P cy C odd ι ψ q).some
  let es := (constructibleChartCompactModule D S rfl (fun x _ ↦ full x) P cx C odd ι ψ q).some
  let map := et.hom ≫ specializeCoeffs.map φ ≫ es.inv
  have : Epi map := inferInstanceAs (Epi (et.hom ≫ specializeCoeffs.map φ ≫ es.inv))
  exact ⟨map,(ModuleCat.epi_iff_surjective _).mp inferInstance⟩

end DimensionGrowth.EndpointOrthogonality
