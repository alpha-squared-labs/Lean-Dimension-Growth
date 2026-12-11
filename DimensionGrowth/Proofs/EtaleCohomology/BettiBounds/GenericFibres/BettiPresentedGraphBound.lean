/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiPresentedStratumCompact
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffinePatternEstimate

/-! On both polynomial coefficient charts the accepted strata can be
computed on the reductions of the bounded affine equation presentations. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom EndpointOrthogonality ConstructiblePhaseModel FourierConstructibleCurve
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n b : ℕ} (S : Set (Vec (Alg k) n)) (P Q : Poly (Alg k) n)
local notation "G" => graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "A" => fourierComponentRing S
local notation "π" => projection S P Q
local notation "base" B:arg => ((algebraMap Ω B).comp (algebraMap k Ω)).toAlgebra

omit [Fintype k] in
theorem unitGraphOpen_contains (U : ConstructiblePhaseModel (k := k) S (fun x ↦ eval x Q))
    (nz : ∀ x ∈ S, eval x Q ≠ 0) {c : ℕ} (source : complexity S c) (cg : complexity (G) b) :
    fourierSchemeDomain (G) cg ⊆ Set.range (Spec.algebraMap (A) U.unitChart ≫ inv (π)) := by
  let l := Spec.algebraMap (A) U.unitChart
  have loc : Set.range l = (PrimeSpectrum.basicOpen U.phase : Set (PrimeSpectrum (A))) :=
    PrimeSpectrum.localization_away_comap_range _ U.phase
  have inc : fourierSchemeDomain S source ⊆ Set.range l := by
    rw [loc]
    apply fourierSchemeDomain_subset_of_closedPoints S (fourierSchemeDomain_constructible S source)
      PrimeSpectrum.isConstructible_basicOpen
    intro y hy
    have on := (affinePoint_mem_fourierSchemeDomain S source y).mp hy
    change evaluation S y U.phase ≠ 0
    rw [U.evaluation_eq y on]
    exact nz y.val on
  rw [coordinateRingEquiv_domain S P Q source cg]
  intro p hp
  obtain ⟨y,hy⟩ := inc hp
  refine ⟨y,?_⟩
  change inv (π) (l y) = p
  rw [hy]
  exact congrArg (fun h : Spec (.of (fourierComponentRing (G))) ⟶ Spec (.of (fourierComponentRing (G))) ↦ h p) (IsIso.hom_inv_id (π))



/-- The remaining estimate on the explicit affine model. The
polynomials defining the model are bounded before taking its reduction. -/
def PresentedGraphBound {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] {f : X ⟶ Spec (.of (Alg k))}
    (C : TauCeti.Compactification f) (D : ℕᵒᵖ ⥤ ModSheaf X (Integral k))
    (j : X ⟶ Spec (.of (fourierComponentRing (G)))) [IsOpenImmersion j] (cg : complexity (G) b) (cover : fourierSchemeDomain (G) cg ⊆ Set.range j)
    (N E B : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : Prop := by
  classical
  exact ∀ (a : Finset (Poly Ω (n+2))) (v : Fin a.card → Bool), a.card ≤ N →
    let z := polynomialVanishingProfile a v
    ∀ (points : ∀ y, zeroPattern a y = z → y ∈ (G)) (onSupport : {p | primePattern (G) a p = z} ⊆ fourierSchemeDomain (G) cg),
    (patternEquations a z).card ≤ N+1 → (∀ h ∈ patternEquations a z, h.totalDegree ≤ E) →
    let u := presentedStratumImmersion (G) j a v (onSupport.trans cover) points
    ∑ d ∈ Finset.range (2*n+1), finrank Coeff ((ModuleCat.extendScalars (specialize k ι ψ)).obj
      (limit ((D ⋙ arithmeticPullback u (ModuleCat.{0} (Λ))) ⋙ fourierCompactModuleFunctor (u ≫ C.j).toImage (Λ) d))) ≤ B

theorem uncutPatternBound_of_presented {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] {f : X ⟶ Spec (.of (Alg k))}
    (C : TauCeti.Compactification f) (D : ℕᵒᵖ ⥤ ModSheaf X (Integral k))
    (j : X ⟶ Spec (.of (fourierComponentRing (G)))) [IsOpenImmersion j] (cg : complexity (G) b) (cover : fourierSchemeDomain (G) cg ⊆ Set.range j)
    (N E B : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (bound : PresentedGraphBound S P Q C D j cg cover N E B ι ψ) :
    UncutPatternBound S P Q cg C D j N E B ι ψ := by
  intro a v num z points on count deg
  apply Eq.trans_le _ (bound a v num (fun y h ↦ points h) on count deg)
  exact Finset.sum_congr rfl fun d _ ↦ uncutStratumRank_eq_presented (G) j a v (on.trans cover)
    (fun y h ↦ points h) C D d ι ψ

variable (cx : ∃ c, complexity S c) (pt : S.Nonempty) (nz : ∀ x ∈ S, eval x Q ≠ 0) (odd : ringChar k ≠ 2)
local notation "M₀" => polynomialConstructibleModel S P cx pt
local notation "U₀" => polynomialConstructibleModel S Q cx pt
local notation "B₀" => (U₀).unitChart
local notation "loc" => algebraMap (A) (B₀)
local notation "D₀" => signedTower (k := k) (loc (M₀).phase) (loc (U₀).phase) ((U₀).unitChartEtale odd nz)

omit [Fintype k] in
theorem additiveGraphOpen_contains (cg : complexity (G) b) :
    fourierSchemeDomain (G) cg ⊆ Set.range ((𝟙 _) ≫ inv (π)) := by
  intro p _
  exact ⟨(π) p,congrArg (fun h : Spec (.of (fourierComponentRing (G))) ⟶ _ ↦ h p) (IsIso.hom_inv_id (π))⟩

/-- Only the actual additive or signed polynomial diagram on a bounded
equation model is tested, according to the given unit on the support. -/
def PolynomialPresentedBound (cg : complexity (G) b) (N E B : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) : Prop :=
  letI : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S pt.choose_spec⟩).toRingHom.domain_nontrivial
  letI : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  letI := base (A)
  letI := (U₀).unitChart_nontrivial nz
  letI := base (B₀)
  letI : IsOpenImmersion (Spec.algebraMap (A) (B₀)) := Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (A)) (U₀).phase
  ((∀ x ∈ S, eval x Q = 1) → PresentedGraphBound S P Q
    (fourierAmbientCoverModel (k := k) (K := Ω) (M₀).phase).base (fourierIntegralLevelDiagram (k := k) (M₀).phase)
    ((𝟙 _) ≫ inv (π)) cg (additiveGraphOpen_contains S P Q cg) N E B ι ψ) ∧
  ((¬∀ x ∈ S, eval x Q = 1) → PresentedGraphBound S P Q ((U₀).unitCompactification odd) (D₀)
    (Spec.algebraMap (A) (B₀) ≫ inv (π)) cg (unitGraphOpen_contains S P Q (U₀) nz cx.choose_spec cg) N E B ι ψ)

theorem polynomialPatternBound_of_presented (cg : complexity (G) b) (N E B : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (h : PolynomialPresentedBound S P Q cx pt nz odd cg N E B ι ψ) :
    PolynomialPatternBound S P Q cx pt nz odd cg N E B ι ψ := by
  let : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S pt.choose_spec⟩).toRingHom.domain_nontrivial
  let : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  let := base (A)
  let := (U₀).unitChart_nontrivial nz
  let := base (B₀)
  let : IsOpenImmersion (Spec.algebraMap (A) (B₀)) := Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (A)) (U₀).phase
  exact ⟨fun one ↦ uncutPatternBound_of_presented S P Q _ _ _ cg _ N E B ι ψ (h.1 one),
    fun other ↦ uncutPatternBound_of_presented S P Q _ _ _ cg _ N E B ι ψ (h.2 other)⟩

end DimensionGrowth.BettiPhaseGraph

namespace DimensionGrowth
open BettiPhaseGraph EllipticArtinSchreier

/-- The estimate on the reductions of the affine presentations implies
the full shared geometric BETTI input. -/
theorem uniformBetti_of_presentedGraphBounds (seed : EtaleData) (ι : Coeff →+* ℂ)
    (est : ∀ n N E : ℕ, ∃ B p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k] (S : Set (Vec (Alg k) n))
      (P Q : Poly (Alg k) n) (cx : ∃ c, complexity S c) (pt : S.Nonempty) (nz : ∀ x ∈ S, eval x Q ≠ 0)
      (odd : ringChar k ≠ 2) {b : ℕ} (cg : complexity (graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)) b)
      (ψ : AddChar k ℂ), p₀ < ringChar k → ψ ≠ 1 → PolynomialPresentedBound S P Q cx pt nz odd cg N E B ι ψ) :
    Claim.uniformBetti ((seed.withBettiGraphRanks ι).withGeometricRanks ι) := by
  apply uniformBetti_of_uncutPatternBounds
  intro n N E
  obtain ⟨B,p₀,h⟩ := est n N E
  exact ⟨B,p₀,fun k _ _ S P Q cx pt nz odd {_} cg ψ good nt ↦
    polynomialPatternBound_of_presented S P Q cx pt nz odd cg N E B ι ψ (h k S P Q cx pt nz odd cg ψ good nt)⟩

end DimensionGrowth
