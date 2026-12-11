/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPolynomialTestStrata
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiStratifiedRankSum
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPhasePatternRanks
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphOpenCoordinates

/-! Uniformly many graph strata control the actual compact rank sums
on the original additive and quadratic unit charts. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom EndpointOrthogonality ConstructiblePhaseModel
open FourierConstructibleCurve EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n b c : ℕ} (S : Set (Vec (Alg k) n)) (P Q : Poly (Alg k) n)
local notation "G" => graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)
local notation "Ω" => Alg k
local notation "Λ" => Integral k
local notation "A" => fourierComponentRing S
local notation "π" => projection S P Q
local notation "base" B:arg => ((algebraMap Ω B).comp (algebraMap k Ω)).toAlgebra

/-- The family of tests can be chosen before the embedding, additive
character, degree range and numerical bound on the individual charts. -/
@[expose] def HasGraphStratumSum (cx : complexity (G) b) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    {f : X ⟶ Spec (.of Ω)} (C : TauCeti.Compactification f) (D : ℕᵒᵖ ⥤ ModSheaf X (Λ))
    (j : X ⟶ Spec (.of (fourierComponentRing (G))))
    (M : (Coeff →+* ℂ) → AddChar k ℂ → ℕ → ModuleCat.{0} Coeff) (N E : ℕ) : Prop := by
  classical
  exact
    ∃ (a : Finset (Poly Ω (n+2))) (zs : Finset (Finset (Poly Ω (n+2)))), a.card ≤ N ∧ zs.card ≤ 2^N ∧
    (∀ x, x ∈ (G) ↔ zeroPattern a x ∈ zs) ∧
    fourierSchemeDomain (G) cx = {p | primePattern (G) a p ∈ zs} ∧
    (∀ z ∈ zs, (patternEquations a z).card ≤ N+1 ∧ ∀ h ∈ patternEquations a z, h.totalDegree ≤ E) ∧
    ∀ ι ψ (degs : Finset ℕ),
    ∑ d ∈ degs, finrank Coeff (M ι ψ d) ≤
      ∑ v : Fin a.card → Bool, if polynomialVanishingProfile a v ∈ zs then
        ∑ d ∈ degs, uncutStratumRank (polynomialTestOpens (G) j a) C D v d ι ψ else 0

omit [Fintype k] in
private theorem pullbackZeroOff {X Y : Scheme.{0}} (D : ℕᵒᵖ ⥤ ModSheaf X (Λ))
    (L : ModSheaf X (Λ) ⥤ ModSheaf X (Λ)) (S : Set X)
    (supp : ∀ F, FourierConstructibleStalks S F (L.obj F)) (g : Y ⟶ X) (off : ∀ y : Y, g y ∉ S) :
    IsZero ((D ⋙ L) ⋙ arithmeticPullback g (ModuleCat.{0} (Λ))) := by
  apply (Functor.isZero_iff _).mpr
  intro a
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' Y).jointlyReflectIsomorphisms (ModuleCat.{0} (Λ))).isZero_iff).mpr
  rintro ⟨_,⟨y⟩⟩
  have out : (geometricPoint y ≫ g) default ∉ S := by simpa using off y
  exact ((supp (D.obj a) _ (geometricPoint y ≫ g)).2 out).of_iso
    ((arithmeticPullbackStalk g (ModuleCat.{0} (Λ)) (geometricPoint y)).app _)

private theorem graphSum {X : Scheme.{0}} [IsNoetherian X] {g : X ⟶ Spec (.of Ω)}
    (C : TauCeti.Compactification g) (D : ℕᵒᵖ ⥤ ModSheaf X (Λ)) (L : ModSheaf X (Λ) ⥤ ModSheaf X (Λ))
    (f : X ⟶ Spec (.of (A))) {a₀ : ℕ} (source : complexity S a₀)
    (supp : ∀ F, FourierConstructibleStalks (f ⁻¹' fourierSchemeDomain S source) F (L.obj F))
    (cx : complexity (G) b) (t : Finset (Poly Ω n)) (size : t.card ≤ c)
    (degree : ∀ p ∈ t, p.totalDegree ≤ c) (decides : decidesPhaseTower f D L t)
    (exc : ∀ {m : ℕ} (W : Fin m → X.Opens) d ι ψ, finrank Coeff (cutCompactModule C D L d ι ψ) ≤
      ∑ v : Fin m → Bool, finrank Coeff (cutCompactModule C D (patternCut W v L) d ι ψ)) :
    HasGraphStratumSum S P Q cx C D (f ≫ inv (π)) (fun ι ψ d ↦ cutCompactModule C D L d ι ψ) (b*b+c)
      (max (max b c) (1+(b*b+c)*max b c)) := by
  classical
  let j := f ≫ inv (π)
  have fac (x : X) : f x = (π) (j x) := congrArg (fun u : X ⟶ Spec (.of (A)) ↦ u x)
    (show f = j ≫ (π) by simp [j])
  obtain ⟨a,zs,num,count,points,dom,charts,keep⟩ := boundedGraphStratumTowers S P Q cx f j fac D L t size degree decides
  let W := polynomialTestOpens (G) j a
  refine ⟨a,zs,num,count,points,dom,charts,fun ι ψ degs ↦ ?_⟩
  apply (Finset.sum_le_sum fun d (hd : d ∈ degs) ↦ exc W d ι ψ).trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : polynomialVanishingProfile a v ∈ zs
  · rw [ite_eq_left hv]
    exact Finset.sum_le_sum fun d _ ↦ patternRank_le_uncutStratum W C D L v (keep v) d ι ψ
  · rw [ite_eq_right hv]
    let s := testStratumImmersion W v
    have off (y : testStratum W v) : s y ∉ f ⁻¹' fourierSchemeDomain S source := by
      change f (s y) ∉ fourierSchemeDomain S source
      rw [fac (s y)]
      change j (s y) ∉ (π) ⁻¹' fourierSchemeDomain S source
      rw [← coordinateRingEquiv_domain S P Q source cx,dom]
      change primePattern (G) a (j (s y)) ∉ zs
      rw [(polynomialStratum_pattern (G) j a v).2 y]
      exact hv
    have zero := pullbackZeroOff D L _ supp s off
    exact (Finset.sum_eq_zero fun d _ ↦ patternRank_zero_of_stratum W C D L v zero d ι ψ).le

variable {u v : Vec (Alg k) n → Alg k} (M : ConstructiblePhaseModel (k := k) S v)
    (U : ConstructiblePhaseModel (k := k) S u) (nz : ∀ x ∈ S, u x ≠ 0) (odd : ringChar k ≠ 2)

/-- The number of graph tests for the shared additive rank is bounded
by the joint graph complexity and the complexity of the support. -/
theorem additiveGraphStratumSum (support : complexity S c) (cx : complexity (G) b) :
    letI : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
    letI : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
    letI := base (A)
    HasGraphStratumSum S P Q cx (fourierAmbientCoverModel (k := k) (K := Ω) M.phase).base
      (fourierIntegralLevelDiagram (k := k) M.phase) ((𝟙 _) ≫ inv (π)) (M.compactModule odd)
      (b*b + phaseSelectorBound n c)
      (max (max b (phaseSelectorBound n c)) (1+(b*b + phaseSelectorBound n c)*max b (phaseSelectorBound n c))) := by
  let : Nontrivial (A) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S M.inhabitedDomain.choose_spec⟩).toRingHom.domain_nontrivial
  let : NeZero (2 : Ω) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)⟩
  let := base (A)
  obtain ⟨t,num,deg,test⟩ := M.additiveCut_boundedTower support
  have supp (F) : FourierConstructibleStalks ((𝟙 (Spec (.of (A)))) ⁻¹' fourierSchemeDomain S support) F (M.cut.obj F) := by
    rw [← M.locus_eq_schemeDomain support]
    exact M.cut_stalks F
  exact graphSum S P Q _ _ M.cut (𝟙 _) support supp cx t num deg test (fun W d ι ψ ↦ M.compactModule_patternRank odd W d ι ψ)

local notation "B" => U.unitChart
local notation "loc" => algebraMap (A) (B)
local notation "D" => signedTower (k := k) (loc M.phase) (loc U.phase) (U.unitChartEtale odd nz)

/-- The same test count applies to the shared quadratic twist for an
arbitrary unit on the support. -/
theorem signedGraphStratumSum (support : complexity S c) (cx : complexity (G) b) :
    letI := U.unitChart_nontrivial nz
    letI := base (B)
    HasGraphStratumSum S P Q cx (U.unitCompactification odd) (D) (Spec.algebraMap (A) (B) ≫ inv (π))
      (M.signCompactModule U nz odd) (b*b + phaseSelectorBound n c)
      (max (max b (phaseSelectorBound n c)) (1+(b*b + phaseSelectorBound n c)*max b (phaseSelectorBound n c))) := by
  let := U.unitChart_nontrivial nz
  let := base (B)
  obtain ⟨t,num,deg,test⟩ := M.signedCut_boundedTower U nz odd support
  have supp (F) : FourierConstructibleStalks ((Spec.algebraMap (A) (B)) ⁻¹' fourierSchemeDomain S support) F (U.unitChartCut.obj F) := by
    rw [← U.locus_eq_schemeDomain support]
    exact U.unitChartCut_stalks F
  exact graphSum S P Q _ (D) U.unitChartCut _ support supp cx t num deg test (fun W d ι ψ ↦
    M.signCompactModule_patternRank U nz odd W d ι ψ)

end DimensionGrowth.BettiPhaseGraph
