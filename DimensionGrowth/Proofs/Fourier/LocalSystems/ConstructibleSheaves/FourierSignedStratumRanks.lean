/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformStratumRanks
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphStratumSum

/-! One family of polynomial tests for the original signed ranks at all
frequencies on the same constructible fibre. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Opposite Module
namespace DimensionGrowth.Twists
open scoped Classical
open EndpointOrthogonality BettiPhaseGraph EtaleCompactSections EtaleLinearHom FourierConstructibleCurve ConstructiblePhaseModel
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients KummerSign
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n p m b : ℕ} (T : Twists k p n m)
    (size : T.size b) (z : Vec (Alg k) p) (pt : (T.domain z).Nonempty)
local notation "Ω" => Alg k
local notation "S" => T.domain z
local notation "A" => fourierComponentRing (S)
local notation "cx" => Exists.intro b (T.baseFibre_complexity size z)
local notation "U₀" => polynomialConstructibleModel (S) (T.kummerUnitPolynomial z) (cx) pt
local notation "P" w:arg => polynomialConstructibleModel (S) (T.phasePolynomial z w) (cx) pt
local notation "B₀" => (U₀).unitChart
local notation "loc" => algebraMap (A) (B₀)
local notation "f" => Spec.algebraMap (A) (B₀)
local notation "nz" => T.kummerUnitPolynomial_nonzero z size
local notation "O" => Integral k

/-- On the principal unit chart every admitted stratum contributes its
uncut signed tower. Both the tests and the unit chart are fixed before
varying the additive frequency. -/
theorem uniformSignedStratumRankSum (base : EtaleData) (odd : ringChar k ≠ 2)
    (nonone : ¬ ∀ y ∈ S, eval y (T.kummerUnitPolynomial z) = 1) :
    letI := (U₀).unitChart_nontrivial (nz)
    letI := ((algebraMap Ω (B₀)).comp (algebraMap k Ω)).toAlgebra
    ∃ (t : Finset (Poly Ω n)) (zs : Finset (Finset (Poly Ω n))),
      t.card ≤ b*b + phaseSelectorBound n b ∧ (∀ h ∈ t, h.totalDegree ≤ max b (phaseSelectorBound n b)) ∧
      zs ⊆ t.powerset ∧ (∀ y, y ∈ S ↔ zeroPattern t y ∈ zs) ∧ ∀ (w : Vec Ω m) d ι ψ,
      let D := signedTower (k := k) (loc (P w).phase) (loc (U₀).phase) ((U₀).unitChartEtale odd (nz))
      (base.withGeometricRanks ι).rank T.family ψ (Fin.append z w) d ≤ ∑ v : Fin t.card → Bool,
        if polynomialVanishingProfile t v ∈ zs then uncutStratumRank (polynomialTestOpens (S) (f) t)
          ((U₀).unitCompactification odd) D v d ι ψ else 0 := by
  classical
  let := (U₀).unitChart_nontrivial (nz)
  let := ((algebraMap Ω (B₀)).comp (algebraMap k Ω)).toAlgebra
  have source := T.baseFibre_complexity size z
  obtain ⟨a,na,da,test⟩ := (U₀).unitChartCut_bounded source
  obtain ⟨t,zs,sub,num,deg,inside,_,rule⟩ := boundedRefinedPatterns source a na da
  refine ⟨t,zs,num,deg,inside,rule,fun w d ι ψ ↦ ?_⟩
  let D := signedTower (k := k) (loc (P w).phase) (loc (U₀).phase) ((U₀).unitChartEtale odd (nz))
  let C := (U₀).unitCompactification odd
  let W := polynomialTestOpens (S) (f) t
  rw [T.geometricRanks_weighted odd ι ψ d size z w base]
  unfold boundedWeightedCompactModule geometricWeightedPolynomialCompactModule
  rw [dite_eq_right nonone]
  apply ((P w).signCompactModule_patternRank (U₀) (nz) odd W d ι ψ).trans
  apply Finset.sum_le_sum
  intro v _
  let s := testStratumImmersion W v
  have dec (h) (hh : h ∈ t) (y : testStratum W v) :
      Ideal.Quotient.mk (vanishingIdeal Ω (S)) h ∈ ((f) (s y)).asIdeal ↔ h ∈ polynomialVanishingProfile t v := by
    rw [← (polynomialStratum_pattern (S) (f) t v).2 y]
    change _ ↔ h ∈ t.filter _
    rw [Finset.mem_filter,and_iff_right hh]
  by_cases ok : polynomialVanishingProfile t v ∈ zs
  · rw [ite_eq_left ok]
    apply patternRank_le_uncutStratum W C D (U₀).unitChartCut v _ d ι ψ
    rcases test s (fun h hh ↦ by
      by_cases on : h ∈ polynomialVanishingProfile t v
      · exact .inl fun y ↦ (dec h (sub hh) y).mpr on
      · exact .inr fun y ↦ mt (dec h (sub hh) y).mp on) with keep | zero
    · have := Deligne.geometricTwo_neZero odd
      exact .inl ⟨signedCut_restrictionTower (loc (P w).phase) (loc (U₀).phase) ((U₀).unitChartEtale odd (nz)) Ω
        (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : Ω))) (IsLocalization.Away.algebraMap_isUnit (U₀).phase) s (U₀).unitChartCut keep⟩
    · exact .inr ((Functor.isZero_iff _).mpr fun i ↦ zero (D.obj i))
  · rw [ite_eq_right ok]
    apply (patternRank_zero_of_stratum W C D (U₀).unitChartCut v _ d ι ψ).le
    apply pullbackZeroOff D (U₀).unitChartCut (U₀).unitChartLocus (U₀).unitChartCut_stalks s
    intro y
    change (f) (s y) ∉ (U₀).locus
    rw [(U₀).locus_eq_schemeDomain source,primePattern_domain _ t source zs inside rule]
    change primePattern (S) t ((f) (s y)) ∉ zs
    exact fun h ↦ ok ((polynomialStratum_pattern (S) (f) t v).2 y ▸ h)

end DimensionGrowth.Twists
