/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzFinitePunctureEtale
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Cohomology.KatzAffineChartCompact
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneUncutRankCriterion
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.BettiUniformBound
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTraceBounds

/-! The affine chart of the Katz pencil is closed over the residue field. Its
closed-fibre trace formula and the uniform Betti bound apply on the same
compact groups on which the geometric pencil gives high-degree vanishing. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Katz
open EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem closedPencilWittTraceBound (seed : EtaleData) (ι : Coeff →+* ℂ)
    (n : ℕ) (lo : 4 ≤ n) (hi : n ≤ 6) :
    ∀ b ≤ n-3, ∃ C p₀, ProperPencilWittTraceBound (ι.comp (algebraMap ℚ_[2] Coeff)) n b C p₀ := by
  let data := Deligne.withFinitePhaseSpectra (Deligne.withAffineFibreSpectra (Deligne.withClosedFibreSpectra seed ι))
  let base := data.withBettiGraphRanks ι
  let H := base.withGeometricRanks ι
  obtain ⟨B,bounded⟩ := PencilSections.affinePhase_bounded n
  obtain ⟨C,N,betti⟩ := uniformBetti_geometricRanks data ι B
  obtain ⟨p₁,van⟩ := pencilChartInRange ι n lo hi
  intro b cap
  refine ⟨(C : ℝ),max N p₁,?_⟩
  intro k _ _ large Q F v hq hf ψ c nt nv P geom control p e _ _ card hp
  have odd : ringChar k ≠ 2 := (ringChar.eq k p) ▸ hp.symm
  let A := PencilSections.affinePhase Q F v
  let j := Algebra.ofId k (Alg k)
  have closed : zeroLocus (Alg k) (vanishingIdeal (Alg k) (pencilChartDomain Q F)) = pencilChartDomain Q F := by
    rw [← pencilChart_zeroLocus Q F]
    exact le_antisymm (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus _)) (zeroLocus_vanishingIdeal_le _)
  have trace : Deligne.phaseTraceAt A ψ j 0 H := Deligne.closedFibre_traceAndWeights A odd ι ψ seed j 0
    (PencilSections.affinePhase_definedOver Q F v) (bounded k Q F v hq hf) nt closed
  obtain ⟨degree,formula⟩ := trace
  have t0 : extendVec j.toRingHom (0 : Vec k 0) = 0 := Subsingleton.elim ..
  rw [t0] at degree
  have range := P.specializationRange_of_members (by omega) cap odd geom
  have groups := van b cap k ((le_max_right ..).trans_lt large) odd Q F v hq hf ψ c nt nv geom range control
  have cutoff (i : ℕ) (mem : i ∈ Finset.range (2*n+1)) (gt : n-2+b < i) :
      H.eigenvalues A ψ j 0 i = 0 := by
    have := groups i gt (by have := Finset.mem_range.mp mem; omega)
    apply Multiset.card_eq_zero.mp
    exact (degree i).1.trans ((geometricRanks_polynomial _ _ (pencilChart_constructible Q F hq hf)
      base odd ι ψ i).trans (Module.finrank_zero_of_subsingleton (R := Coeff) (M := pencilChartCompact Q F v hq hf odd ι ψ i)))
  have one : 1 ≤ residueSize k := by
    change (1 : ℝ) ≤ (Fintype.card k : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := k)))
  rw [c.weightedSum,← quadricCubic_chart_eq_memberTraces Q F v hq hf ψ nt p e card hp,
    ← PencilSections.affinePhase_sum,formula]
  apply (weightedFrobeniusTrace_bound _ _ _ one _ cutoff (fun i _ ↦ (degree i).2.1)).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zero_le_one.trans one) _)
  exact_mod_cast (show (∑ i ∈ Finset.range (2*n+1), (H.eigenvalues A ψ j 0 i).card) ≤ C by
    simp only [fun i ↦ (degree i).1]
    exact (betti k 0 n A ψ ((le_max_left ..).trans_lt large) (bounded k Q F v hq hf) nt 0).1)

/-- The Katz estimate, wild inertia and specialization on the geometric
realization, using the trace formula only for the closed pencil chart. -/
theorem singularAtInfinity_geometricRanks (seed : EtaleData) (ι : Coeff →+* ℂ) :
    Claim.singularAtInfinity (seed.withGeometricRanks ι) :=
  singularAtInfinity_of_wittPencilTraces seed ι (closedPencilWittTraceBound seed ι)

end DimensionGrowth.Katz

namespace DimensionGrowth
/-- The singular-at-infinity estimates, wild inertia bound and pencil specialization on the common
realization.

The trace on the closed affine pencil chart and the compact rank bound give the sum estimate
for quadratic–cubic systems in five and six variables. The wild inertia criterion uses
`ℚ_[2]`, and the geometric specialization maps are for projective dimensions four and five
with `a ≤ 1`. The cited theorems treat more general pencils.

N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999), Theorems 5 and 15 for the sum
bounds, Lemmas 6, 7 and 11 and Corollaries 8 and 14 for the pencil estimates. For specialization,
see the proof of Theorem 13, p. 886, citing SGA 7 I, Exposé I, Corollaire 4.3. -/
theorem referenceEtale_singularAtInfinity : Claim.singularAtInfinity referenceEtale :=
  Katz.singularAtInfinity_geometricRanks referenceEtaleSeed geometricCoefficientEmbedding

/-- The all-sections exponential-sum estimate on the common realization. The proper-pencil cutoff
and the trace formula use the same compactly supported groups of the affine chart.

N. M. Katz, *Estimates for ‘singular’ exponential sums* (1999), Lemmas 6, 7 and 11, Corollaries 8
and 14, and the specialization argument in the proof of Theorem 13, p. 886. N. M. Katz, *Sums of
Betti numbers in arbitrary characteristic* (2001), Theorem 12. -/
theorem referenceEtale_allGeometricSections : Inference.allGeometricSections referenceEtale :=
  fun katz trace betti _ ↦
    Katz.allGeometricSections_of_chart referenceEtaleSeed geometricCoefficientEmbedding
      (Katz.pencilChartInRange geometricCoefficientEmbedding) katz trace betti

end DimensionGrowth
