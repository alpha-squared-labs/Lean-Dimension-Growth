/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightReducedGraphCompactRank
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleGraphStrata
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneCanonicalSupportCut

/-! Degreewise ranks and the top-weight spectrum of the reduced arithmetic
graph over any finite field containing the parameter coordinates. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    [Algebra E (Alg k)] [IsScalarTower k E (Alg k)] {p n b : ℕ} (A : Phase k p n) (z : Vec E p)
    (desc : A.definedOver) (size : A.bounded b)
local notation "t" => extendVec (algebraMap E (Alg k)) z
local notation "G" => graph (A.domain (t)) (A.value (t)) (A.unit (t))
local notation "w" => ((1 : Fin 2).natAdd n)
local notation "I₀" => supportEquationIdeal E (G)

omit [Fintype k] in
include desc in
/-- The first equation row of the canonical selector defines the whole
reduced graph closure after extension to the original algebraic closure. -/
theorem arithmeticGraphIdeal_map :
    (I₀).map (MvPolynomial.map (algebraMap E (Alg k))) = vanishingIdeal (Alg k) (G) := by
  have : IsAlgClosure E (Alg k) := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K:=k) E⟩
  exact stableVanishingIdeal_map (G) (parameterGraph_stable_of_coordinates A desc (t) z rfl)

omit [Fintype k] [Fintype E] [Algebra k E] [IsScalarTower k E (Alg k)] in
include size in
/-- A graph point gives an evaluation on the arithmetic unit chart. -/
theorem arithmeticGraphChart_nontrivial (non : (A.domain (t)).Nonempty) :
    Nontrivial (Localization.Away (Ideal.Quotient.mk (I₀) (X (w)))) := by
  obtain ⟨x,hx⟩ := non
  let y := BettiPhaseGraph.sectionPoint (A.value (t)) (A.unit (t)) x
  have hy : y ∈ (G) := section_mem _ _ _ x hx
  have nz := unit_nonzero (A.geometricFibre (t)) (A.geometricFibre_bounded size (t)) y hy
  let ev := (principalPolynomialPointsEquiv (I₀) (X (w)) (L:=Alg k)).symm
    ⟨y,fun f hf ↦ (eval₂_eq_eval_map _ y f).trans (mem_vanishingIdeal_iff.mp hf y hy),by
      simpa only [coordinate,eval_X,aeval_X] using nz⟩
  exact ev.toRingHom.domain_nontrivial

variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (I : Ideal (Poly E (n+2)))
    [Nontrivial (Localization.Away (Ideal.Quotient.mk I (X ((1 : Fin 2).natAdd n))))]
    (J : CompactificationOf (Over.mk (Spec.algebraMap E
      (Localization.Away (Ideal.Quotient.mk I (X ((1 : Fin 2).natAdd n)))))))
    (prime q : ℕ) [Fact prime.Prime] [CharP E prime] (card : Fintype.card E = prime^q)
local notation "roots" => arithmeticGraphCompactRoots A z ι ψ odd I J prime q card

include size desc in
/-- In every degree the number of arithmetic roots on the reduced graph
is the rank of the original bounded phase. -/
theorem reducedGraphCompactRoots_card (reduced : I.map (MvPolynomial.map (algebraMap E (Alg k))) =
    vanishingIdeal (Alg k) (G)) (non : (A.domain (t)).Nonempty) (hp : 2 ≠ prime)
    (seed : EtaleData) (j : ℕ) :
    ((roots) j).card = ((seed.withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ (t) j := by
  let F := A.geometricFibre (t)
  have fs := A.geometricFibre_bounded size (t)
  have gn : (G).Nonempty := non.elim fun x hx ↦ ⟨_,section_mem _ _ _ x hx⟩
  exact (arithmeticGraphCompactRoots_card A z ι ψ odd I J prime q card hp j).trans
    ((reducedChart_compactRank (G) ⟨_,complexity_nullary F fs⟩ gn ((0 : Fin 2).natAdd n) (w)
      (unit_nonzero F fs) I odd J reduced (parameterGraph_stable_of_coordinates A desc (t) z rfl) ι ψ j seed).trans
      (Fourier.boundedPhase_graphRank A size odd seed ι ψ (t) j).symm)

variable (raw : EtaleData)
local notation "σ₀" => withFinitePhaseSpectra (withAffineFibreSpectra (withClosedFibreSpectra (withCompactFibreSpectra raw ι) ι))

include size desc in
/-- Only the original higher-rank cutoff is needed to identify the last
degree's weight-i roots, with multiplicity, over E. -/
theorem arithmeticSeed_topRoots_reducedGraph (reduced : I.map (MvPolynomial.map (algebraMap E (Alg k))) =
    vanishingIdeal (Alg k) (G)) (non : (A.domain (t)).Nonempty) (nt : ψ ≠ 1) (hp : 2 ≠ prime)
    {i : ℕ} (hi : i ≤ 2*n)
    (cut : ∀ a > i, (((σ₀).withBettiGraphRanks ι).withGeometricRanks ι).rank A ψ (t) a = 0) :
    ((σ₀).eigenvalues A ψ (IsScalarTower.toAlgHom k E (Alg k)) z i).filter
      (fun β ↦ ‖β‖ = (residueSize E)^((i:ℝ)/2)) =
      ((roots) i).filter (fun β ↦ ‖β‖ = (residueSize E)^((i:ℝ)/2)) := by
  apply arithmeticSeed_topRoots_of_arithmeticGraph A z ι ψ odd I J prime q card desc size raw nt hp
    (Ideal.map_le_iff_le_comap.mp reduced.le) hi cut
  intro a ha
  exact Multiset.card_eq_zero.mp ((reducedGraphCompactRoots_card A z desc size ι ψ odd I J prime q card
    reduced non hp (σ₀) a).trans (cut a ha))

end DimensionGrowth.Deligne
