/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPatternSectionBetti
public import TauCeti.Algebra.MvPolynomial.Degrees

/-! Compact Betti sums of the actual additive character module with its
quadratic unit on all affine sections of an integral Boolean mask. -/
@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The two polynomial functions give a single bounded phase even when
neither has a preferred expression on the complement of the support. -/
private theorem signedPolynomialBound (r c d : ℕ) : ∃ B, ∀ (k : Type) [Field k] (S : Set (Vec (Alg k) r))
    (f h : Poly (Alg k) r), complexity S c → f.totalDegree≤d → h.totalDegree≤d →
    (∀ x ∈ S,eval x h≠0) → (geometricPolynomialPhaseWithUnit S f (fun x ↦ eval x h)).bounded B := by
  obtain ⟨B,all⟩ := geometricPolynomialPhase_bounded r c d
  refine ⟨B,fun k _ S f h mask df dh nz ↦ ?_⟩
  have first := all k S f mask df
  have second := all k S h mask dh
  exact ⟨first.1,first.2.1,second.2.1,first.2.2.2.1,second.2.2.2.1,fun x hx ↦ nz (back x) hx⟩

/-- Every finite support, infinite support and empty support uses its actual
compact module here. The bound precedes all coefficients and additive characters. -/
theorem signedPolynomialCompactSums (ι : Coeff →+* ℂ) (r c d : ℕ) :
    ∃ C p₀, ∀ (k : Type) [Field k] [Fintype k] (S : Set (Vec (Alg k) r)) (f h : Poly (Alg k) r)
      (mask : complexity S c) (nz : ∀ x ∈ S,eval x h ≠ 0) (odd : ringChar k≠2) (ψ : AddChar k ℂ),
      p₀ < ringChar k → f.totalDegree≤d → h.totalDegree≤d → ψ≠1 →
      let M := geometricWeightedPolynomialCompactModule S f h ⟨c,mask⟩ nz odd ι ψ
      (∑ i ∈ Finset.range (2*r+1), finrank Coeff (M i)) ≤ C ∧ ∀ i > 2*r, finrank Coeff (M i)=0 := by
  obtain ⟨B,bounded⟩ := signedPolynomialBound r c d
  obtain ⟨C,p₀,est⟩ := uniformBetti_geometricRanks referenceEtaleGraphSeed ι B
  refine ⟨C,p₀,fun k _ _ S f h mask nz odd ψ good df dh nt ↦ ?_⟩
  let A := geometricPolynomialPhaseWithUnit S f (fun x ↦ eval x h)
  let E := referenceEtaleGraphSeed.withBettiGraphRanks ι
  have each (i) : (E.withGeometricRanks ι).rank A ψ 0 i =
      finrank Coeff (geometricWeightedPolynomialCompactModule S f h ⟨c,mask⟩ nz odd ι ψ i) := ranks_of_representatives E ι A 0 f h (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ⟨c,mask⟩ nz odd ψ i
  have bound : (∑ i ∈ Finset.range (2*r+1),(E.withGeometricRanks ι).rank A ψ 0 i) ≤ C ∧
      ∀ i > 2*r,(E.withGeometricRanks ι).rank A ψ 0 i=0 := est k 0 r A ψ good (bounded k S f h mask df dh nz) nt 0
  simpa only [each] using bound

variable {n b r : ℕ} (s : IntegralPatternFormat b) {k : Type} [Field k]
    (φ : IntegralPatternRing n b s →+* Alg k) (J : Fin n → Poly (Alg k) r)

/-- The actual support on the affine section after coefficient specialization. -/
def integralSectionSupport := topTwistChartMap J ⁻¹' integralPatternFibre s φ

theorem integralSectionSupport_complexity : ∃ c, complexity (integralSectionSupport s φ J) c := by
  obtain ⟨c,h⟩ := integralPatternFibre_uniformComplexity n b s
  exact ⟨_,topTwistChart_preimageComplexity J (fun i ↦ Finset.le_sup (f:=fun i ↦ (J i).totalDegree) (Finset.mem_univ i)) (h _ φ)⟩

variable [Fintype k] (f h : Poly (Alg k) n)
/-- Compact module of the genuine quadratic twist of the specialized
Artin–Schreier phase restricted to a geometric linear section. -/
def integralSectionCompactModule (nz : ∀ x ∈ integralSectionSupport s φ J,eval x (aeval J h) ≠ 0)
    (odd : ringChar k≠2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (i : ℕ) : ModuleCat.{0} Coeff :=
  geometricWeightedPolynomialCompactModule (integralSectionSupport s φ J) (aeval J f) (aeval J h)
    (integralSectionSupport_complexity s φ J) nz odd ι ψ i

/-- For each fixed integral format and degree, the budget is chosen before
the characteristic, coefficient point, linear map, phase, unit and character.
Every affine section is allowed, including degenerate linear maps. -/
theorem integralSectionCompactModule_uniformBetti (ι : Coeff →+* ℂ) (r d : ℕ) :
    ∃ C p₀, ∀ (k : Type) [Field k] [Fintype k] (φ : IntegralPatternRing n b s →+* Alg k)
      (J : Fin n → Poly (Alg k) r) (f h : Poly (Alg k) n)
      (nz : ∀ x ∈ integralSectionSupport s φ J,eval x (aeval J h) ≠ 0) (odd : ringChar k≠2) (ψ : AddChar k ℂ),
      p₀ < ringChar k → (∀ i,(J i).totalDegree≤1) → f.totalDegree≤d → h.totalDegree≤d → ψ≠1 →
      let M := integralSectionCompactModule s φ J f h nz odd ι ψ
      (∑ i ∈ Finset.range (2*r+1),finrank Coeff (M i)) ≤ C ∧ ∀ i > 2*r, finrank Coeff (M i)=0 := by
  obtain ⟨c,mask⟩ := integralPatternFibre_uniformComplexity n b s
  obtain ⟨C,p₀,est⟩ := signedPolynomialCompactSums ι r (r+c+c*1) d
  refine ⟨C,p₀,fun k _ _ φ J f h nz odd ψ good degree df dh nt ↦ ?_⟩
  have low (P : Poly (Alg k) n) : (aeval J P).totalDegree ≤ P.totalDegree := by
    simpa using totalDegree_aeval_le (D:=1) P (fun i _ ↦ degree i)
  exact est k _ _ _ (topTwistChart_preimageComplexity J degree (mask _ φ)) nz odd ψ good ((low f).trans df) ((low h).trans dh) nt

end DimensionGrowth.Fourier
