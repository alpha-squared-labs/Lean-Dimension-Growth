/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.GeometricWeightedPolynomialCompactModule
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankInputs
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerOriginalAffineChart

/-! The fixed realization on bounded weighted polynomial fibres, in all
degrees and at every geometric base point and frequency. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth
open EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n p m b : ℕ}
variable (S : Set (Vec (Alg k) n)) (P Q : Poly (Alg k) n) (cx : ∃ b, complexity S b)
  (nz : ∀ x ∈ S, eval x Q ≠ 0) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ)
  (ψ : AddChar k ℂ) (i : ℕ)

theorem geometricRanks_weightedPolynomial (E : EtaleData) :
    (E.withGeometricRanks ι).rank (geometricPolynomialPhaseWithUnit S P (fun x ↦ eval x Q)) ψ 0 i =
      finrank Coeff (geometricWeightedPolynomialCompactModule S P Q cx nz odd ι ψ i) := by
  classical
  by_cases one : ∀ x ∈ S, eval x Q = 1
  · rw [geometricWeightedPolynomialCompactModule,dite_eq_left one]
    exact geometricRanks_polynomial_of_unit_one S P cx _ one E odd ι ψ i
  · rw [geometricWeightedPolynomialCompactModule,dite_eq_right one]
    let pt := inhabited_of_nontrivialUnit S Q one
    exact geometricRanks_kummer E ι (geometricPolynomialPhaseWithUnit S P (fun x ↦ eval x Q)) ψ 0 i (polynomialConstructibleModel S P cx pt)
      (polynomialConstructibleModel S Q cx pt) nz odd one

namespace Twists
variable (T : Twists k p n m) (size : T.size b) (z : Vec (Alg k) p) (w : Vec (Alg k) m)

def boundedWeightedCompactModule :=
  geometricWeightedPolynomialCompactModule (T.domain z) (T.phasePolynomial z w) (T.kummerUnitPolynomial z)
    ⟨b,T.baseFibre_complexity size z⟩ (T.kummerUnitPolynomial_nonzero z size) odd ι ψ i

omit [Fintype k] in
theorem frozenPolynomialPhase_eq_withUnit : T.frozenPolynomialPhase z w =
    geometricPolynomialPhaseWithUnit (T.domain z) (T.phasePolynomial z w) (fun x ↦ eval x (T.kummerUnitPolynomial z)) := by
  unfold frozenPolynomialPhase geometricPolynomialPhaseWithUnit geometricPolynomialPhase
  congr 1
  funext _ x
  exact (T.kummerUnitPolynomial_eval z x).symm

theorem geometricRanks_weighted (E : EtaleData) :
    (E.withGeometricRanks ι).rank T.family ψ (Fin.append z w) i =
      finrank Coeff (T.boundedWeightedCompactModule odd ι ψ i size z w) := by
  rw [geometricRanks_fibre E ι k (p+m) n T.family ψ (Fin.append z w) i,
    T.family_geometricFibre_eq_frozen,T.frozenPolynomialPhase_eq_withUnit]
  exact geometricRanks_weightedPolynomial _ _ _ _ _ odd ι ψ i E

include odd size in
theorem geometricRanks_weighted_agree (E₁ E₂ : EtaleData) :
    (E₁.withGeometricRanks ι).rank T.family ψ (Fin.append z w) i =
      (E₂.withGeometricRanks ι).rank T.family ψ (Fin.append z w) i :=
  (T.geometricRanks_weighted odd ι ψ i size z w E₁).trans (T.geometricRanks_weighted odd ι ψ i size z w E₂).symm

end Twists
end DimensionGrowth
