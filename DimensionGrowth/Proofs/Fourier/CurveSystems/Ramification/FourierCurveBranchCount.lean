/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveAffineDegreePieces
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.TopTwistExceptionalLocus

/-! Uniform bounds on the number of positive-dimensional branches of the
original Fourier fibre. The coefficient level and residue field are arbitrary. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth
namespace FourierConstructibleCurve

/-- A bound before choosing the field on the original nonmaximal minimal primes. -/
theorem branchCount_bound (b n : ℕ) : ∃ C : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (S : Set (Vec k n)), complexity S b →
      Nat.card {T : (vanishingIdeal k S).minimalPrimes // ¬T.val.IsMaximal} ≤ C := by
  obtain ⟨C,count⟩ := minimalPrimeCount_bound b n
  refine ⟨C,fun k _ _ S cx ↦ ?_⟩
  let M := (vanishingIdeal k S).minimalPrimes
  have : Finite M := ((vanishingIdeal k S).finite_minimalPrimes_of_isNoetherianRing _).to_subtype
  exact (Nat.card_le_card_of_injective (fun T : {T : M // ¬ T.val.IsMaximal} ↦ T.val)
    Subtype.val_injective).trans (count k S cx)

end FourierConstructibleCurve

/-- The original size budget alone fixes the number of nonmaximal branches,
before choosing the characteristic, number of variables, fibre or frequency. -/
theorem Twists.curveBranchCount_bound (b : ℕ) : ∃ C : ℕ, ∀ (k : Type) [Field k]
    (p n m : ℕ) (T : Twists k p n m), T.size b → ∀ z,
      Nat.card {P : (vanishingIdeal (Alg k) (T.domain z)).minimalPrimes // ¬P.val.IsMaximal} ≤ C := by
  choose D count using FourierConstructibleCurve.branchCount_bound b
  refine ⟨∑ n ∈ Finset.range (b+1),D n,fun k _ p n m T size z ↦ ?_⟩
  have cx := T.baseFibre_complexity size z
  exact (count n (Alg k) _ cx).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le cx.1)))

end DimensionGrowth
