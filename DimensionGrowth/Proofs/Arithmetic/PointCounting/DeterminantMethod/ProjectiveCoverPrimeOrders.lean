/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverMinorUpper
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverGoodPrime
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverPrimeMass

/-! Recombine local powers on the original full-rank projective matrix
into a lower bound for the norm of its integral minor ideal. -/

@[expose] public noncomputable section
open MvPolynomial NumberField
open scoped Classical BigOperators
namespace DimensionGrowth

theorem projectiveMinor_primeOrderSum {K : Type} [Field K] [NumberField K] (I : Ideal (𝓞 K))
    (nonzero : I ≠ ⊥) (S : Finset (Ideal (𝓞 K))) (v : Ideal (𝓞 K) → ℕ)
    (orders : ∀ P ∈ S, P ≠ ⊥ ∧ P.IsMaximal ∧ I ≤ P^(v P)) :
    ∑ P ∈ S, (v P:ℝ)*Real.log P.absNorm ≤ Real.log I.absNorm := by
  have incl : I ≤ ∏ P ∈ S, P^(v P) := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (by
      intro P hP Q hQ diff
      have cp := Ideal.isCoprime_iff_sup_eq.mpr ((orders P hP).2.1.coprime_of_ne (orders Q hQ).2.1 diff)
      exact cp.pow_left.pow_right)]
    exact le_iInf (fun P ↦ le_iInf (fun hP ↦ (orders P hP).2.2))
  have pos : 0 < I.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nonzero)
  have le : ∏ P ∈ S, P.absNorm^(v P) ≤ I.absNorm := by
    simpa only [map_prod,map_pow] using Nat.le_of_dvd pos (Ideal.absNorm_dvd_absNorm_of_le incl)
  have pp (P) (hP : P ∈ S) : 0 < (P.absNorm:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (orders P hP).1)
  have logs := Real.log_le_log (Finset.prod_pos (fun P hP ↦ pow_pos (pp P hP) (v P)))
    (show (∏ P ∈ S, (P.absNorm:ℝ)^(v P)) ≤ I.absNorm by exact_mod_cast le)
  rw [Real.log_prod (fun P hP ↦ pow_ne_zero _ (pp P hP).ne')] at logs
  simpa only [Real.log_pow] using logs

/-- At a single degree within the claimed covering budget, the finite sum
of forced prime orders has to beat the uniform archimedean comparison. -/
def projectiveLocalPrimeComparison : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (e δ : ℕ), 1 ≤ e → 2 ≤ δ →
    ∀ E ≥ (1:ℝ), ∀ D ≥ (1:ℝ), ∀ A ≥ (1:ℝ), ∀ L ≥ (0:ℝ), ∃ C : ℝ,
    ∀ (Q : Poly (𝓞 K) (e+2)) (T : ℝ), let F := MvPolynomial.map (algebraMap (𝓞 K) K) Q
      Q.IsHomogeneous δ → Irreducible (geometric F) → 2 ≤ T → largeCoefficients F (T^E) →
      ((affineCoefficientIdeal Q).absNorm:ℝ) ≤ D →
      ∃ t ≥ δ, (t+1:ℕ) ≤ C*projectiveCoverCost e δ T (coeffHeight F) ∧
        let n := e+1
        let s := (t-δ+n).choose n
        let m := (t+n).choose n-s
        ∀ rows : ProjectiveCoverFrame F T A m,
          let I := rowMinorIdeal (projectiveChartEvaluation rows.x t)
          I ≠ ⊥ → ∃ (S : Finset (Ideal (𝓞 K))) (v : Ideal (𝓞 K) → ℕ),
            (∀ P ∈ S, P ≠ ⊥ ∧ P.IsMaximal ∧ I ≤ P^(v P)) ∧
            ((t:ℝ)*m)*Real.log T - s*Real.log (coeffHeight F) + L*((t:ℝ)*m+s) <
              ∑ P ∈ S, (v P:ℝ)*Real.log P.absNorm

theorem projectiveCover_of_localPrimeComparison (lower : projectiveLocalPrimeComparison) :
    Claim.globalProjectiveCover := by
  apply projectiveCover_of_lowerComparison
  intro K _ _ e δ he hδ E hE D hD A hA L hL
  obtain ⟨C,localOrders⟩ := lower K e δ he hδ E hE D hD A hA L hL
  refine ⟨C,?_⟩
  intro Q T F hom irr big size content
  obtain ⟨t,ht,cost,all⟩ := localOrders Q T hom irr big size content
  refine ⟨t,ht,cost,?_⟩
  intro n s m rows I nonzero
  obtain ⟨S,v,localP,num⟩ := all rows nonzero
  exact num.trans_le (projectiveMinor_primeOrderSum I nonzero S v localP)

end DimensionGrowth
