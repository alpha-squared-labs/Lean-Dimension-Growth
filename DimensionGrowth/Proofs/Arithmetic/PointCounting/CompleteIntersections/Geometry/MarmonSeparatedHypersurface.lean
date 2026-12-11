/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonLowDegreeCount
public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.UnivariatePolynomialWeil

/-! Marmon's hypersurface count by one-variable Weil bounds when an affine
change over the summation field separates the entire polynomial. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Marmon
variable {k : Type} [Field k] {n b : ℕ}

/-- An affine coordinate system over the original field splits the
polynomial, including its lower terms, into polynomials of its degree. -/
def AffinelySeparated (F : Poly k n) : Prop :=
  ∃ (e : Vec k n ≃ᵃ[k] Vec k n) (w : k) (f : Fin n → Polynomial k),
    (∀ i, (f i).natDegree = F.totalDegree) ∧ ∀ x, eval (e x) F = w + ∑ i, (f i).eval (x i)

variable [Fintype k] (F : Poly k n)

/-- In degree prime to the characteristic the affine discrepancy has
coefficient at most `(deg F - 1)^n` over every finite field. -/
theorem separatedHypersurface_count (hn : 0 < n) (split : AffinelySeparated F) (tame : (F.totalDegree : k) ≠ 0) :
    |(({x | eval x F = 0} : Set _).ncard : ℝ) - residueSize k^(n-1)| ≤
      ((F.totalDegree-1 : ℕ) : ℝ)^n * residueSize k^((n : ℝ)/2) := by
  obtain ⟨e,w,f,degrees,values⟩ := split
  exact count_of_phase_bound hn _ _ (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) fun ψ nt ↦
      affinelySeparatedPolynomial_phase_bound ψ nt F tame e w f degrees values

/-- Uniform affine count for every prime field, including primes dividing
the degree. It gives the original hypersurface exponent for all `s ≥ -1`. -/
theorem separatedHypersurface_count_prime (hn : 0 < n) (prime : Fintype.card k = ringChar k)
    (pos : 0 < F.totalDegree) (degree : F.totalDegree ≤ b) (split : AffinelySeparated F) :
    |(({x | eval x F = 0} : Set _).ncard : ℝ) - residueSize k^(n-1)| ≤
      (b : ℝ)^n * residueSize k^((n : ℝ)/2) := by
  let q := residueSize k
  have hq : 1 ≤ q := by
    dsimp only [q,residueSize]
    exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := k))
  by_cases tame : (F.totalDegree : k) ≠ 0
  · have h : ((F.totalDegree-1 : ℕ) : ℝ) ≤ b := by exact_mod_cast (Nat.sub_le _ _).trans degree
    exact (separatedHypersurface_count F hn split tame).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · have dvd := (CharP.cast_eq_zero_iff k (ringChar k) _).mp (not_ne_iff.mp tame)
    have small : q ≤ b := by
      dsimp only [q,residueSize]
      exact_mod_cast prime.le.trans ((Nat.le_of_dvd pos dvd).trans degree)
    have count : ({x : Vec k n | eval x F = 0} : Set _).ncard ≤ (Fintype.card k)^n := by
      simpa [Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ {x : Vec k n | eval x F = 0})
    have upper : (({x : Vec k n | eval x F = 0} : Set _).ncard : ℝ) ≤ q^n := by
      dsimp only [q,residueSize]
      exact_mod_cast count
    have main := pow_le_pow_right₀ hq (Nat.sub_le n 1)
    have error : |(({x | eval x F = 0} : Set _).ncard : ℝ) - q^(n-1)| ≤ q^n := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) ({x : Vec k n | eval x F = 0} : Set _).ncard,
        pow_nonneg (zero_le_one.trans hq) (n-1)]
    exact error.trans ((pow_le_pow_left₀ (zero_le_one.trans hq) small n).trans
      (le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg _) _) (Real.one_le_rpow hq (by positivity))))

/-- The smooth projective hypersurface exponent for every separated homogeneous
equation over a prime field. The coefficient depends only on `n,b`. -/
theorem projectiveSeparatedHypersurface_count (hn : 0 < n) (prime : Fintype.card k = ringChar k)
    (fs : Fin 1 → Poly k n) {d : ℕ} (pos : 0 < d) (degree : d ≤ b) (hom : ∀ i, (fs i).IsHomogeneous d)
    (nz : fs 0 ≠ 0) (split : AffinelySeparated (fs 0)) :
    |((projectiveLocus fs).ncard : ℝ) - ∑ j ∈ Finset.range (n-1), residueSize k^j| ≤
      (2 * (b : ℝ)^n) * residueSize k^(((n : ℝ)-2)/2) := by
  have deg := (hom 0).totalDegree nz
  have count := separatedHypersurface_count_prime (fs 0) hn prime (deg ▸ pos) (deg ▸ degree) split
  rw [mul_assoc]
  apply projectiveHypersurface_count_of_cone fs pos hom (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rwa [show (n : ℝ)/2 = ((n : ℝ)-2)/2 + 1 by ring,
    Real.rpow_add (show 0 < residueSize k from Nat.cast_pos.mpr Fintype.card_pos), Real.rpow_one, ← mul_assoc] at count

end DimensionGrowth.Marmon
