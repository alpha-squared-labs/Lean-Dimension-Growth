/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Multiplicity

/-! Congruences in one column of a short section frame (the short-section counts for cubic
fivefolds and sixfolds). Dividing by a monic linear polynomial at one actual solution bounds the
number of residue classes at the required depth, including at ramified primes. -/

public noncomputable section
open Polynomial NumberField
namespace DimensionGrowth

private theorem primePower_cancel_depth {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) [P.IsPrime] (hP : P ≠ ⊥) {x y : R} {s t : ℕ}
    (outside : x ∉ P^(s+1)) (product : x*y ∈ P^(s+t)) : y ∈ P^t := by
  rw [← Ideal.dvd_span_singleton, pow_dvd_iff_le_emultiplicity] at outside product ⊢
  rw [← Ideal.span_singleton_mul_span_singleton,
    emultiplicity_mul (Ideal.prime_of_isPrime hP inferInstance), Nat.cast_add] at product
  have small : emultiplicity P (Ideal.span {x}) ≤ s := by
    apply ENat.lt_natCast_add_one_iff.mp
    simpa only [Nat.cast_add, Nat.cast_one] using lt_of_not_ge outside
  by_contra! hy
  exact product.not_gt ((add_le_add small le_rfl).trans_lt
    ((ENat.add_lt_add_iff_left (ENat.natCast_ne_top s)).mpr hy))

/-- If the leading coefficient has order at most a, values of order at
least a + d*s + 1 occupy at most d classes modulo P^(s+1).
The centres and the proof both stay in the original Dedekind domain. -/
theorem primePower_polynomial_root_cover {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : Ideal R) [P.IsPrime] (hP : P ≠ ⊥) (a s : ℕ) (f : Polynomial R)
    (leading : f.leadingCoeff ∉ P^(a+1)) :
    ∃ centres : Finset R, centres.card ≤ f.natDegree ∧ ∀ x,
      f.eval x ∈ P^(a+f.natDegree*s+1) → ∃ y ∈ centres, x-y ∈ P^(s+1) := by
  classical
  generalize deg : f.natDegree = d
  induction d generalizing f with
  | zero =>
    refine ⟨∅, by simp, fun x hx ↦ ?_⟩
    have eq := Polynomial.eq_C_of_natDegree_eq_zero deg
    have val : f.eval x = f.leadingCoeff := by
      rw [Polynomial.leadingCoeff, deg, congrArg (Polynomial.eval x) eq, Polynomial.eval_C]
    exact (leading (by simpa only [val, zero_mul, add_zero] using hx)).elim
  | succ d ih =>
    by_cases has : ∃ x, f.eval x ∈ P^(a+(d+1)*s+1)
    · obtain ⟨y, hy⟩ := has
      let g := f /ₘ (X - C y)
      have degpos : f.degree ≠ 0 := fun h ↦ by
        have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h.le
        omega
      have gd : g.natDegree = d := by
        simp [g, Polynomial.natDegree_divByMonic _ (monic_X_sub_C y), deg]
      have gl : g.leadingCoeff ∉ P^(a+1) := by
        rwa [show g.leadingCoeff = f.leadingCoeff from f.leadingCoeff_divByMonic_X_sub_C degpos y]
      obtain ⟨S, size, cover⟩ := ih g gl gd
      refine ⟨insert y S, (Finset.card_insert_le ..).trans (by omega), fun x hx ↦ ?_⟩
      by_cases near : x-y ∈ P^(s+1)
      · exact ⟨y, Finset.mem_insert_self .., near⟩
      · have id := congrArg (Polynomial.eval x) (f.modByMonic_add_div (X-C y))
        rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at id
        have prod : (x-y)*g.eval x ∈ P^(s+(a+d*s+1)) := by
          rw [show s+(a+d*s+1) = a+(d+1)*s+1 by ring,
            show (x-y)*g.eval x = f.eval x - f.eval y from eq_sub_of_add_eq' id]
          exact (P^_).sub_mem hx hy
        obtain ⟨z, hz, hit⟩ := cover x (primePower_cancel_depth P hP near prod)
        exact ⟨z, Finset.mem_insert_of_mem hz, hit⟩
    · exact ⟨∅, by simp, fun x hx ↦ (has ⟨x,hx⟩).elim⟩

/-- The actual integral coordinate count in a relative box. The depth
`k` may be chosen as the ceiling of (e-a)/d when e>a. -/
theorem primePower_polynomial_box (K : Type) [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP : P ≠ ⊥) (f : Polynomial (𝓞 K))
    {a k e : ℕ} (leading : f.leadingCoeff ∉ P^(a+1)) (hk : 0 < k)
    (depth : a+f.natDegree*(k-1) < e) (L : ℝ) (hL : 0 ≤ L) :
    CardBound {x : 𝓞 K | integralWidth (x:K) L ∧ f.eval x ∈ P^e}
      (f.natDegree * (3^(Module.finrank ℚ K) * max 1 (L / (P.absNorm:ℝ)^k))) := by
  classical
  obtain ⟨S,size,cover⟩ := primePower_polynomial_root_cover P hP a (k-1) f leading
  have bound := cardBound_of_finite_cover {x : 𝓞 K | integralWidth (x:K) L ∧ f.eval x ∈ P^e}
    (fun y : S ↦ {x : 𝓞 K | x-y.val ∈ P^k ∧ integralWidth (x:K) L}) (by
      intro x hx
      obtain ⟨y,hy,hit⟩ := cover x (Ideal.pow_le_pow_right depth hx.2)
      exact ⟨⟨y,hy⟩, by simpa only [Nat.sub_add_cancel hk] using hit, hx.1⟩)
    (fun y ↦ idealCosetWidth_card (P^k) (pow_ne_zero k hP) y.val L hL)
  simp only [Fintype.card_coe, map_pow, Nat.cast_pow] at bound
  exact bound.weaken (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (by positivity))

end DimensionGrowth
