/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySplitPowerTraceCriterion

/-! Descent detects distinct eigenvalues of opposite cohomological signs
in one fibre of the splitting power map. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality

/-- On a power fibre containing two distinct large eigenvalues, if
coefficients at different eigenvalues always agree, every coefficient on
the fibre is the same. Multiplicity then rules out this entire fibre. -/
theorem allTraces_of_noOppositeSplitCollision {I : Type*} [Fintype I]
    (a c : I → ℂ) (unit : ∀ i, ‖c i‖ ≤ 1) (nz : ∀ i, c i ≠ 0)
    {C R : ℝ} (hp : 0 < R) (hc : 0 ≤ C) (m : ℕ) (hm : 0 < m) (N : ℕ)
    (agree : ∀ i j, R < ‖a i‖ → a i^m = a j^m → a i ≠ a j → c i = c j)
    (growth : ∀ r ≥ N, ‖∑ i, c i*a i^(m*r)‖ ≤ C*R^(m*r)) (d : ℕ) :
    ‖∑ i, c i*a i^d‖ ≤ (Fintype.card I : ℝ)*R^d := by
  classical
  apply allTraces_of_splitPowerGrowth a c unit hp hc m hm N _ growth
  intro i j large power
  by_contra diff
  let z t := a t^m
  let T := Finset.univ.filter fun t ↦ z t = z i
  have larger : R^m < ‖z i‖ :=
    (pow_lt_pow_left₀ large hp.le hm.ne').trans_eq (norm_pow (a i) m).symm
  have estimate (r : ℕ) (hr : N ≤ r) : ‖∑ t, c t*z t^r‖ ≤ C*(R^m)^r := by
    simpa only [z,pow_mul] using growth r hr
  have total := highPowerCoefficient_cancel z c (pow_pos hp m) hc N estimate (z i) larger
  change ∑ t ∈ T, c t = 0 at total
  have cj := agree i j large power diff
  have same (t : I) (ht : t ∈ T) : c t = c i := by
    have zin : z t = z i := (Finset.mem_filter.mp ht).2
    by_cases equal : a t = a i
    · exact (agree t j (equal.symm ▸ large) (zin.trans power) (equal ▸ diff)).trans cj.symm
    · exact (agree i t large zin.symm (Ne.symm equal)).symm
  have live : 0 < T.card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  rw [Finset.sum_congr rfl same,Finset.sum_const,nsmul_eq_mul] at total
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr live.ne') (nz i)) total

end DimensionGrowth.EndpointOrthogonality
