/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalitySignedProgressionTrace

/-! Descent from a splitting progression when every eigenvalue above the
target radius occurs with the same cohomological sign. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality

/-- Equal powers can identify distinct roots. If every root above the
target radius has the same nonzero coefficient, the sum on each such
power fibre is a positive multiplicity times that coefficient. -/
theorem rootRadius_of_singleSignSplitGrowth {I : Type*} [Fintype I]
    (a c : I → ℂ) {R C : ℝ} (hp : 0 < R) (hc : 0 ≤ C)
    (m : ℕ) (hm : 0 < m) (N : ℕ) (s : ℂ) (hs : s ≠ 0)
    (single : ∀ i, R < ‖a i‖ → c i = s)
    (growth : ∀ r ≥ N, ‖∑ i, c i * a i ^ (m*r)‖ ≤ C * R ^ (m*r)) :
    ∀ i, ‖a i‖ ≤ R := by
  classical
  let z i := a i ^ m
  have powers (r : ℕ) (hr : N ≤ r) : ‖∑ i, c i * z i ^ r‖ ≤ C * (R^m)^r := by
    simpa only [z,pow_mul] using growth r hr
  intro j
  by_contra! large
  have larger : R^m < ‖z j‖ :=
    (pow_lt_pow_left₀ large hp.le hm.ne').trans_eq (norm_pow (a j) m).symm
  let J := Finset.univ.filter fun i ↦ z i = z j
  have mem : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have vanish := highPowerCoefficient_cancel z c (pow_pos hp m) hc N powers (z j) larger
  change ∑ i ∈ J, c i = 0 at vanish
  have equal : (∑ i ∈ J, c i) = ∑ _i ∈ J, s := by
    apply Finset.sum_congr rfl
    intro i hi
    apply single
    have same : z i = z j := (Finset.mem_filter.mp hi).2
    have above : R^m < ‖a i‖^m := by simpa only [←norm_pow,show a i^m=z j from same] using larger
    exact lt_of_not_ge fun h ↦ above.not_ge (pow_le_pow_left₀ (norm_nonneg _) h m)
  have nonzero : (J.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨j,mem⟩).ne'
  rw [equal,Finset.sum_const,nsmul_eq_mul] at vanish
  exact mul_ne_zero nonzero hs vanish

end DimensionGrowth.EndpointOrthogonality
