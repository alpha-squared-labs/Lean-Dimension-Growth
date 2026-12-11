/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalitySignedProgressionTrace

/-! Descent from multiples of a splitting degree when taking that power
does not identify distinct Frobenius eigenvalues above the target radius. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality

/-- When distinct eigenvalues above R remain distinct after taking the
m-th power, growth on large multiples of m suffices. Repeated eigenvalues
and cancellation between degrees at the same eigenvalue are allowed. -/
theorem allTraces_of_splitPowerGrowth {I : Type*} [Fintype I] (a ε : I → ℂ) (sign : ∀ i, ‖ε i‖ ≤ 1)
    {C R : ℝ} (hp : 0 < R) (hc : 0 ≤ C) (m : ℕ) (hm : 0 < m) (N : ℕ)
    (sep : ∀ i j, R<‖a i‖ → a i^m=a j^m → a i=a j)
    (bound : ∀ n ≥ N, ‖∑ i, ε i*a i^(m*n)‖≤C*R^(m*n)) (d : ℕ) :
    ‖∑ i, ε i*a i^d‖ ≤ (Fintype.card I : ℝ)*R^d := by
  classical
  let z i := a i^m
  have growth (n : ℕ) (hn : N≤n) : ‖∑ i, ε i*z i^n‖ ≤ C*(R^m)^n := by
    simpa only [z,pow_mul] using bound n hn
  let big := Finset.univ.filter fun i ↦ R<‖a i‖
  let c i := ε i*a i^d
  have high : ∑ i∈big,c i=0 := by
    let V := big.image a
    rw [←Finset.sum_fiberwise_of_maps_to (t:=V) (g:=a) (fun _ hi ↦ Finset.mem_image_of_mem a hi)]
    apply Finset.sum_eq_zero
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    have larger : R<‖a j‖ := (Finset.mem_filter.mp hj).2
    have lp : R^m<‖z j‖ := (pow_lt_pow_left₀ larger hp.le hm.ne').trans_eq (norm_pow (a j) m).symm
    have eq : big.filter (fun i ↦ a i=a j) = Finset.univ.filter (fun i ↦ z i=z j) := by
      ext i
      simp only [big,Finset.mem_filter,Finset.mem_univ,true_and]
      refine ⟨fun h ↦ congrArg (·^m) h.2,fun h ↦ ?_⟩
      have eq := (sep j i larger h.symm).symm
      exact ⟨eq ▸ larger,eq⟩
    calc
      _ = ∑ i ∈ big.filter (fun i ↦ a i=a j), ε i*a j^d := by
        apply Finset.sum_congr rfl
        intro i hi
        exact congrArg (fun x ↦ ε i*x^d) (Finset.mem_filter.mp hi).2
      _ = _ := by
        rw [eq,←Finset.sum_mul,highPowerCoefficient_cancel z ε (pow_pos hp m) hc N growth _ lp,zero_mul]
  have total := Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (fun i ↦ R<‖a i‖) c
  change (∑ i∈big,c i)+_=_ at total
  rw [high,zero_add] at total
  rw [show (∑ i, ε i*a i^d)=∑ i,c i from rfl,←total]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (g:=fun _ ↦ R^d) (fun i hi ↦ ?_)).trans
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (pow_nonneg hp.le _)
  · dsimp only [c]
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (sign i)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp (Finset.mem_filter.mp hi).2) _)

end DimensionGrowth.EndpointOrthogonality
