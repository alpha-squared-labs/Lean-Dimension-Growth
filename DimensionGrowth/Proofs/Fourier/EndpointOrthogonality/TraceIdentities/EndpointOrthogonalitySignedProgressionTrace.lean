/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.FinitePowerSumRadius

/-! Recover the first signed Frobenius trace from the exponential growth
on a residue class of powers containing the first power. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
variable {I : Type*} [Fintype I]

private theorem filteredCoefficientBound (a c : I → ℂ) {C R : ℝ} (hp : 0<R) (hc : 0≤C) (N : ℕ)
    (bound : ∀ n ≥ N, ‖∑ i, c i*a i^n‖≤C*R^n) (S : Finset ℂ) :
    ∃ D ≥ (0:ℝ), ∀ n ≥ N, ‖∑ i, c i*(∏ x∈S,(a i-x))*a i^n‖≤D*R^n := by
  induction S using Finset.induction_on with
  | empty => exact ⟨C,hc,by simpa only [Finset.prod_empty,mul_one] using bound⟩
  | insert b S hb ih =>
    obtain ⟨D,hd,old⟩ := ih
    refine ⟨D*(R+‖b‖),by positivity,fun n hn ↦ ?_⟩
    let w i := c i * ∏ x∈S,(a i-x)
    have eq : (∑ i, c i*(∏ x∈insert b S,(a i-x))*a i^n) = (∑ i,w i*a i^(n+1))-b*∑ i,w i*a i^n := by
      simp only [Finset.prod_insert hb,Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [w]
      ring
    rw [eq]
    apply (norm_sub_le ..).trans
    rw [norm_mul]
    exact (add_le_add (old _ (by omega)) (mul_le_mul_of_nonneg_left (old n hn) (norm_nonneg _))).trans_eq (by ring)

/-- A weighted exponential sum with eventual growth R forces the
sum of the coefficients at each base of larger modulus to vanish. -/
theorem highPowerCoefficient_cancel (a c : I → ℂ) {C R : ℝ} (hp : 0<R) (hc : 0≤C) (N : ℕ)
    (bound : ∀ n ≥ N, ‖∑ i, c i*a i^n‖≤C*R^n) (α : ℂ) (large : R<‖α‖) :
    ∑ i ∈ Finset.univ.filter (fun j ↦ a j=α), c i = 0 := by
  classical
  let S := (Finset.univ.image a).erase α
  let J := Finset.univ.filter fun j ↦ a j=α
  let p := ∏ b∈S,(α-b)
  have nz : p≠0 := Finset.prod_ne_zero_iff.mpr fun b hb ↦ sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm
  by_contra bad
  let A := (∑ i∈J,c i)*p
  have coeff : 0<‖A‖ := norm_pos_iff.mpr (mul_ne_zero bad nz)
  obtain ⟨D,hd,bound'⟩ := filteredCoefficientBound a c hp hc N bound S
  have estimate (n : ℕ) (hn : N≤n) : ‖A‖*‖α‖^n≤D*R^n := by
    have eq : (∑ j,c j*(∏ b∈S,(a j-b))*a j^n) = A*α^n := by
      calc
        _ = ∑ j, if a j=α then c j*p*α^n else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases same : a j=α
          · rw [same,ite_eq_left rfl]
          · have hit : a j∈S := Finset.mem_erase.mpr ⟨same,Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
            rw [ite_eq_right same,Finset.prod_eq_zero hit (sub_self _),mul_zero,zero_mul]
        _ = _ := by rw [←Finset.sum_filter,←Finset.sum_mul,←Finset.sum_mul]
    simpa only [eq,norm_mul,norm_pow] using bound' n hn
  have gt : 1<‖α‖/R := (one_lt_div hp).mpr large
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (D/‖A‖) gt
  have exceed := hm.trans_le (pow_le_pow_right₀ gt.le (Nat.le_add_right m N))
  have cap : (‖α‖/R)^(m+N)≤D/‖A‖ := by
    rw [div_pow,div_le_div_iff₀ (pow_pos hp _) coeff]
    simpa only [mul_comm] using estimate (m+N) (Nat.le_add_left N m)
  exact exceed.not_ge cap

/-- Bounds with arbitrary prefactors on sufficiently large powers
congruent to 1 modulo m give a uniform first-trace bound. Coincident
m-th powers may cancel across cohomological degrees. -/
theorem firstTrace_of_progressionGrowth (a ε : I → ℂ) (sign : ∀ i, ‖ε i‖≤1)
    {C R : ℝ} (hp : 0<R) (hc : 0≤C) (m : ℕ) (hm : 0<m) (N : ℕ)
    (bound : ∀ n ≥ N, ‖∑ i, ε i*a i^(m*n+1)‖≤C*R^(m*n+1)) :
    ‖∑ i, ε i*a i‖≤(Fintype.card I : ℝ)*R := by
  classical
  let z i := a i^m
  let c i := ε i*a i
  have est (n : ℕ) (hn : N≤n) : ‖∑ i, c i*z i^n‖≤(C*R)*(R^m)^n := by
    simpa only [c,z,pow_add,pow_one,pow_mul,←mul_assoc,mul_right_comm] using bound n hn
  let big := Finset.univ.filter fun i ↦ R<‖a i‖
  have high : ∑ i∈big,c i=0 := by
    let V := big.image z
    rw [←Finset.sum_fiberwise_of_maps_to (t:=V) (g:=z) (fun _ hi ↦ Finset.mem_image_of_mem z hi)]
    apply Finset.sum_eq_zero
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    have larger : R^m<‖z j‖ := by
      rw [show ‖z j‖=‖a j‖^m from norm_pow ..]
      exact pow_lt_pow_left₀ (Finset.mem_filter.mp hj).2 hp.le hm.ne'
    have eq : big.filter (fun i ↦ z i=z j) = Finset.univ.filter (fun i ↦ z i=z j) := by
      ext i
      simp only [big,Finset.mem_filter,Finset.mem_univ,true_and,and_iff_right_iff_imp]
      intro same
      have ne : R^m<‖a i‖^m := by simpa only [←norm_pow,show a i^m=z j from same] using larger
      exact lt_of_not_ge (fun h ↦ ne.not_ge (pow_le_pow_left₀ (norm_nonneg _) h _))
    rw [eq]
    exact highPowerCoefficient_cancel z c (pow_pos hp m) (mul_nonneg hc hp.le) N est _ larger
  have total := Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (fun i ↦ R<‖a i‖) c
  change (∑ i∈big,c i)+_=_ at total
  rw [high,zero_add] at total
  rw [show (∑ i, ε i*a i)=∑ i,c i from rfl,←total]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (g:=fun _ ↦ R) (fun i hi ↦ ?_)).trans
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) hp.le
  · dsimp only [c]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sign i)).trans (not_lt.mp (Finset.mem_filter.mp hi).2)

end DimensionGrowth.EndpointOrthogonality
