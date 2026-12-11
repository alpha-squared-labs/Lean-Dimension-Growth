/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.SpecializationIntegers
public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.SpecializationArchimedean
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights

/-! The ideal norm product and the archimedean factors in the relative
height of a specialization. -/

public noncomputable section
open NumberField Module
namespace DimensionGrowth

theorem specializations_norm_product (K : Type) [Field K] [NumberField K] (T : Finset ℤ) (d : ℕ) :
    ∃ D ≥ (1:ℝ), ∀ m (g u : Fin m → Polynomial (𝓞 K)) (r : 𝓞 K), r ≠ 0 →
      (∀ i, (g i).natDegree ≤ d) → (∑ i, u i * g i) = Polynomial.C r →
      polynomialArray g d ≠ 0 → ∀ s ⊆ T, d ≤ s.card →
        (∏ t ∈ s, ((polynomialValueContent g t).absNorm : ℝ)) ≤
          ((Ideal.span {r}).absNorm : ℝ)^d * (D * (polynomialTupleContent g d).absNorm)^(s.card-d) := by
  obtain ⟨den,nz,bound⟩ := integralSpecializations_content_product T d
  let D := Ideal.span {(den : 𝓞 K)}
  have dpos : 0 < D.absNorm := Nat.pos_of_ne_zero fun z ↦ nz (by
    simpa using Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp z))
  refine ⟨D.absNorm,by exact_mod_cast dpos,?_⟩
  intro m g u r nr dg id arr s sub size
  let I := polynomialTupleContent g d
  let J := Ideal.span {r}
  have ipos : 0 < I.absNorm := Nat.pos_of_ne_zero fun z ↦ arr (funext fun j ↦ by
    have member : polynomialArray g d j ∈ I := Ideal.subset_span (Set.mem_range_self j)
    simpa [Ideal.absNorm_eq_zero_iff.mp z] using member)
  have jpos : 0 < J.absNorm := Nat.pos_of_ne_zero fun z ↦ nr
    (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp z))
  have norm := Ideal.absNorm_dvd_absNorm_of_le (bound (𝓞 K) m g u r dg id s sub size)
  change (∏ t ∈ s, polynomialValueContent g t).absNorm ∣ (J^d*(D*I)^(s.card-d)).absNorm at norm
  simp only [map_prod,map_mul,map_pow] at norm
  exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos jpos) (Nat.pow_pos (Nat.mul_pos dpos ipos))) norm

theorem smallNorm_of_product {α : Type*} (s : Finset α) (d A : ℕ)
    {H E D I r ξ : ℝ} (hh : 1 ≤ H) (he : 1 ≤ E) (hd : 1 ≤ D) (hi : 1 ≤ I)
    (nr : 0 ≤ r) (hr : r ≤ E*H^A) (size : 0 < s.card) (exp : (A*d:ℕ) ≤ ξ*s.card)
    (val : α → ℝ) (product : (∏ t ∈ s, val t) ≤ r^d*(D*I)^(s.card-d)) :
    ∃ t ∈ s, val t ≤ (E^d*D^s.card)*I*H^ξ := by
  let n := s.card
  let C := E^d * D^n
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_pow₀ he) (one_le_pow₀ hd)
  have pos := (zero_lt_one.trans_le hh)
  have powH : H^(A*d) ≤ (H^ξ)^n := by
    rw [← Real.rpow_mul_natCast pos.le,← Real.rpow_natCast H (A*d)]
    exact Real.rpow_le_rpow_of_exponent_le hh exp
  have le : (∏ t ∈ s, val t) ≤ (C*I*H^ξ)^n := calc
    _ ≤ r^d * (D*I)^(s.card-d) := product
    _ ≤ (E*H^A)^d * (D*I)^n := mul_le_mul (pow_le_pow_left₀ nr hr _)
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hd hi) (Nat.sub_le ..))
      (pow_nonneg (mul_nonneg (zero_le_one.trans hd) (zero_le_one.trans hi)) _)
      (pow_nonneg (mul_nonneg (zero_le_one.trans he) (pow_nonneg pos.le _)) _)
    _ = (C*I^n)*H^(A*d) := by dsimp [C]; rw [pow_mul]; ring
    _ ≤ (C^n*I^n)*(H^ξ)^n := by
      gcongr
      simpa only [pow_one] using pow_le_pow_right₀ hc (show 1 ≤ n from size)
    _ = _ := by simp only [mul_pow]
  by_contra! bad
  have strict := Finset.prod_lt_prod_of_nonempty₀ (f := fun _ : α ↦ C*I*H^ξ)
    (fun _ _ ↦ mul_pos (mul_pos (zero_lt_one.trans_le hc) (zero_lt_one.trans_le hi)) (Real.rpow_pos_of_pos pos _))
    bad (Finset.card_pos.mp size)
  exact (by simpa only [Finset.prod_const] using strict : (C*I*H^ξ)^n < _).not_ge le

theorem specialization_height_comparison {K : Type} [Field K] [NumberField K] {m d : ℕ} [NeZero m]
    (G : Fin m → Polynomial (𝓞 K)) (t : ℤ) (g : Fin m → Polynomial K)
    (lift : ∀ j, (G j).map (algebraMap (𝓞 K) K) = g j)
    (nx : polynomialArray G d ≠ 0) (ny : (fun j ↦ (G j).eval (t : 𝓞 K)) ≠ 0)
    {C : ℝ} (large : ∀ v : InfinitePlace K, polynomialCoeffMax v g d ≤ C * polynomialValueMax v g t) :
    Height.mulHeight (polynomialArray g d) * (polynomialTupleContent G d).absNorm ≤ C^finrank ℚ K *
      (Height.mulHeight (fun j ↦ (g j).eval (t:K)) * (polynomialValueContent G t).absNorm) := by
  let x := polynomialArray G d
  let y (j : Fin m) := (G j).eval (t : 𝓞 K)
  have coeff (j : Fin m × Fin (d+1)) : (x j : K) = polynomialArray g d j := by
    change algebraMap (𝓞 K) K ((G j.1).coeff j.2) = (g j.1).coeff j.2
    rw [← Polynomial.coeff_map, lift]
  have value (j) : (y j : K) = (g j).eval (t:K) := by
    rw [← lift,Polynomial.eval_map]
    change algebraMap (𝓞 K) K ((G j).eval (t : 𝓞 K)) = _
    rw [← Polynomial.eval₂_at_apply]
    simp
  have atX := integralTupleHeight x nx
  have atY := integralTupleHeight y ny
  simp_rw [coeff] at atX
  simp_rw [value] at atY
  rw [show polynomialTupleContent G d = Ideal.span (Set.range x) from rfl,
    show polynomialValueContent G t = Ideal.span (Set.range y) from rfl,atX,atY]
  calc
    _ ≤ ∏ v : InfinitePlace K, (C * polynomialValueMax v g t)^v.mult := Finset.prod_le_prod₀
      (fun _ _ ↦ pow_nonneg (Real.iSup_nonneg_of_nonnegHomClass ..) _)
      (fun v _ ↦ pow_le_pow_left₀ (Real.iSup_nonneg_of_nonnegHomClass ..) (large v) _)
    _ = _ := by simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,InfinitePlace.sum_mult_eq,
      polynomialValueMax]

end DimensionGrowth
