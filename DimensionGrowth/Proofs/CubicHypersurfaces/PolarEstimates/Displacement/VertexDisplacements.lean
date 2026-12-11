/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Lattices
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.Grid
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeAnnuli

/-! Original displacements whose reduction belongs to the vertex (the two-prime differencing estimate). -/

public noncomputable section
open NumberField MvPolynomial
open scoped Classical

namespace DimensionGrowth

/-- Rank-nullity for the map taking a displacement to its directional derivative. -/
theorem vertex_kernel_rank {k : Type*} [Field k] {n : ℕ} (F : Poly k n) :
    let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
    vertex F = (LinearMap.ker D : Set _) ∧
      effective F + Module.finrank k (LinearMap.ker D) = n := by
  intro D
  refine ⟨rfl, ?_⟩
  have hr : LinearMap.range D = Submodule.span k (Set.range (fun i ↦ pderiv i F)) :=
    Fintype.range_linearCombination k _
  rw [effective, ← hr]
  simpa only [Module.finrank_pi, Fintype.card_fin] using D.finrank_range_add_finrank_ker

/-- Translation does not increase the absolute autocorrelation of a real
finite weight beyond its diagonal, with no assumption about its sign. -/
theorem correlation_le_diagonal {V : Type*} [AddCommGroup V] (f : V →₀ ℝ) (h : V) :
    |∑ x ∈ f.support, f (x+h)*f x| ≤ ∑ x ∈ f.support, (f x)^2 := by
  let S := f.support
  let T := S.image (fun x ↦ x+h)
  have ht : (∑ x ∈ S, (f (x+h))^2) ≤ ∑ x ∈ S, (f x)^2 := calc
    _ = ∑ x ∈ T, (f x)^2 := (Finset.sum_image (f := fun x ↦ (f x)^2)
      (fun _ _ _ _ heq ↦ add_right_cancel heq)).symm
    _ ≤ ∑ x ∈ T ∪ S, (f x)^2 := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun _ _ _ ↦ sq_nonneg _)
    _ = _ := (Finset.sum_subset Finset.subset_union_right (fun x _ hx ↦ by
      simp [Finsupp.notMem_support_iff.mp (show x ∉ f.support from hx)])).symm
  have hpos := Finset.sum_nonneg (s := S) (fun x _ ↦ sq_nonneg (f x))
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hpos
  rw [sq_abs, pow_two (∑ x ∈ f.support, (f x)^2)]
  exact (Finset.sum_mul_sq_le_sq_mul_sq S (fun x ↦ f (x+h)) f).trans
    (mul_le_mul_of_nonneg_right ht hpos)

/-- Vertex count and its contribution, independently of the general
constructible-set grid estimate. The diagonal mass is kept explicit. -/
theorem vertexDisplacement_budget : Claim.vertexDisplacementBudget := by
  intro K _ _ n M hM
  let d := Module.finrank ℚ K
  let A := 3^d*M
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hM
  refine ⟨A^n, one_le_pow₀ hA, ?_⟩
  intro P Q _ hP hPQ B L hB hL hPL hN
  let := Ideal.Quotient.field Q
  intro D F f hD V C₀
  let red (h : Vec (𝓞 K) n) := fun i ↦ Ideal.Quotient.mk Q (h i)
  let W := LinearMap.ker (Fintype.linearCombination (𝓞 K ⧸ Q) (fun i ↦ pderiv i F))
  have hr := (vertex_kernel_rank F).2
  have he : Module.finrank (𝓞 K ⧸ Q) W = n-effective F := by
    change effective F + Module.finrank (𝓞 K ⧸ Q) W = n at hr
    omega
  have hBl := zero_le_one.trans hB
  have hT := mul_nonneg (zero_le_one.trans hM) hBl
  have hq : 0 < (P.absNorm:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hP))
  have pack : CardBound {x : 𝓞 K | x ∈ P ∧ integralWidth (x:K) (M*B)} (A*L) := by
    obtain ⟨hf, hc⟩ := idealCosetWidth_card P hP 0 (M*B) hT
    simp only [sub_zero] at hf hc
    have hdiv : M*B/(P.absNorm:ℝ) ≤ M*L := (div_le_iff₀ hq).mpr (by
      calc
        _ ≤ M*(P.absNorm*L) := mul_le_mul_of_nonneg_left hPL (zero_le_one.trans hM)
        _ = _ := by ring)
    refine ⟨hf, hc.trans ?_⟩
    change 3^d*max 1 (M*B/P.absNorm) ≤ 3^d*M*L
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (max_le (one_le_mul_of_one_le_of_one_le hM hL) hdiv) (by positivity)
  have hcount : (V.card:ℝ) ≤ A^n*L^(n-effective F) := calc
    _ ≤ (A*L)^(Module.finrank (𝓞 K ⧸ Q) W) := by
      refine linearGrid_card W V red ?_ ?_ (one_le_mul_of_one_le_of_one_le hA hL) ?_
      · intro x hx y hy h
        refine funext fun i ↦ reduction_injective_on_coset P Q 0 hT hPQ hN ?_ ?_ (congrFun h i)
        · simpa using hD x (Finset.mem_filter.mp hx).1 i
        · simpa using hD y (Finset.mem_filter.mp hy).1 i
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · intro i
        exact coordinateImage_card V (fun x ↦ x i) (Ideal.Quotient.mk Q) pack
          (fun x hx ↦ hD x (Finset.mem_filter.mp hx).1 i)
    _ ≤ _ := by
      rw [he, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (Nat.sub_le _ _))
        (pow_nonneg (zero_le_one.trans hL) _)
  refine ⟨hcount, ?_⟩
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hpow : L^n = L^(n-effective F)*L^(effective F) := by
    rw [← pow_add, ← he, Nat.add_comm, hr]
  calc
    _ ≤ ((V.card:ℝ)*C₀)/L^n := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hL) _)
      simpa using Finset.sum_le_sum (s := V) (fun h _ ↦ correlation_le_diagonal f h)
    _ ≤ (A^n*L^(n-effective F)*C₀)/L^n := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcount hC₀) (pow_nonneg (zero_le_one.trans hL) _)
    _ = _ := by rw [hpow]; field_simp

/-- With the local diagonal input B^n/q, the precise exponent condition
s θ ≥ 2 suffices on the large-prime interval. -/
theorem vertexDiagonal_exponent {B θ q : ℝ} {n s : ℕ} (hB : 1 ≤ B)
    (hq : B^(1+θ) ≤ q) (hs : 2 ≤ (s:ℝ)*θ) :
    B^n/(q*(B^θ)^s) ≤ B^((n:ℝ)-3-θ) := by
  have hB0 := zero_lt_one.trans_le hB
  have hp := Real.rpow_pos_of_pos hB0 (1+θ)
  have hL := Real.rpow_pos_of_pos hB0 θ
  calc
    _ ≤ B^n/(B^(1+θ)*(B^θ)^s) := div_le_div_of_nonneg_left (pow_nonneg hB0.le _)
      (mul_pos hp (pow_pos hL _)) (mul_le_mul_of_nonneg_right hq (pow_nonneg hL.le _))
    _ = B^((n:ℝ)-(1+θ+θ*s)) := by
      rw [← Real.rpow_mul_natCast hB0.le, ← Real.rpow_add hB0,
        Real.rpow_sub hB0, Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hB (by nlinarith only [hs])

end DimensionGrowth
