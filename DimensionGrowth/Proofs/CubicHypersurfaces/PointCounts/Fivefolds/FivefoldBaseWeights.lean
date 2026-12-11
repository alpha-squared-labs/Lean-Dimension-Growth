/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldBaseWeights
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.LinearCubicQuotient

/-! Seven essential coordinates in the count for cones over cubic fivefolds. The weight and volume estimates
refer to the normal forms occurring in the original integral image. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem heavyWeight_degreeOf_le_one {k : Type} [Field k] {m : ℕ} {G : Poly k m}
    {w : Vec ℝ m} (weights : normalWeights G w) {p : Fin m} (heavy : 1/2 < w p) :
    G.degreeOf p ≤ 1 := by
  apply degreeOf_le_iff.mpr
  intro b hb
  by_contra! large
  have two : (2:ℝ) ≤ b p := by exact_mod_cast (show 2 ≤ b p from large)
  have term := (Finset.single_le_sum (f := fun i ↦ (b i:ℝ)*w i)
    (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (weights.1 i).1) (Finset.mem_univ p)).trans (weights.2 b hb)
  linarith [mul_le_mul_of_nonneg_right two (weights.1 p).1]

/-- The light branch controls the whole vertex. In the other branch
the most expensive variable is linear and the other six weights cost at most 7/2. -/
theorem sevenVariableCubic_weightSplit {k : Type} [Field k] {G : Poly k 7} {w : Vec ℝ 7}
    (hom : G.IsHomogeneous 3) (rank : effective G = 7) (weights : normalWeights G w) :
    (∑ i, w i) ≤ 7/2 ∨ ∃ p : Fin 7, G.degreeOf p = 1 ∧ (∑ j ∈ Finset.univ.erase p, w j) ≤ 7/2 := by
  classical
  let σ := Tuple.sort w
  have sorted : Monotone (w ∘ σ) := Tuple.monotone_sort w
  by_cases light : w (σ 6) ≤ 1/2
  · left
    calc
      _ ≤ ∑ _ : Fin 7, (1/2:ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have h := sorted (show σ.symm i ≤ (6 : Fin 7) from Fin.le_last _)
        simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h.trans light
      _ = _ := by norm_num
  · right
    have triple : w (σ 0) + w (σ 1) + w (σ 5) ≤ 1 := cubicPartial_weightTriple (m := 5) hom rank weights
    have third : w (σ 2) ≤ 1/2 := cubic_thirdLightestWeight (m := 1) hom rank weights
    have total : ∑ i, w i = w (σ 0)+w (σ 1)+w (σ 2)+w (σ 3)+w (σ 4)+w (σ 5)+w (σ 6) := by
      rw [← Equiv.sum_comp σ w,Fin.sum_univ_castSucc,Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc,Fin.sum_univ_four]
      rfl
    have erased := Finset.univ.sum_erase_add w (Finset.mem_univ (σ 6))
    exact ⟨σ 6, le_antisymm (heavyWeight_degreeOf_le_one weights (lt_of_not_ge light))
      (effective_degreeOf_pos rank _),by linarith [(weights.1 (σ 3)).2,(weights.1 (σ 4)).2]⟩

/-- Convert a logarithmic budget on the other m weights into a bound
for the actual product of those m sides. -/
theorem weightedLinearQuotientWidths {m t : ℕ} (p : Fin (m+1)) (w : Vec ℝ (m+1))
    {A H B μ s : ℝ} (hA : 1 ≤ A) (hH : 1 ≤ H) (hB : 1 ≤ B) (hμ : μ ≤ 1) (hs : 0 ≤ s)
    (weights : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (height : H ≤ B^μ)
    (budget : (∑ j ∈ Finset.univ.erase p, w j) ≤ s) (exponent : μ*s ≤ t) :
    let T i := A*B*(A*H)^(w i)
    (∀ i, B ≤ T i ∧ T i ≤ (A*A)*B^2) ∧
      (∏ j ∈ Finset.univ.erase p, T j) ≤ (A^m*A^s)*B^(m+t) := by
  classical
  intro T
  have ap := zero_lt_one.trans_le hA
  have bp := zero_lt_one.trans_le hB
  have base := one_le_mul_of_one_le_of_one_le hA hH
  constructor
  · intro i
    have one := Real.one_le_rpow base (weights i).1
    have cap : (A*H)^(w i) ≤ A*B := calc
      _ ≤ A*H := (Real.rpow_le_rpow_of_exponent_le base (weights i).2).trans_eq (Real.rpow_one _)
      _ ≤ A*B := mul_le_mul_of_nonneg_left (height.trans ((Real.rpow_le_rpow_of_exponent_le hB hμ).trans_eq
        (Real.rpow_one _))) ap.le
    exact ⟨(le_mul_of_one_le_left bp.le hA).trans (le_mul_of_one_le_right (mul_nonneg ap.le bp.le) one),
      (mul_le_mul_of_nonneg_left cap (mul_nonneg ap.le bp.le)).trans_eq (by ring)⟩
  · have cost : H^s ≤ B^t := calc
      _ ≤ (B^μ)^s := Real.rpow_le_rpow (zero_le_one.trans hH) height hs
      _ = B^(μ*s) := (Real.rpow_mul bp.le ..).symm
      _ ≤ B^(t:ℝ) := Real.rpow_le_rpow_of_exponent_le hB exponent
      _ = _ := Real.rpow_natCast ..
    change (∏ j ∈ Finset.univ.erase p, A*B*(A*H)^(w j)) ≤ _
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel]
    change (A*B)^m * (∏ j ∈ Finset.univ.erase p, (A*H)^(w j)) ≤ (A^m*A^s)*B^(m+t)
    rw [← Real.rpow_sum_of_pos (zero_lt_one.trans_le base)]
    calc
      _ ≤ (A*B)^m*(A*H)^s := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le base budget)
        (pow_nonneg (mul_nonneg ap.le bp.le) _)
      _ ≤ (A*B)^m*(A^s*B^t) := by
        rw [Real.mul_rpow ap.le (zero_le_one.trans hH)]
        gcongr
      _ = _ := by rw [mul_pow,pow_add]; ring

/-- If the entire logarithmic budget fits t long directions, then the
t-th minimum from the end is O(B), uniformly in the form. -/
theorem vertexMinimum_of_weightSum {K : Type} [Field K] [NumberField K] {n a t : ℕ}
    (V : Submodule K (Vec K n)) (rank : finrank K V = a+t) (ht : 0 < t)
    {c A H B μ s W : ℝ} (hc : 1 ≤ c) (hA : 1 ≤ A) (hH : 1 ≤ H) (hB : 1 ≤ B) (hs : 0 ≤ s)
    (height : H ≤ B^μ) (budget : W ≤ s) (exponent : μ*s ≤ t)
    (prod : (∏ i : Fin (finrank K V), relMinimum V (i.val+1)) ≤ c*planeHeight V)
    (vertex : planeHeight V ≤ A*(A*H)^W) :
    relMinimum V (a+1) ≤ (c*A*A^s)*B := by
  let D := c*A*A^s
  have base := one_le_mul_of_one_le_of_one_le hA hH
  have unit : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hA)
    (Real.one_le_rpow hA hs)
  have bp := zero_lt_one.trans_le hB
  have powH : H^s ≤ B^t := calc
    _ ≤ (B^μ)^s := Real.rpow_le_rpow (zero_le_one.trans hH) height hs
    _ = B^(μ*s) := (Real.rpow_mul bp.le ..).symm
    _ ≤ B^(t:ℝ) := Real.rpow_le_rpow_of_exponent_le hB exponent
    _ = _ := Real.rpow_natCast ..
  apply le_of_pow_le_pow_left₀ ht.ne' (mul_nonneg (zero_le_one.trans unit) bp.le)
  calc
    _ ≤ c*planeHeight V := (minimumTail_pow_le_product V rank ht).trans prod
    _ ≤ c*(A*(A*H)^W) := mul_le_mul_of_nonneg_left vertex (zero_le_one.trans hc)
    _ ≤ c*(A*(A*H)^s) := by gcongr
    _ = D*H^s := by rw [Real.mul_rpow (zero_le_one.trans hA) (zero_le_one.trans hH)]; dsimp [D]; ring
    _ ≤ D*B^t := mul_le_mul_of_nonneg_left powH (zero_le_one.trans unit)
    _ ≤ (D*B)^t := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ unit ht : D ≤ D^t) (pow_nonneg bp.le _)

end DimensionGrowth
