/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
public import DimensionGrowth.Statements.Lattices

/-! A bound for a linear image on the original integral box also controls
the fixed dilation required for balanced projective representatives. -/

public noncomputable section
open Module
open scoped Matrix
namespace DimensionGrowth

theorem dilatedLinearImageBox (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D ≥ (1:ℝ), ∀ (m : ℕ) (L : Vec K n →ₗ[K] Vec K m) (T : Vec ℝ m) (B M : ℝ),
      1 ≤ B → 1 ≤ M → (∀ i, 0 ≤ T i) → L '' integralBox K n B ⊆ rectBox T →
      L '' integralBox K n (M*B) ⊆ rectBox (fun i ↦ D*M*T i) := by
  classical
  let r := finrank ℚ K
  let D := max 1 ((n:ℝ)^r * 2^r)
  refine ⟨D,le_max_left ..,?_⟩
  intro m L T B M hB hM positive box
  have bp := zero_lt_one.trans_le hB
  let R := B^((r:ℝ)⁻¹)
  let t := ⌊R⌋₊
  have re : R^r = B := Real.rpow_inv_natCast_pow bp.le finrank_pos.ne'
  have ro : 1 ≤ R := Real.one_le_rpow hB (by positivity)
  have hfloor : 1 ≤ (t:ℝ) := by exact_mod_cast (Nat.one_le_floor_iff R).mpr ro
  have tp : 0 < (t:ℝ)^r := pow_pos (zero_lt_one.trans_le hfloor) _
  have upper : (t:ℝ)^r ≤ B := (pow_le_pow_left₀ (Nat.cast_nonneg t)
    (Nat.floor_le (zero_le_one.trans ro)) r).trans_eq re
  have lower : B ≤ (2:ℝ)^r * (t:ℝ)^r := by
    rw [← mul_pow,← re]
    apply pow_le_pow_left₀ (zero_le_one.trans ro)
    have lt : R < (t:ℝ)+1 := Nat.lt_floor_add_one R
    linarith
  have test (j : Fin n) (z : ℕ) (hz : (z:ℝ)^r ≤ B) : Pi.single j (z:K) ∈ integralBox K n B := by
    refine ⟨fun l ↦ ?_,fun l v ↦ ?_⟩
    · by_cases eq : l = j
      · subst l; simpa using (isIntegral_natCast z : IsIntegral ℤ (z:K))
      · rw [Pi.single_eq_of_ne eq]
        exact isIntegral_zero ..
    · by_cases eq : l = j
      · subst l; simpa only [Pi.single_eq_same,v.map_natCast] using hz
      · have nr : finrank ℚ K ≠ 0 := finrank_pos.ne'
        simpa [Pi.single_eq_of_ne eq,nr] using bp.le
  have entry (i : Fin m) (j : Fin n) (z : ℕ) :
      L (Pi.single j (z:K)) i = L.toMatrix' i j * (z:K) := by
    rw [← L.toMatrix'_mulVec]
    simp [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]
  rintro _ ⟨x,hx,rfl⟩ i
  let H := T i / (t:ℝ)^r
  have hp : 0 ≤ H := div_nonneg (positive i) tp.le
  have row : L.toMatrix' i ∈ integralBox K n H := by
    refine ⟨fun j ↦ ?_,fun j v ↦ ?_⟩
    · have width := box ⟨_,test j 1 (by simpa using hB),rfl⟩ i
      have e := entry i j 1
      simp only [Nat.cast_one,mul_one] at e
      rw [← e]
      simpa only [Nat.cast_one] using width.1
    · have width := (box ⟨_,test j t upper,rfl⟩ i).2 v
      rw [entry,map_mul,v.map_natCast,mul_pow] at width
      exact (le_div_iff₀ tp).mpr width
  have dot := integralDot_width hp (mul_nonneg (zero_le_one.trans hM) bp.le) row hx
  have eq : L.toMatrix' i ⬝ᵥ x = L x i := congrFun (L.toMatrix'_mulVec x) i
  rw [eq] at dot
  refine ⟨dot.1,fun v ↦ (dot.2 v).trans ?_⟩
  have ratio : B/(t:ℝ)^r ≤ 2^r := (div_le_iff₀ tp).mpr lower
  calc
    (n:ℝ)^r * H * (M*B) = ((n:ℝ)^r * (B/(t:ℝ)^r)) * M * T i := by dsimp [H]; ring
    _ ≤ D * M * T i := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left ratio (by positivity)).trans (le_max_right ..))
      (zero_le_one.trans hM)) (positive i)

end DimensionGrowth
