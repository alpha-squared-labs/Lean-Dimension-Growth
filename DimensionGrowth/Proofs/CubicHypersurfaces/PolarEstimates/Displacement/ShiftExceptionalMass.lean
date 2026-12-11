/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TrueShiftPlane
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftVertexReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Normalized contribution of the actual exceptional displacements in the quadric-span count in
effective rank at least ten. The zero shift is estimated separately at the same prime. -/

public noncomputable section
open NumberField Filter
open scoped Classical
namespace DimensionGrowth

theorem shiftExceptional_mass {K : Type} [Field K] [NumberField K] {n : ℕ}
    {B L Q c k : ℝ} (bpos : 0 < B) (lpos : 0 < L) (qpos : 0 < Q) (knonneg : 0 ≤ k)
    (I J : Ideal (𝓞 K)) (F : Poly (𝓞 K) n) (D : Submodule K (Vec K n))
    (actual : CardBound {h ∈ shiftPool (K := K) n I B | (fun i ↦ (h i : K)) ∈ D} (c*L))
    (falseMem : CardBound {h ∈ shiftPool (K := K) n I B | (fun i ↦ (h i : K)) ∉ D ∧ inReduction D J h}
      (c*L^n*Real.log Q/Q))
    (single : ∀ h ∈ shiftPool (K := K) n I B, h ≠ 0 → |corr F J B h| ≤ k*B^((n:ℝ)-2)) :
    L^(-(n:ℤ))*(∑ᶠ h ∈ {h ∈ shiftPool (K := K) n I B | h ≠ 0 ∧ inReduction D J h}, |corr F J B h|) ≤
      (c*k)*B^((n:ℝ)-2)*(L^(1-(n:ℝ))+Real.log Q/Q) := by
  classical
  let S := {h ∈ shiftPool (K := K) n I B | h ≠ 0 ∧ inReduction D J h}
  have count : CardBound S (c*L+c*L^n*Real.log Q/Q) := (actual.union falseMem).subset (by
    intro h hx
    by_cases inside : (fun i ↦ (h i : K)) ∈ D
    · exact Or.inl ⟨hx.1,inside⟩
    · exact Or.inr ⟨hx.1,inside,hx.2.2⟩)
  have each : (∑ᶠ h ∈ S, |corr F J B h|) ≤ S.ncard*(k*B^((n:ℝ)-2)) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ count.1]
    calc
      _ ≤ ∑ _h ∈ count.1.toFinset, k*B^((n:ℝ)-2) :=
        Finset.sum_le_sum (fun h mem ↦ single h (count.1.mem_toFinset.mp mem).1
          (count.1.mem_toFinset.mp mem).2.1)
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card]
  have inorm : L^(-(n:ℤ)) = (L^n)⁻¹ := by rw [zpow_neg,zpow_natCast]
  have width : L^(1-(n:ℝ)) = L/L^n := by rw [Real.rpow_sub lpos,Real.rpow_one,Real.rpow_natCast]
  rw [inorm,width]
  calc
    _ ≤ (L^n)⁻¹*((c*L+c*L^n*Real.log Q/Q)*(k*B^((n:ℝ)-2))) :=
      mul_le_mul_of_nonneg_left (each.trans (mul_le_mul_of_nonneg_right count.2 (by positivity))) (by positivity)
    _ = _ := by field_simp

/-- At the fifth-power scales, both the discarded nonzero shifts and
the normalized zero shift fit the exponent n-16/5+η. -/
theorem shiftExceptional_exponents {n : ℕ} (hn : 10 ≤ n) {η : ℝ} (loss : 0 < η) :
    ∀ᶠ B : ℝ in atTop, let L := B^(1/5:ℝ); let Q := B^(6/5:ℝ)
      B^((n:ℝ)-2)*(L^(1-(n:ℝ))+Real.log Q/Q) ≤ 3*B^((n:ℝ)-16/5+η) ∧
      L^(-(n:ℤ))*(B^n*Real.log Q/Q) ≤ 2*B^((n:ℝ)-16/5+η) := by
  have small := (isLittleO_log_rpow_atTop loss).def (show (0:ℝ)<1 by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℝ),small] with B two logBound
  intro L Q
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have qp : 0 < Q := Real.rpow_pos_of_pos bp _
  have hp : (10:ℝ) ≤ n := by exact_mod_cast hn
  let e := (n:ℝ)-16/5+η
  rw [Real.norm_of_nonneg (Real.log_nonneg bo),Real.norm_of_nonneg (Real.rpow_nonneg bp.le _),one_mul] at logBound
  have logCap : Real.log Q ≤ 2*B^η := calc
    _ = (6/5:ℝ)*Real.log B := Real.log_rpow bp _
    _ ≤ 2*B^η := mul_le_mul (by norm_num) logBound (Real.log_nonneg bo) (by norm_num)
  have trueCap : B^((n:ℝ)-2)*L^(1-(n:ℝ)) ≤ B^e := by
    rw [show L^(1-(n:ℝ)) = B^((1/5:ℝ)*(1-(n:ℝ))) from (Real.rpow_mul bp.le ..).symm,
      ← Real.rpow_add bp]
    exact Real.rpow_le_rpow_of_exponent_le bo (by dsimp [e]; linarith)
  have falseCap : B^((n:ℝ)-2)*(Real.log Q/Q) ≤ 2*B^e := calc
    _ ≤ B^((n:ℝ)-2)*(2*B^η/Q) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right logCap qp.le) (Real.rpow_nonneg bp.le _)
    _ = 2*(B^((n:ℝ)-2)*B^η/Q) := by ring
    _ = 2*B^e := by
      rw [← Real.rpow_add bp,show Q = B^(6/5:ℝ) from rfl,← Real.rpow_sub bp]
      dsimp [e]
      congr 2
      ring
  refine ⟨by rw [mul_add]; linarith only [trueCap,falseCap],?_⟩
  have inorm : L^(-(n:ℤ)) = B^(-((1/5:ℝ)*n)) := by
    rw [zpow_neg,zpow_natCast,show L^n = B^((1/5:ℝ)*n) from (Real.rpow_mul_natCast bp.le ..).symm,
      Real.rpow_neg bp.le]
  calc
    _ ≤ L^(-(n:ℤ))*(B^n*(2*B^η)/Q) := by gcongr
    _ = 2*(B^(-((1/5:ℝ)*n))*B^(n:ℝ)*B^η/Q) := by rw [inorm,Real.rpow_natCast]; ring
    _ ≤ 2*B^e := by
      rw [← Real.rpow_add bp,← Real.rpow_add bp,show Q = B^(6/5:ℝ) from rfl,← Real.rpow_sub bp]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.rpow_le_rpow_of_exponent_le bo (by dsimp [e]; linarith)

end DimensionGrowth
