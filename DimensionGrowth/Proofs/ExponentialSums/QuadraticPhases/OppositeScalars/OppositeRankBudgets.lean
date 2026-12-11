/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockNonoppositeAverage

/-! Real exponents and finite-rank accounting for the two opposite-scalar
estimates. The count and every scale parameter occur before the lattice
prime sums are specialized. -/

public noncomputable section
open NumberField
namespace DimensionGrowth

/-- A rank stratum of codimension j and individual bound c B^p q^e/q.
This is the normalized correlation sum before the common B^n/N(P) factor. -/
theorem oppositeRank_primeBudget {α : Type*} {n j p : ℕ} (fits : j≤n) (D : Finset α) (Y : α → ℝ)
    {B θ q e H c : ℝ} (one : 1≤B) (small : B^(1+θ)≤q) (big : q≤2*B^(1+θ))
    (ep : 0≤e) (hp : 0≤H) (cp : 0≤c)
    (card : (D.card:ℝ)≤H*(B^θ)^(n-j))
    (each : ∀ h∈D,Y h≤c*B^p*(q^e/q))
    (budget : (p:ℝ)+(1+θ)*(e-1)-θ*j≤(n:ℝ)-3-θ) :
    (∑ h∈D,Y h)/(B^θ)^n≤H*c*(2:ℝ)^e*B^((n:ℝ)-3-θ) := by
  have bp := zero_lt_one.trans_le one
  have low := Real.rpow_pos_of_pos bp (1+θ)
  have qp := low.trans_le small
  have yp := Real.rpow_nonneg qp.le e
  have Xp := Real.rpow_nonneg bp.le ((1+θ)*(e-1))
  have upper : q^e≤(2:ℝ)^e*B^((1+θ)*e) :=
    (Real.rpow_le_rpow qp.le big ep).trans_eq (by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) low.le,←Real.rpow_mul bp.le])
  have quotient : q^e/q≤(2:ℝ)^e*B^((1+θ)*(e-1)) := calc
    _ ≤ ((2:ℝ)^e*B^((1+θ)*e))/B^(1+θ) := div_le_div₀ (yp.trans upper) upper low small
    _ = _ := by rw [mul_div_assoc,←Real.rpow_sub bp,show (1+θ)*e-(1+θ)=(1+θ)*(e-1) by ring]
  have cast : ((n-j:ℕ):ℝ)=(n:ℝ)-j := Nat.cast_sub fits
  have change (a : ℕ) : (B^θ)^a=B^(θ*(a:ℝ)) := by rw [Real.rpow_mul bp.le,Real.rpow_natCast]
  apply (div_le_iff₀ (pow_pos (Real.rpow_pos_of_pos bp _) _)).mpr
  calc
    _ ≤ ∑ _h∈D,c*B^p*(q^e/q) := Finset.sum_le_sum each
    _ = (D.card:ℝ)*(c*B^p*(q^e/q)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (H*(B^θ)^(n-j))*(c*B^p*((2:ℝ)^e*B^((1+θ)*(e-1)))) :=
      mul_le_mul card (mul_le_mul_of_nonneg_left quotient (mul_nonneg cp (pow_nonneg bp.le _)))
        (mul_nonneg (mul_nonneg cp (pow_nonneg bp.le _)) (div_nonneg yp qp.le))
        (mul_nonneg hp (pow_nonneg (Real.rpow_nonneg bp.le _) _))
    _ = H*c*(2:ℝ)^e*B^(θ*((n:ℝ)-j)+p+(1+θ)*(e-1)) := by
      rw [change,cast,Real.rpow_add bp,Real.rpow_add bp,Real.rpow_natCast];ring
    _ ≤ H*c*(2:ℝ)^e*B^(((n:ℝ)-3-θ)+θ*n) := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by linarith)) (by positivity)
    _ = _ := by rw [change,Real.rpow_add bp];ring

theorem oppositeRank_exponent {n m r : ℕ} (hn : 1≤n) (fits : r≤n) {θ : ℝ} (tpos : 0≤θ) :
    (1≤θ*((m:ℝ)-r) →
      (((n-1:ℕ):ℝ)+(1+θ)*(0-1)-θ*((m-r:ℕ):ℝ))≤(n:ℝ)-3-θ) ∧
    (2≤θ*m+(1-3*θ)*r/2 →
      (((n-r:ℕ):ℝ)+(1+θ)*((r:ℝ)/2-1)-θ*((m-r:ℕ):ℝ))≤(n:ℝ)-3-θ) := by
  have diff : (m:ℝ)-r≤((m-r:ℕ):ℝ) := by
    rcases le_total r m with le|lt
    · rw [Nat.cast_sub le]
    · rw [Nat.sub_eq_zero_of_le lt,Nat.cast_zero];exact sub_nonpos.mpr (Nat.cast_le.mpr lt)
  have cost := mul_le_mul_of_nonneg_left diff tpos
  rw [Nat.cast_sub hn,Nat.cast_one,Nat.cast_sub fits]
  constructor <;> intro saving <;> nlinarith

/-- For m≥8 at θ=1/5 and for the smooth sevenfold at θ=2/9, both
rank regimes give the required saving. -/
theorem smoothBlockOpposite_scales (m r : ℕ) (large : 8≤m) :
    (r≤2 → 1≤(1/5:ℝ)*((m:ℝ)-r)) ∧
    (3≤r → 2≤(1/5:ℝ)*m+(1-3*(1/5:ℝ))*r/2) ∧
    (r≤2 → 1<(2/9:ℝ)*(9-(r:ℝ))) ∧
    (3≤r → 2≤(2/9:ℝ)*9+(1-3*(2/9:ℝ))*r/2) ∧
    2+(2/9:ℝ)*9+(1-3*(2/9:ℝ))*r/2=4+(r:ℝ)/6 := by
  have eight : (8:ℝ)≤m := by exact_mod_cast large
  have lo (h : r≤2) : (r:ℝ)≤2 := by exact_mod_cast h
  have hi (h : 3≤r) : (3:ℝ)≤r := by exact_mod_cast h
  refine ⟨fun h ↦ ?_,fun h ↦ ?_,fun h ↦ ?_,fun h ↦ ?_,by ring⟩
  · linarith [lo h]
  · linarith [hi h]
  · linarith [lo h]
  · linarith [hi h]

end DimensionGrowth
