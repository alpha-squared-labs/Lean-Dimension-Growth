/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverDegreeChoice
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverHilbertBudget

/-! Compare the archimedean and finite-place bounds using the exact
Hilbert ranks in a single degree inside the projective cover budget. -/

@[expose] public noncomputable section
namespace DimensionGrowth

private theorem uniformMargin {t d b n D C L x h U σ z : ℝ}
    (positive : 0 < t) (large : 2*d ≤ t) (dp : 0 ≤ d) (bp : 0 ≤ b) (np : 0 ≤ n)
    (Dp : 0 ≤ D) (Cp : 0 ≤ C) (Lp : 0 ≤ L) (hp : 0 ≤ h) (ht : h ≤ t) (xt : x ≤ t)
    (lower : (t-D)*b ≤ σ) (upper : σ ≤ (n+2)*b*t)
    (margin : U=2*(C+d+D*b+L*(1+(n+2)*b)+1)) (finite : (t-d)*(x-b*h+U) ≤ z) :
    t*x-σ*h+L*(t+σ) < z-C*t := by
  rw [margin] at finite
  nlinarith only [finite, mul_le_mul_of_nonneg_right lower hp,
    mul_le_mul_of_nonneg_left upper Lp, mul_le_mul_of_nonneg_left ht (mul_nonneg Dp bp),
    mul_le_mul_of_nonneg_left xt dp, mul_nonneg dp (mul_nonneg bp hp),
    mul_nonneg (sub_nonneg.mpr large) (show 0 ≤ C+d+D*b+L*(1+(n+2)*b)+1 by positivity), positive]

/-- Uniform strict comparison at one allowed degree, with all finite-place
errors and the coefficient-height term retained on their original scales. -/
theorem projectiveCover_determinantBudget (e δ : ℕ) (dim : 0 < e) (degree : 2 ≤ δ)
    {E C L : ℝ} (exponent : 1 ≤ E) (cp : 0 ≤ C) (lp : 0 ≤ L) :
    ∃ A : ℝ, ∀ T h : ℝ, 2 ≤ T → 1 ≤ h → h ≤ T^E →
      ∃ t ≥ δ, (t+1:ℕ) ≤ A*projectiveCoverCost e δ T h ∧
        let s := (t-δ+(e+1)).choose (e+1)
        let m := (t+(e+1)).choose (e+1)-s
        let M := (e:ℝ)/(e+1)*m*((e.factorial:ℝ)*m)^((e:ℝ)⁻¹)
        ((t:ℝ)*m)*Real.log T - s*Real.log h + L*((t:ℝ)*m+s) <
          M*(Real.log t-Real.log (1+Real.log h)-C)-C*((m:ℝ)*t) := by
  let v := (e:ℝ)/(e+1)
  let g := (δ:ℝ)^((e:ℝ)⁻¹)
  let u := ((e:ℝ)+1)*δ
  let b := u⁻¹
  let D := ((e:ℝ)+1)*(e+δ)
  let U := 2*(C+(δ:ℝ)+D*b+L*(1+(e+2:ℝ)*b)+1)
  have vp : 0 ≤ v := by dsimp only [v]; positivity
  have up : 0 < u := by dsimp only [u]; positivity
  have bp : 0 ≤ b := inv_nonneg.mpr up.le
  have Dp : 0 ≤ D := by dsimp only [D]; positivity
  have Up : 0 ≤ U := by dsimp only [U]; positivity
  obtain ⟨A,choose⟩ := projectiveCover_degreeChoice e δ dim (by omega) exponent cp Up
  refine ⟨A,?_⟩
  intro T h hT hh coeff
  obtain ⟨t,large,cost,ltT,lth,wp,scale⟩ := choose T h hT hh coeff
  have ht : δ ≤ t := by omega
  refine ⟨t,ht,cost,?_⟩
  intro s m M
  let R := ((e.factorial:ℝ)*m)^((e:ℝ)⁻¹)
  let w := Real.log t-Real.log (1+Real.log h)-C
  have ⟨root,lower,upper,rows⟩ := projectiveHilbertBudget e δ t dim (by omega) ht
  change g*((t:ℝ)-δ) ≤ R at root
  change ((t:ℝ)-D)*m ≤ u*s at lower
  change u*s ≤ ((t:ℝ)+e+1)*m at upper
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr rows
  have big : 2*(δ:ℝ) ≤ t := by exact_mod_cast large
  have one : 1 ≤ (t:ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have tpos := zero_lt_one.trans_le one
  have bu : b*u=1 := inv_mul_cancel₀ up.ne'
  have normal : ((t:ℝ)-D)*b ≤ (s:ℝ)/m := by
    apply (le_div_iff₀ mp).mpr
    calc _ = b*(((t:ℝ)-D)*m) := by ring
         _ ≤ b*(u*s) := mul_le_mul_of_nonneg_left lower bp
         _ = _ := by rw [←mul_assoc,bu,one_mul]
  have upperσ : (s:ℝ)/m ≤ ((e:ℝ)+2)*b*t := by
    apply (div_le_iff₀ mp).mpr
    have bound : (t:ℝ)+e+1 ≤ ((e:ℝ)+2)*t := by
      nlinarith only [mul_nonneg (show 0 ≤ (e:ℝ)+1 by positivity) (sub_nonneg.mpr one)]
    calc (s:ℝ) = b*(u*s) := by rw [←mul_assoc,bu,one_mul]
         _ ≤ b*(((t:ℝ)+e+1)*m) := mul_le_mul_of_nonneg_left upper bp
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right bound (mul_nonneg bp mp.le)]
  change Real.log T-b*Real.log h+U ≤ v*g*w at scale
  have finite : ((t:ℝ)-δ)*(Real.log T-b*Real.log h+U) ≤ v*R*w := by
    apply (mul_le_mul_of_nonneg_left scale (sub_nonneg.mpr (Nat.cast_le.mpr ht))).trans
    nlinarith only [mul_le_mul_of_nonneg_right root (mul_nonneg vp wp)]
  have comparison := uniformMargin tpos big (Nat.cast_nonneg δ) bp (Nat.cast_nonneg e)
    Dp cp lp (Real.log_nonneg hh) lth ltT normal upperσ (show U=_ from rfl) finite
  have scaled := mul_lt_mul_of_pos_right comparison mp
  have rat : (s:ℝ)/m*m=s := div_mul_cancel₀ _ mp.ne'
  change _ < (v*m*R)*w-C*((m:ℝ)*t)
  calc _ = ((t:ℝ)*Real.log T - ((s:ℝ)/m)*Real.log h + L*(t+(s:ℝ)/m))*m := by
              linear_combination (Real.log h - L)*rat
       _ < _ := scaled
       _ = _ := by ring

end DimensionGrowth
