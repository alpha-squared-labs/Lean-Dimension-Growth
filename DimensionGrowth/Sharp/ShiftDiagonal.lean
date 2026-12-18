/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarGlobalDifference
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarBoxWeight

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarDiagonal
public import DimensionGrowth.Sharp.CubicCongruence
public import DimensionGrowth.Proofs.ExponentialSums.Differencing.Differencing
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FourPolarDiagonal. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpCongruence

theorem moment (K : Type) [Field K] [NumberField K] (n : ℕ) (W : ℝ) (w1 : 1 ≤ W) :
    ∃ U > (0:ℝ), ∀ B ≥ (1:ℝ), ∀ (J : Ideal (𝓞 K)), J ∈ primeDyad K (B^(6/5:ℝ)) →
      ∀ (F : Poly (𝓞 K) n) (f : Vec (𝓞 K) n →₀ ℝ),
      (∀ x, ∃ w : ℝ, 0≤w ∧ w≤1 ∧ f x=w*integralCentered F J x) →
      (∀ x ∈ f.support, x ∈ physicalShiftBox K n (W*B)) →
      |∑ x ∈ f.support, f (x+0)*f x| ≤ U*(|∑ x ∈ f.support, f x|+B^((n:ℝ)-6/5)) := by
  let M : ℝ := 1
  let c := ((3:ℝ)^finrank ℚ K*W)^n
  have m : 0 < M := by dsimp only [M]; positivity
  have cp : 0 < c := pow_pos (mul_pos (by positivity) (zero_lt_one.trans_le w1)) _
  refine ⟨max M (2*M^2*c),m.trans_le (le_max_left ..),?_⟩
  intro B bo J large F f rep supp
  have bp := zero_lt_one.trans_le bo
  let μ := (J.absNorm:ℝ)⁻¹
  have mp : 0 ≤ μ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have norm := (Real.one_le_rpow bo (by norm_num : (0:ℝ)≤6/5)).trans large.2.2.1
  have muOne : μ ≤ 1 := inv_le_one_of_one_le₀ norm
  let T := f.support
  let E := ∑ x ∈ T, f x
  have each (x : Vec (𝓞 K) n) : (f x)^2 ≤ M*(f x+2*μ*M) := by
    obtain ⟨w,non,cap,eq⟩ := rep x
    let b : ℝ := if eval x F ∈ J then 1 else 0
    change w ≤ M at cap
    have prob : (b-μ)^2 ≤ b+μ := by
      dsimp only [b]; split <;> nlinarith [mul_nonneg mp (sub_nonneg.mpr muOne)]
    have nonb : 0 ≤ b := by dsimp only [b]; split <;> norm_num
    have val : f x=w*(b-μ) := eq
    rw [val,mul_pow]
    calc _ ≤ (M*w)*(b+μ) := mul_le_mul (by nlinarith [mul_nonneg non (sub_nonneg.mpr cap)]) prob
           (sq_nonneg _) (mul_nonneg m.le non)
         _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg m.le mp) (sub_nonneg.mpr cap)]
  have grid := physicalShiftBox_bound K n (one_le_mul_of_one_le_of_one_le w1 bo)
  have count : (T.card:ℝ) ≤ c*B^n := by
    have sub : (T : Set _) ⊆ physicalShiftBox K n (W*B) := fun x hx ↦ supp x hx
    have sz := Set.ncard_le_ncard sub grid.1
    rw [Set.ncard_coe_finset] at sz
    exact ((Nat.cast_le.mpr sz).trans grid.2).trans_eq (by dsimp only [c]; rw [←mul_assoc,mul_pow])
  have density : μ*T.card ≤ c*B^((n:ℝ)-6/5) := calc
    _ ≤ (B^(6/5:ℝ))⁻¹*(c*B^n) := mul_le_mul (inv_anti₀ (Real.rpow_pos_of_pos bp _) large.2.2.1) count
      (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [Real.rpow_sub bp,Real.rpow_natCast]; ring
  rw [show (∑ x ∈ f.support, f (x+0)*f x)=∑ x ∈ T, (f x)^2 by simp [T,pow_two],
    abs_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))]
  calc
    _ ≤ ∑ x ∈ T, M*(f x+2*μ*M) := Finset.sum_le_sum fun x _ ↦ each x
    _ = M*E+2*M^2*(μ*T.card) := by rw [←Finset.mul_sum,Finset.sum_add_distrib]; simp [E]; ring
    _ ≤ M*|E|+2*M^2*(c*B^((n:ℝ)-6/5)) := add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) m.le)
      (mul_le_mul_of_nonneg_left density (by positivity))
    _ ≤ _ := by
      rw [mul_add,←mul_assoc (2*M^2)]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _))

private theorem absorb_firstMoment {x W a b : ℝ} (wp : 0<W) (ap : 0≤a)
    (bound : x^2 ≤ a*W^2+b*W*x) : x ≤ max 1 (a+b)*W := by
  rcases le_or_gt x W with small | big
  · exact small.trans (le_mul_of_one_le_left wp.le (le_max_left ..))
  · have linear : a*W^2 ≤ a*W*x := by
      rw [pow_two,←mul_assoc]
      exact mul_le_mul_of_nonneg_left big.le (mul_nonneg ap wp.le)
    have q := bound.trans (add_le_add linear le_rfl)
    have cap : x ≤ (a+b)*W := le_of_mul_le_mul_right (by
      simpa only [pow_two,add_mul] using q) (wp.trans big)
    exact cap.trans (mul_le_mul_of_nonneg_right (le_max_right ..) wp.le)

theorem diagonalBound
    (K : Type) [Field K] [NumberField K] (n : ℕ)
    (hn : 10 ≤ n) (M : ℝ) (m1 : 1≤M) {C : ℝ} (cp : 0 ≤ C) :
    ∃ U > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ I ∈ primeDyad K (B^(4/5:ℝ)),
      ∀ J ∈ primeDyad K (B^(6/5:ℝ)), ∀ (F : Poly (𝓞 K) n) (f : Vec (𝓞 K) n →₀ ℝ),
        (∀ x, ∃ w : ℝ, 0≤w ∧ w≤1 ∧ f x=w*integralCentered F J x) →
        (∀ x ∈ f.support, x ∈ physicalShiftBox K n (M*B)) →
        (∀ D : Finset (Vec (𝓞 K) n), (D : Set _) ⊆ shiftPool n I B → 0 ∉ D →
          (∑ h ∈ D, |finiteShiftPair f f h|)/(B^(1/5:ℝ))^n ≤ C*B^((n:ℝ)-16/5)) →
        |finiteShiftPair f f 0| ≤ U*B^((n:ℝ)-6/5) ∧
        |finiteShiftPair f f 0|/(B^(1/5:ℝ))^n ≤ U*B^((n:ℝ)-16/5) := by
  obtain ⟨k,kp,B₁,diff⟩ := fourPolar_globalDifference twoPrimeDifference K n M m1
  obtain ⟨d,dp,diagonal⟩ := moment K n M m1
  let a := k*(C+d)
  let b := k*d
  let u := max 1 (a+b)
  have ap : 0 ≤ a := mul_nonneg kp.le (add_nonneg cp dp.le)
  have po : 0 < u+1 := by dsimp only [u]; linarith [le_max_left 1 (a+b)]
  refine ⟨d*(u+1),mul_pos dp po,max 1 B₁,?_⟩
  intro B high I small J large F f rep supp rows
  obtain ⟨bo,high⟩ := max_le_iff.mp high
  have bp := zero_lt_one.trans_le bo
  let L := B^(1/5:ℝ)
  let N := B^n
  let H := L^n
  let Y := B^((n:ℝ)-16/5)
  let W := B^((n:ℝ)-6/5)
  have np : 0 ≤ N := pow_nonneg bp.le _
  have hp : 0 < H := pow_pos (Real.rpow_pos_of_pos bp _) _
  have wp : 0 < W := Real.rpow_pos_of_pos bp _
  have nexp : (10:ℝ) ≤ n := by exact_mod_cast hn
  have HH : H = B^((n:ℝ)/5) := by
    dsimp only [H,L]
    rw [←Real.rpow_mul_natCast bp.le]
    congr 1; ring
  have ratio : N/H ≤ W := by
    dsimp only [N,W]
    rw [HH,←Real.rpow_natCast B n,←Real.rpow_sub bp]
    exact Real.rpow_le_rpow_of_exponent_le bo (by linarith)
  have second : N*Y ≤ W^2 := by
    dsimp only [N,Y,W]
    rw [←Real.rpow_natCast B n,←Real.rpow_add bp,←Real.rpow_mul_natCast bp.le]
    exact Real.rpow_le_rpow_of_exponent_le bo (by push_cast; linarith)
  have paid : W/H ≤ Y := by
    dsimp only [W,Y]
    rw [HH,←Real.rpow_sub bp]
    exact Real.rpow_le_rpow_of_exponent_le bo (by linarith)
  let E := |∑ x ∈ f.support, f x|
  let diag := |finiteShiftPair f f 0|
  have diagBound : diag ≤ d*(E+W) :=
    diagonal B bo J large F f rep supp
  obtain ⟨D,inside,pool,shift⟩ := diff B high I small
  have off := rows (D.erase 0) (fun _ h ↦ pool (Finset.mem_of_mem_erase h)) (Finset.notMem_erase 0 D)
  have global := shift f supp
  have first : E^2 ≤ a*W^2+b*W*E := calc
    _ ≤ k*N*((∑ h ∈ D, |finiteShiftPair f f h|)/H) := global
    _ ≤ k*N*(C*Y+diag/H) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg kp.le np)
      rw [←Finset.sum_erase_add _ _ inside,add_div]
      exact add_le_add off le_rfl
    _ = (k*C)*(N*Y)+k*(N/H)*diag := by ring
    _ ≤ (k*C)*W^2 + k*W*(d*(E+W)) := add_le_add
      (mul_le_mul_of_nonneg_left second (mul_nonneg kp.le cp))
      (mul_le_mul (mul_le_mul_of_nonneg_left ratio kp.le) diagBound (abs_nonneg _) (mul_nonneg kp.le wp.le))
    _ = _ := by dsimp [a,b]; ring
  have cap : E ≤ u*W := absorb_firstMoment wp ap first
  have estimate : diag ≤ (d*(u+1))*W :=
    (diagBound.trans (mul_le_mul_of_nonneg_left (add_le_add cap le_rfl) dp.le)).trans_eq (by ring)
  refine ⟨estimate,?_⟩
  apply (div_le_div_of_nonneg_right estimate hp.le).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left paid (mul_nonneg dp.le po.le)

end DimensionGrowth.SharpCongruence
