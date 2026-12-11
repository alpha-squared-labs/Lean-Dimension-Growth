/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftPrime
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleZeroBox
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ShiftDiagonalBox
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The archimedean weight and both original primes of the polar pencil estimates in singular
codimension four. -/

public noncomputable section
open NumberField Module MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth

/-- Every prime in the small dyadic window retains a nonzero coefficient
of the original integral model at the strong coefficient cutoff. -/
theorem fourPolar_smallPrime {K : Type} [Field K] [NumberField K] (A : ℝ) (ap : 0 ≤ A) :
    ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ {n : ℕ} (F : Poly (𝓞 K) n), F ≠ 0 →
      largeCoefficients (map (algebraMap (𝓞 K) K) F) (A*B^(19/25:ℝ)) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), map (Ideal.Quotient.mk I) F ≠ 0 := by
  obtain ⟨B₀,room⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/25)).eventually_gt_atTop A).and
      (eventually_gt_atTop (0:ℝ)))
  refine ⟨B₀,?_⟩
  intro B high n F nz bounded I small zero
  obtain ⟨gap,bp⟩ := room B high
  obtain ⟨e,mem⟩ := MvPolynomial.support_nonempty.mpr nz
  have inMap : e ∈ (map (algebraMap (𝓞 K) K) F).support := by
    rwa [support_map_of_injective _ RingOfIntegers.coe_injective]
  have width := bounded e inMap
  rw [coeff_map] at width
  have val := norm_le_relativeWidth (mul_nonneg ap (Real.rpow_nonneg bp.le _)) (F.coeff e) width
  have bad : F.coeff e ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
    simpa [coeff_map] using congrArg (fun g : Poly (𝓞 K ⧸ I) n ↦ g.coeff e) zero)
  have pos : 0 < (Ideal.span {F.coeff e}).absNorm := Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp (mem_support_iff.mp mem)))
  have norm : (I.absNorm:ℝ) ≤ (Ideal.span {F.coeff e}).absNorm :=
    Nat.cast_le.mpr (Nat.le_of_dvd pos (Ideal.absNorm_dvd_absNorm_of_le (I.span_singleton_le_iff_mem.mpr bad)))
  have sep : A*B^(19/25:ℝ) < B^(4/5:ℝ) := calc
    _ < B^(1/25:ℝ)*B^(19/25:ℝ) := mul_lt_mul_of_pos_right gap (Real.rpow_pos_of_pos bp _)
    _ = _ := by rw [←Real.rpow_add bp]; norm_num
  exact (sep.trans_le small.2.2.1).not_ge (norm.trans val)

/-- In the original box every archimedean bump is at least one. -/
theorem fourPolar_boxWeight_one {K : Type} [Field K] [NumberField K] {n : ℕ} {B : ℝ}
    (bp : 0 < B) (x : Vec (𝓞 K) n) (box : x ∈ physicalShiftBox K n B) : 1 ≤ boxWeight B x := by
  let r := finrank ℚ K
  let t := B^(1/(r:ℝ))
  have tp : 0 < t := Real.rpow_pos_of_pos bp _
  have size : t^r = B := by simpa only [t,one_div] using
    Real.rpow_inv_natCast_pow bp.le (finrank_pos (R := ℚ) (M := K)).ne'
  apply Finset.one_le_prod₀
  intro i _
  apply Finset.one_le_prod₀
  intro v _
  let u := v (x i:K)/t
  have low : 0 ≤ u := div_nonneg (apply_nonneg ..) tp.le
  have one : u ≤ 1 := (div_le_one tp).mpr
    (le_of_pow_le_pow_left₀ (finrank_pos (R := ℚ) (M := K)).ne' tp.le ((box.2 i v).trans_eq size.symm))
  change 1 ≤ smoothBump u
  rw [smoothBump,ite_eq_left (by linarith : u<2),Real.one_le_exp_iff]
  have den : (3:ℝ) ≤ 4-u^2 := by nlinarith [mul_nonneg low (sub_nonneg.mpr one)]
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) den)

/-- The finite function in differencing represents the same full Minkowski
weight and the same centered correlation as the five rows, at every shift. -/
theorem fourPolar_finiteWeight {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (J : Ideal (𝓞 K)) {B : ℝ} (bo : 1 ≤ B) :
    ∃ f : Vec (𝓞 K) n →₀ ℝ, (∀ x, f x=boxWeight B x*integralCentered F J x) ∧
      (∀ x ∈ f.support, x ∈ physicalShiftBox K n ((2:ℝ)^finrank ℚ K*B)) ∧
      ∀ h, (∑ x ∈ f.support, f (x+h)*f x)=corr F J B h := by
  have bp := zero_lt_one.trans_le bo
  have box := physicalShiftBox_bound K n
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := finrank ℚ K)) bo)
  let U (x : Vec (𝓞 K) n) := boxWeight B x * integralCentered F J x
  have sub : Function.support U ⊆ physicalShiftBox K n ((2:ℝ)^finrank ℚ K*B) :=
    fun x hx ↦ (shiftBoxWeight_bounds bp x).2.2 (left_ne_zero_of_mul hx)
  let f := Finsupp.ofSupportFinite U (box.1.subset sub)
  refine ⟨f,fun _ ↦ rfl,fun x hx ↦ sub (Finsupp.mem_support_iff.mp hx),?_⟩
  intro h
  have same (x) : boxWeight B (x+h)*boxWeight B x*integralCentered F J (x+h)*integralCentered F J x =
      f (x+h)*f x := by change _=U (x+h)*U x; dsimp only [U]; ring
  change _ = ∑ᶠ x, boxWeight B (x+h)*boxWeight B x*integralCentered F J (x+h)*integralCentered F J x
  simp_rw [same]
  symm
  apply finsum_eq_sum_of_support_subset
  exact fun x hx ↦ Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hx)

/-- The diagonal is bounded by the unrestricted first moment of the
same centered function plus its elementary density term. -/
theorem fourPolar_diagonalFirstMoment (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ U > (0:ℝ), ∀ B ≥ (1:ℝ), ∀ (J : Ideal (𝓞 K)), J ∈ primeDyad K (B^(6/5:ℝ)) →
      ∀ (F : Poly (𝓞 K) n) (f : Vec (𝓞 K) n →₀ ℝ),
      (∀ x, f x=boxWeight B x*integralCentered F J x) →
      (∀ x ∈ f.support, x ∈ physicalShiftBox K n ((2:ℝ)^finrank ℚ K*B)) →
      |∑ x ∈ f.support, f (x+0)*f x| ≤ U*(|∑ x ∈ f.support, f x|+B^((n:ℝ)-6/5)) := by
  let M := ((Real.exp 1)^Fintype.card (InfinitePlace K))^n
  let W := (2:ℝ)^finrank ℚ K
  let c := ((3:ℝ)^finrank ℚ K*W)^n
  have m : 0 < M := by dsimp only [M]; positivity
  have w1 : 1 ≤ W := one_le_pow₀ (by norm_num)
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
    let w := boxWeight B x
    let b : ℝ := if eval x F ∈ J then 1 else 0
    have non : 0 ≤ w := (shiftBoxWeight_bounds bp x).1
    have cap : w ≤ M := (shiftBoxWeight_bounds bp x).2.1
    have prob : (b-μ)^2 ≤ b+μ := by
      dsimp only [b]; split <;> nlinarith [mul_nonneg mp (sub_nonneg.mpr muOne)]
    have nonb : 0 ≤ b := by dsimp only [b]; split <;> norm_num
    have val : f x=w*(b-μ) := rep x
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

end DimensionGrowth
