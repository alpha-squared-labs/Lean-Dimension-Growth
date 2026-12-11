/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Flags
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ProjectiveConeBoxes
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.CubicPolarWidths
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibilityLifts

/-! The actual archimedean cutoff of the quadric-span count in effective rank at least ten, its
diagonal correlation, and the exact zeros that must be counted separately in prime averaging. -/

public noncomputable section
open Module NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem shiftBump_bound {t : ℝ} (ht : 0 ≤ t) : 0 ≤ smoothBump t ∧ smoothBump t ≤ Real.exp 1 := by
  unfold smoothBump
  split
  · rename_i lt
    have den : 0 < 4-t^2 := by nlinarith [sq_nonneg t,mul_pos (by linarith : 0 < 2+t) (sub_pos.mpr lt)]
    exact ⟨(Real.exp_pos _).le,Real.exp_le_exp.mpr (by linarith [one_div_pos.mpr den])⟩
  · exact ⟨le_rfl,(Real.exp_pos _).le⟩

theorem shiftBoxWeight_bounds {K : Type} [Field K] [NumberField K] {n : ℕ} {B : ℝ} (bp : 0 < B)
    (x : Vec (𝓞 K) n) :
    let M := ((Real.exp 1)^Fintype.card (InfinitePlace K))^n
    0 ≤ boxWeight B x ∧ boxWeight B x ≤ M ∧ (boxWeight B x ≠ 0 →
      (fun i ↦ (x i : K)) ∈ integralBox K n ((2:ℝ)^finrank ℚ K*B)) := by
  classical
  let r := finrank ℚ K
  let t := B^(1/(r:ℝ))
  have pt : 0 < t := Real.rpow_pos_of_pos bp _
  have rt : t^r = B := by
    simpa only [t,one_div] using Real.rpow_inv_natCast_pow bp.le (finrank_pos (R := ℚ) (M := K)).ne'
  let W i (v : InfinitePlace K) := smoothBump (v (x i:K)/t)
  have bound i v : 0 ≤ W i v ∧ W i v ≤ Real.exp 1 := shiftBump_bound (div_nonneg (apply_nonneg ..) pt.le)
  have row i : 0 ≤ ∏ v, W i v := Finset.prod_nonneg fun v _ ↦ (bound i v).1
  refine ⟨Finset.prod_nonneg fun i _ ↦ row i,?_,?_⟩
  · have boundRow i : (∏ v, W i v) ≤ (Real.exp 1)^Fintype.card (InfinitePlace K) := by
      simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun v _ ↦ (bound i v).1) (fun v _ ↦ (bound i v).2)
    change (∏ i, ∏ v, W i v) ≤ ((Real.exp 1)^Fintype.card (InfinitePlace K))^n
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ ↦ row i) (fun i _ ↦ boundRow i)
  · intro nz
    refine ⟨fun i ↦ (x i).isIntegral_coe,fun i v ↦ ?_⟩
    have rownz : (∏ v, W i v) ≠ 0 := Finset.prod_ne_zero_iff.mp nz i (Finset.mem_univ _)
    have vn : W i v ≠ 0 := Finset.prod_ne_zero_iff.mp rownz v (Finset.mem_univ _)
    have lt : v (x i:K)/t < 2 := by
      by_contra h
      exact vn (by simp [W,smoothBump,h])
    exact (pow_le_pow_left₀ (apply_nonneg ..) ((div_lt_iff₀ pt).mp lt).le r).trans_eq
      (by rw [mul_pow,rt])

theorem shiftDiagonal_boxEstimate {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (J : Ideal (𝓞 K)) {B : ℝ} (bp : 0 < B) (S : Finset (Vec (𝓞 K) n))
    (covers : ∀ x, (fun i ↦ (x i : K)) ∈ integralBox K n ((2:ℝ)^finrank ℚ K*B) → x ∈ S) :
    let M := ((Real.exp 1)^Fintype.card (InfinitePlace K))^n
    |corr F J B 0| ≤ M^2 * (((S.filter (fun x ↦ eval x F ∈ J)).card:ℝ) + S.card*((J.absNorm:ℝ)⁻¹)^2) := by
  classical
  intro M
  let W := boxWeight (K := K) (n := n) B
  let a := (J.absNorm:ℝ)⁻¹
  let g (x : Vec (𝓞 K) n) : ℝ := (if eval x F ∈ J then 1 else 0)-a
  let h (x : Vec (𝓞 K) n) := W x^2*g x^2
  have norm : corr F J B 0 = ∑ x ∈ S, h x := by
    change (∑ᶠ x, W (x+0)*W x*g (x+0)*g x) = _
    simp only [add_zero,show ∀ x, W x*W x*g x*g x = h x by intro x; dsimp only [h]; ring]
    apply finsum_eq_sum_of_support_subset
    intro x hx
    apply covers x ((shiftBoxWeight_bounds bp x).2.2 ?_)
    intro z
    exact hx (by simp [h,show W x = 0 from z])
  rw [norm,abs_of_nonneg (Finset.sum_nonneg (fun x _ ↦ mul_nonneg (sq_nonneg (W x)) (sq_nonneg (g x))))]
  have each (x) : h x ≤ M^2*((if eval x F ∈ J then (1:ℝ) else 0)+a^2) := by
    have bw := shiftBoxWeight_bounds bp x
    apply mul_le_mul (pow_le_pow_left₀ bw.1 bw.2.1 2) _ (sq_nonneg _) (sq_nonneg _)
    dsimp only [g]
    have pa : 0 ≤ a := inv_nonneg.mpr (Nat.cast_nonneg _)
    split <;> ring_nf <;> linarith
  apply (Finset.sum_le_sum (fun x (_ : x ∈ S) ↦ each x)).trans_eq
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_filter]
  simp [a]

/-- The exact zeros in the original relative-width box that enter shift-prime
averaging. The constant is uniform in the geometrically integral cubic. -/
@[expose] def ShiftExactCubicCounts : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 4 ≤ n →
    ∃ C > (0:ℝ), ∀ (F : Poly K n), geoForm 3 F → ∀ B ≥ (1:ℝ),
      CardBound (zeroBox F B) (C*B^((n:ℝ)-3/2))

/-- At relative width T, BCK and summation over scalar multiples give
a uniform O(T^(n-3/2)) bound for the exact zeros. This leaves room
for the factor Q=B^(6/5) in the prime-averaged diagonal. -/
theorem shiftExactCubic_count (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 4 ≤ n) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n), geoForm 3 F → ∀ B ≥ (1:ℝ),
      CardBound (zeroBox F B) (C*B^((n:ℝ)-3/2)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨a,κ,ha,_,published⟩ := pub K m (by omega)
  obtain ⟨b,hb,logs⟩ := logPower_height_bound κ (by norm_num : (0:ℝ) < 1/8)
  let u : ℝ := (m+1:ℕ)-7/4
  have hu : 1 ≤ u := by
    dsimp only [u]
    push_cast
    linarith [show (3:ℝ) ≤ m by exact_mod_cast (by omega : 3 ≤ m)]
  obtain ⟨C,hC,cone⟩ := coneBox_of_projectiveCount K (m+1) u (a*b) (1/8) hu (by positivity) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro F geo B big
  have result := cone F 3 geo.1 (by
    intro T hT
    have pt : 0 < T := by linarith
    have t1 : 1 ≤ T := by linarith
    have rt : 8/5 ≤ Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg (3:ℝ)]
    have frac : 2/Real.sqrt 3 ≤ 5/4 := (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).mpr (by linarith)
    apply ((published F 3 T geo.1 geo.irreducible hT).2 rfl).weaken
    calc
      _ ≤ a*T^((m:ℝ)-2+2/Real.sqrt 3)*(b*T^(1/8:ℝ)) :=
        mul_le_mul_of_nonneg_left (logs T hT) (by positivity)
      _ = a*b*T^(((m:ℝ)-2+2/Real.sqrt 3)+1/8) := by
        rw [Real.rpow_add pt ((m:ℝ)-2+2/Real.sqrt 3)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le t1
        (by dsimp only [u]; push_cast; linarith)) (by positivity)) B big
  convert result using 1
  congr 2
  dsimp only [u]
  ring

theorem shiftExactCubicCounts_of_published (pub : Claim.publishedCounting) : ShiftExactCubicCounts :=
  shiftExactCubic_count pub

/-- The value tested at the large prime is the value of the given
integral equation itself. Its norm has a polynomial bound in the
original box, uniformly for the permitted coefficients. -/
theorem shiftCubic_valueNorm (K : Type) [Field K] [NumberField K] (n : ℕ) (A D : ℝ)
    (hA : 1 ≤ A) (hD : 1 ≤ D) :
    ∃ H ≥ (1:ℝ), ∀ B ≥ (2:ℝ), ∀ F : Poly (𝓞 K) n,
      let f := MvPolynomial.map (algebraMap (𝓞 K) K) F
      f.IsHomogeneous 3 → largeCoefficients f (A*B^(19/25:ℝ)) →
      ∀ x : Vec (𝓞 K) n, (fun i ↦ (x i : K)) ∈ integralBox K n (D*B) →
        ((Ideal.span {eval x F}).absNorm:ℝ) ≤ B^H := by
  let r := finrank ℚ K
  let m : ℝ := (n+3-1).choose 3
  obtain ⟨H,one,cap⟩ := constant_times_power_bound ((m*A*D^3)^r) (↑(4*r) :ℝ)
  refine ⟨H,one,?_⟩
  intro B big F f hom coeff x box
  have bo : 1 ≤ B := by linarith
  have bp : 0 < B := zero_lt_one.trans_le bo
  have ca := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow bo (by norm_num : (0:ℝ) ≤ 19/25))
  have widen : A*B^(19/25:ℝ) ≤ A*B := mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (19/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one B))
    (zero_le_one.trans hA)
  have val := homogeneousEval_house hom (show 0 ≤ A*B by positivity) (show 0 ≤ (D*B)^3 by positivity)
    (fun e he ↦ (HouseBound.of_width (coeff e he) ca).mono widen) (fun i ↦ (x i:K))
    (fun i ↦ HouseBound.of_width ⟨box.1 i,box.2 i⟩ (one_le_mul_of_one_le_of_one_le hD bo))
  have eq : ((eval x F : 𝓞 K):K) = eval (fun i ↦ (x i:K)) f := MvPolynomial.map_eval _ _ _
  change HouseBound _ (m*(A*B)*(D*B)^3) at val
  have pm : 0 ≤ m := Nat.cast_nonneg _
  have size := norm_le_relativeWidth (by positivity) (eval x F) (eq.symm ▸ val.relativeWidth)
  apply size.trans
  calc
    _ = (m*A*D^3)^r * B^(4*r) := by rw [pow_mul,← mul_pow]; congr 1; ring
    _ ≤ B^H := by simpa only [Real.rpow_natCast] using cap B big

end DimensionGrowth
