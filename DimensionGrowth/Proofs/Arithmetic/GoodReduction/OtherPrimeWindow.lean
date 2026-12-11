/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.OtherPrimeCertificates
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The prime interval for the original evaluation minors in the strong coefficient-height cutoff.
Truncating its upper end to t/log(3B) costs only log log(3B) in the
Mertens sum. It also allows that same sum to control the rounding errors. -/

public noncomputable section
open NumberField
open scoped BigOperators Classical
namespace DimensionGrowth

variable (K : Type) [Field K] [NumberField K]

private abbrev primes (x : ℝ) := (primesUpTo_finite K x).toFinset

private def weight (I : Ideal (Integers K)) : ℝ := Real.log I.absNorm / I.absNorm

private theorem weight_nonneg (I : Ideal (Integers K)) : 0 ≤ weight K I := by
  by_cases h : I.absNorm = 0
  · simp [weight,h]
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
      (Nat.cast_nonneg _)

private theorem weight_le_one (I : Ideal (Integers K)) : weight K I ≤ 1 := by
  by_cases h : I.absNorm = 0
  · simp [weight,h]
  · have pos : (0:ℝ) < I.absNorm := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    exact (div_le_one pos).mpr (by linarith [Real.log_le_sub_one_of_pos pos])

private theorem primes_mono {x y : ℝ} (h : x ≤ y) : primes K x ⊆ primes K y := by
  intro I hI
  obtain ⟨nz,hp,sz⟩ := (primesUpTo_finite K x).mem_toFinset.mp hI
  exact (primesUpTo_finite K y).mem_toFinset.mpr ⟨nz,hp,sz.trans h⟩

private theorem mass_mono {x y : ℝ} (h : x ≤ y) :
    ∑ I ∈ primes K x, weight K I ≤ ∑ I ∈ primes K y, weight K I :=
  Finset.sum_le_sum_of_subset_of_nonneg (primes_mono K h) (fun I _ _ ↦ weight_nonneg K I)

/-- Extend the cumulative estimate to bounded cutoffs. This includes
positive cutoffs below one that can occur after truncating the interval. -/
private theorem cumulative_mass (hP : Claim.primeIdealEstimates) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 0 < x →
      Real.log x - C ≤ ∑ I ∈ primes K x, weight K I ∧
      ∑ I ∈ primes K x, weight K I ≤ Real.log (max 1 x) + C := by
  obtain ⟨_,c,x₀,_,est⟩ := hP K
  let X := max 1 x₀
  let C := 1 + |c| + Real.log X
  have hX : 1 ≤ X := le_max_left ..
  have hlog := Real.log_nonneg hX
  have full (x : ℝ) (hx : X ≤ x) :
      |(∑ I ∈ primes K x, weight K I) - Real.log x| ≤ c := by
    have hm := (est x ((le_max_right ..).trans hx)).2.2.2
    change |(∑ᶠ I ∈ primesUpTo K x, weight K I) - Real.log x| ≤ c at hm
    rwa [finsum_mem_eq_finite_toFinset_sum _ (primesUpTo_finite K x)] at hm
  refine ⟨C,by dsimp [C]; linarith [abs_nonneg c],?_⟩
  intro x hx
  have small := Real.log_nonneg (le_max_left 1 x)
  have bound := le_abs_self c
  dsimp only [C]
  by_cases large : X ≤ x
  · rw [max_eq_right (hX.trans large)]
    have h := abs_le.mp (full x large)
    constructor <;> linarith
  · have h := (abs_le.mp (full X le_rfl)).2
    have mono := mass_mono K (le_of_not_ge large)
    have low := Real.log_le_log hx (le_of_not_ge large)
    have pos := Finset.sum_nonneg (s := primes K x) (fun I _ ↦ weight_nonneg K I)
    constructor <;> linarith [abs_nonneg c]

/-- For B≥2, write l=log(3B). Uniformly in the nonzero certificate a of
norm at most B^A and in the specified ideal P, choose primes in
(D*l²,t/l]. Their logarithmic mass is log t up to O(log l + 1), their
unweighted log sum is O(t), and their mass is O(l). -/
theorem otherPrime_window (hP : Claim.primeIdealEstimates) (A D : ℝ) (hA : 1 ≤ A) (hD : 1 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (B t : ℝ), 2 ≤ B → 1 ≤ t → t ≤ B^A →
    ∀ (P : Ideal (Integers K)) (a : Integers K), a ≠ 0 →
      ((Ideal.span {a}).absNorm:ℝ) ≤ B^A →
      let l := Real.log (3*B)
      ∃ S : Finset (Ideal (Integers K)),
        (∀ I ∈ S, I ≠ ⊥ ∧ I.IsMaximal ∧ I ≠ P ∧ a ∉ I ∧
          D*l^2 < I.absNorm ∧ (I.absNorm:ℝ) ≤ t/l) ∧
        Real.log t - C*(1+Real.log l) ≤ ∑ I ∈ S, Real.log I.absNorm / I.absNorm ∧
        (∑ I ∈ S, Real.log I.absNorm / I.absNorm) ≤ C*l ∧
        (∑ I ∈ S, Real.log I.absNorm) ≤ C*t := by
  obtain ⟨c,hc,mass⟩ := cumulative_mass K hP
  let C := 4+2*c+A+Real.log D
  have hd := Real.log_nonneg hD
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro B t hB ht top P a nz size l
  have bp : 0 < B := by linarith
  have tp : 0 < t := by linarith
  have hl : 1 ≤ l := (by linarith [Real.log_three_gt_d9] : (1:ℝ) ≤ Real.log 3).trans
    (Real.log_le_log (by norm_num) (by linarith))
  have lp : 0 < l := by linarith
  have dpos : 0 < D := by linarith
  have logl := Real.log_nonneg hl
  let L := D*l^2
  let U := t/l
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hl)
  have up : 0 < U := div_pos tp lp
  have ut : U ≤ t := div_le_self tp.le hl
  let F := primes K U
  let T := F.filter (fun I ↦ L < (I.absNorm:ℝ))
  let G := T.filter (fun I ↦ a ∉ I)
  let S := G.erase P
  have memF (I) (h : I ∈ F) := (primesUpTo_finite K U).mem_toFinset.mp h
  have memT (I) (h : I ∈ T) := Finset.mem_filter.mp h
  have memG (I) (h : I ∈ G) := Finset.mem_filter.mp h
  have memS (I) (h : I ∈ S) := Finset.mem_erase.mp h
  have small : (∑ I ∈ F.filter (fun I ↦ ¬ L < (I.absNorm:ℝ)), weight K I) ≤
      ∑ I ∈ primes K L, weight K I := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun I _ _ ↦ weight_nonneg K I)
    intro I h
    obtain ⟨hF,sz⟩ := Finset.mem_filter.mp h
    exact (primesUpTo_finite K L).mem_toFinset.mpr ⟨(memF I hF).1,(memF I hF).2.1,le_of_not_gt sz⟩
  have splitF := F.sum_filter_add_sum_filter_not (fun I ↦ L < (I.absNorm:ℝ)) (weight K)
  have splitT := T.sum_filter_add_sum_filter_not (fun I ↦ a ∈ I) (weight K)
  have cert := certificate_primeLogLoss T a nz (sq_pos_of_pos lp) (fun I h ↦ by
    obtain ⟨hF,big⟩ := memT I h
    exact ⟨(memF I hF).2.1.isMaximal (memF I hF).1,
      (le_mul_of_one_le_left (sq_nonneg l) hD).trans big.le⟩)
  have np : 0 < (((Ideal.span {a}).absNorm):ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp nz)))
  have alog := Real.log_le_log np size
  rw [Real.log_rpow bp] at alog
  have lb : Real.log B ≤ l := Real.log_le_log bp (by linarith)
  have bad : (∑ I ∈ T.filter (fun I ↦ a ∈ I), weight K I) ≤ A := by
    refine cert.trans ((div_le_iff₀ (sq_pos_of_pos lp)).mpr ?_)
    refine alog.trans (mul_le_mul_of_nonneg_left (lb.trans ?_) (by linarith))
    nlinarith [mul_nonneg lp.le (sub_nonneg.mpr hl)]
  have erase : (∑ I ∈ G, weight K I) ≤ (∑ I ∈ S, weight K I) + 1 := by
    by_cases hp : P ∈ G
    · rw [← Finset.add_sum_erase G (weight K) hp]
      linarith [weight_le_one K P]
    · simp only [S,Finset.erase_eq_of_notMem hp]; linarith
  have sub : S ⊆ F := fun I h ↦ (memT I (memG I (memS I h).2).1).1
  have lower := (mass U up).1
  have upper := (mass L (by linarith)).2
  rw [max_eq_right hL,show Real.log L = Real.log D + 2*Real.log l by
    rw [show L = D*l^2 from rfl,Real.log_mul dpos.ne' (pow_pos lp 2).ne',Real.log_pow]; norm_num] at upper
  rw [show Real.log U = Real.log t - Real.log l from Real.log_div tp.ne' lp.ne'] at lower
  have mtop : (∑ I ∈ S, weight K I) ≤ C*l := by
    have h := (mass U up).2
    have b := Real.log_le_log tp top
    rw [Real.log_rpow bp] at b
    have lu := Real.log_le_log (zero_lt_one.trans_le (le_max_left 1 U)) (max_le ht ut)
    have subMass := Finset.sum_le_sum_of_subset_of_nonneg sub (fun I _ _ ↦ weight_nonneg K I)
    have cl : c ≤ c*l := le_mul_of_one_le_right (by linarith) hl
    have co : A+c ≤ C := by dsimp [C]; linarith
    linarith [mul_le_mul_of_nonneg_left lb (show 0 ≤ A by linarith),
      mul_le_mul_of_nonneg_right co lp.le]
  refine ⟨S,?_,?_,mtop,?_⟩
  · intro I hi
    obtain ⟨ne,hG⟩ := memS I hi
    obtain ⟨hT,ha⟩ := memG I hG
    obtain ⟨hF,lo⟩ := memT I hT
    obtain ⟨nI,prime,upI⟩ := memF I hF
    exact ⟨nI,prime.isMaximal nI,ne,ha,lo,upI⟩
  · change Real.log t - C*(1+Real.log l) ≤ ∑ I ∈ S, weight K I
    change (∑ I ∈ T, _) + _ = ∑ I ∈ F, _ at splitF
    change _ + (∑ I ∈ G, _) = ∑ I ∈ T, _ at splitT
    have extra := mul_le_mul_of_nonneg_right (show 3 ≤ C by dsimp [C]; linarith) logl
    dsimp only [C] at *
    linarith
  · have term (I) (h : I ∈ S) : Real.log I.absNorm ≤ U * weight K I := by
      have pos : (0:ℝ) < I.absNorm := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
        (mt Ideal.absNorm_eq_zero_iff.mp (memF I (sub h)).1))
      calc
        _ = (I.absNorm:ℝ)*weight K I := by dsimp [weight]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (memF I (sub h)).2.2 (weight_nonneg K I)
    have total := Finset.sum_le_sum term
    rw [← Finset.mul_sum] at total
    exact total.trans ((mul_le_mul_of_nonneg_left mtop up.le).trans_eq (by dsimp [U]; field_simp))

end DimensionGrowth
