/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeSiegel
public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.IdealShifts
public import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The product bound for the lattice of normals to a projective point.
A single balanced equation takes few integral values on a large grid.
All its fibres satisfy the translated packing estimate. -/

public noncomputable section
open NumberField Module
open scoped BigOperators Matrix

namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem integralDot_width {a x : Vec K m} {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B)
    (ha : a ∈ integralBox K m H) (hx : x ∈ integralBox K m B) :
    integralWidth (a ⬝ᵥ x) ((m : ℝ) ^ finrank ℚ K * H * B) := by
  classical
  refine ⟨(integralClosure ℤ K).sum_mem fun i _ ↦ (integralClosure ℤ K).mul_mem (ha.1 i) (hx.1 i), ?_⟩
  intro v
  let d := finrank ℚ K
  let R := (H * B) ^ ((d : ℝ)⁻¹)
  have hR : 0 ≤ R := Real.rpow_nonneg (mul_nonneg hH hB) _
  have eq : R ^ d = H * B := Real.rpow_inv_natCast_pow (mul_nonneg hH hB) finrank_pos.ne'
  have term (i) : v (a i * x i) ≤ R := by
    apply le_of_pow_le_pow_left₀ (n := d) finrank_pos.ne' hR
    rw [map_mul, mul_pow, eq]
    exact mul_le_mul (ha.2 i v) (hx.2 i v) (pow_nonneg (apply_nonneg ..) _) hH
  have le : v (a ⬝ᵥ x) ≤ (m : ℝ) * R :=
    (v.val.sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ term i).trans_eq (by simp))
  exact (pow_le_pow_left₀ (apply_nonneg v _) le d).trans_eq (by rw [mul_pow, eq, mul_assoc])

/-- Above every minimum, all the factors in the translated packing bound
are active. The comparison is uniform in the centre. -/
theorem translatedBox_above_minima (U : Submodule K (Vec K m)) (x : Vec K m) {T : ℝ}
    (hT : 1 ≤ T) (above : ∀ i : Fin (finrank K U), relMinimum U (i.val + 1) ≤ T) :
    CardBound (translateSet U x ∩ integralBox K m T)
      ((((8 : ℝ) ^ finrank ℚ K) ^ m) *
        (T ^ finrank K U / ∏ i : Fin (finrank K U), relMinimum U (i.val + 1))) := by
  have active (i : Fin (finrank K U)) : max 1 (T / relMinimum U (i.val + 1)) =
      T / relMinimum U (i.val + 1) := max_eq_right ((one_le_div
        (zero_lt_one.trans_le (relMinimum_one_le U (by omega) i.isLt))).mpr (above i))
  simpa only [active, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using translatedBox_minima U x T hT

/-- For a nonzero normal a, the relative minima of its kernel satisfy
∏ μᵢ ≪ H_K(a). The constant is chosen before the equation. -/
theorem hyperplaneMinima_le_normalHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ a : Vec K (n + 1), a ≠ 0 →
      let U := LinearMap.ker (dotProductEquiv K (Fin (n + 1)) a)
      (∏ i : Fin (finrank K U), relMinimum U (i.val + 1)) ≤ C * Height.mulHeight a := by
  classical
  let d := finrank ℚ K
  let b := (Module.finBasis ℤ (𝓞 K)).reindex (finCongr (RingOfIntegers.rank K))
  obtain ⟨c, hc, grid⟩ := idealBox_shifts b
  obtain ⟨A, hA, balance⟩ := balancedIntegralTuple K
  let D := ((8 : ℝ) ^ d) ^ (n + 1)
  let C := (3 : ℝ) ^ d * ((n + 1 : ℕ) : ℝ) ^ d * A * c * D * c ^ n
  have cpos := zero_lt_one.trans_le hc
  have Apos := zero_lt_one.trans_le hA
  have Dpos : 0 < D := by dsimp [D]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro a ha
  let f := dotProductEquiv K (Fin (n + 1)) a
  let U := LinearMap.ker f
  let M := ∏ i : Fin (finrank K U), relMinimum U (i.val + 1)
  change M ≤ C * Height.mulHeight a
  have hr : finrank K U = n := by
    have h := f.finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr ha)
    simpa only [Module.finrank_fin_fun, Nat.add_right_cancel_iff] using h
  have hM : 0 < M := Finset.prod_pos fun i _ ↦
    zero_lt_one.trans_le (relMinimum_one_le U (by omega) i.isLt)
  obtain ⟨T, hT, span⟩ := integralBoxSpan_exhausts U
  let W := c * T
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le hc hT
  have above (i : Fin (finrank K U)) : relMinimum U (i.val + 1) ≤ W := by
    apply (relMinimum_le_of_rank U (zero_le_one.trans hT) (j := i.val + 1) (by rw [span]; exact i.isLt)).trans
    exact le_mul_of_one_le_left (zero_le_one.trans hT) hc
  have pack (x : Vec K (n + 1)) : CardBound (translateSet U x ∩ integralBox K (n + 1) W)
      (D * (W ^ n / M)) := by
    have h := translatedBox_above_minima U x hW above
    change CardBound _ (D * (W ^ finrank K U / M)) at h
    rwa [hr] at h
  obtain ⟨s, hs⟩ := balance (n + 1) a ha
  let H := A * Height.mulHeight a
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hA (Height.one_le_mulHeight _)
  obtain ⟨G, h0, size, diff⟩ := grid (n + 1) ⊤ top_ne_bot T hT
  have hG : T ^ (n + 1) ≤ (G.card : ℝ) := by simpa using size
  let lift (z : Vec (𝓞 K) (n + 1)) : Vec K (n + 1) := fun i ↦ z i
  have inj : Function.Injective lift := fun _ _ h ↦ funext fun i ↦ Subtype.ext (congrFun h i)
  have box (z) (hz : z ∈ G) : lift z ∈ integralBox K (n + 1) W := by
    refine ⟨fun i ↦ (z i).property, fun i v ↦ ?_⟩
    simpa only [Pi.zero_apply, sub_zero] using (diff z hz 0 h0 i).2.2 v
  let value (z : Vec (𝓞 K) (n + 1)) := (s : K) * f (lift z)
  let Q := ((n + 1 : ℕ) : ℝ) ^ d * H * W
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast Nat.succ_pos n)) hH) hW
  let Y := G.image value
  have vals : CardBound {t : K | integralWidth t Q} ((3 : ℝ) ^ d * Q) := integralWidth_card K Q hQ
  have values : (Y.card : ℝ) ≤ (3 : ℝ) ^ d * Q := by
    have subset : (Y : Set K) ⊆ {t | integralWidth t Q} := by
      intro t ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      have eq : value z = (s • a) ⬝ᵥ lift z := (smul_dotProduct (s : K) a (lift z)).symm
      rw [eq]
      exact integralDot_width (zero_le_one.trans hH) (zero_le_one.trans hW) hs (box z hz)
    exact (Nat.cast_le.mpr ((Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard subset vals.1) :
      Y.card ≤ _)).trans vals.2
  have fibre (t : K) (ht : t ∈ Y) :
      (((G.filter fun z ↦ value z = t).card : ℕ) : ℝ) ≤ D * (W ^ n / M) := by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp ht
    let F := G.filter fun z ↦ value z = t
    have maps : (F : Set _).MapsTo lift (translateSet U (lift x) ∩ integralBox K (n + 1) W) := by
      intro z hz
      obtain ⟨hg, eq⟩ := Finset.mem_filter.mp hz
      refine ⟨?_, box z hg⟩
      change f (lift z - lift x) = 0
      rw [map_sub, sub_eq_zero]
      exact mul_left_cancel₀ s.ne_zero (eq.trans hx.symm)
    have count := Set.ncard_le_ncard_of_injOn lift maps inj.injOn (pack (lift x)).1
    rw [Set.ncard_coe_finset] at count
    exact (Nat.cast_le.mpr count).trans (pack (lift x)).2
  have total : T ^ (n + 1) ≤ (3 ^ d * Q) * (D * (W ^ n / M)) := calc
    _ ≤ (G.card : ℝ) := hG
    _ = ∑ t ∈ Y, (((G.filter fun z ↦ value z = t).card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image value G
    _ ≤ ∑ _t ∈ Y, D * (W ^ n / M) := Finset.sum_le_sum fibre
    _ = (Y.card : ℝ) * (D * (W ^ n / M)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right values
      (mul_nonneg Dpos.le (div_nonneg (pow_nonneg (zero_le_one.trans hW) _) hM.le))
  rw [← mul_div_assoc, ← mul_div_assoc] at total
  have cleared := (le_div_iff₀ hM).mp total
  apply (mul_le_mul_iff_right₀ (pow_pos (zero_lt_one.trans_le hT) (n + 1))).mp
  calc
    T ^ (n + 1) * M ≤ (3 ^ d * Q) * (D * W ^ n) := cleared
    _ = T ^ (n + 1) * (C * Height.mulHeight a) := by
      dsimp only [Q, H, W, C]
      rw [mul_pow, pow_succ T]
      ring

/-- The signed maximal minors of a hyperplane basis give a normal
whose relative height is at most the full Plücker height. -/
theorem hyperplane_exists_normal {n : ℕ} (U : Submodule K (Vec K (n + 1))) (hr : finrank K U = n) :
    ∃ a : Vec K (n + 1), a ≠ 0 ∧ LinearMap.ker (dotProductEquiv K _ a) = U ∧
      Height.mulHeight a ≤ planeHeight U := by
  classical
  let b := (Module.finBasis K U).reindex (finCongr hr)
  let v (i : Fin n) : Vec K (n + 1) := b i
  have hi : LinearIndependent K v := b.linearIndependent.map' U.subtype U.ker_subtype
  have hs : Submodule.span K (Set.range v) = U := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩; exact (b i).property))
    simp only [finrank_span_eq_card hi, Fintype.card_fin, hr, le_refl]
  let minor (c : Fin n → Fin (n + 1)) := (Matrix.of fun i j ↦ v i (c j)).det
  let a (j : Fin (n + 1)) := (-1 : K) ^ j.val * minor j.succAbove
  let mat (x : Vec K (n + 1)) := Matrix.of (Fin.cons x v)
  have det (x) : (mat x).det = a ⬝ᵥ x := by
    rw [Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    change (-1 : K) ^ j.val * x j * minor j.succAbove =
      ((-1 : K) ^ j.val * minor j.succAbove) * x j
    ring
  have nonzero (x) : (mat x).det ≠ 0 ↔ x ∉ U := calc
    _ ↔ IsUnit (mat x) := isUnit_iff_ne_zero.symm.trans (Matrix.isUnit_iff_isUnit_det _).symm
    _ ↔ LinearIndependent K (Fin.cons x v : Fin (n + 1) → _) :=
      Matrix.linearIndependent_row_iff_isUnit.symm
    _ ↔ _ := by rw [linearIndependent_finCons, hs]; simp [hi]
  have proper : U ≠ ⊤ := by
    intro eq
    rw [eq, finrank_top, Module.finrank_fin_fun] at hr
    omega
  obtain ⟨x, hx⟩ := SetLike.exists_notMem_of_ne_top U proper
  refine ⟨a, fun h ↦ (nonzero x).mpr hx (by rw [det, h, zero_dotProduct]), ?_, ?_⟩
  · ext y
    change a ⬝ᵥ y = 0 ↔ y ∈ U
    rw [← det]
    exact not_iff_not.mp (nonzero y)
  · rw [planeHeight_eq_minors U b]
    have height : Height.mulHeight a = Height.mulHeight (fun j : Fin (n + 1) ↦ minor j.succAbove) :=
      Height.mulHeight_eq_of_forall_eq_or_eq_neg fun j ↦ by
        rcases neg_one_pow_eq_or K j.val with h | h <;> simp [a, h]
    exact height.le.trans (Height.mulHeight_comp_le (fun j : Fin (n + 1) ↦ j.succAbove) minor)

/-- The reverse inequality of LATT for every codimension-one subspace
over a fixed number field, in the original Plücker and box conventions. -/
theorem hyperplaneMinima_le_planeHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ U : Submodule K (Vec K (n + 1)), finrank K U = n →
      (∏ i : Fin (finrank K U), relMinimum U (i.val + 1)) ≤ C * planeHeight U := by
  obtain ⟨C, hC, bound⟩ := hyperplaneMinima_le_normalHeight K n
  refine ⟨C, hC, ?_⟩
  intro U hr
  obtain ⟨a, ha, ker, height⟩ := hyperplane_exists_normal U hr
  have h := bound a ha
  dsimp only at h
  rw [ker] at h
  exact h.trans (mul_le_mul_of_nonneg_left height hC.le)

/-- A point in Pⁿ has k independent integral normals with a product of
relative box widths ≪ H_K(a)^(k/n), stated without division of exponents.
In particular n = 5 and k = 2 give the two normal directions in the cubic fourfold count. -/
theorem shortNormalFrame (K : Type) [Field K] [NumberField K] (n k : ℕ) (hk : k ≤ n) :
    ∃ C > (0 : ℝ), ∀ a : Vec K (n + 1), a ≠ 0 →
      ∃ (z : Fin k → Vec K (n + 1)) (R : Fin k → ℝ), LinearIndependent K z ∧
        (∀ i, a ⬝ᵥ z i = 0 ∧ z i ∈ integralBox K (n + 1) (R i)) ∧
        (∏ i, R i) ^ n ≤ C * Height.mulHeight a ^ k := by
  classical
  obtain ⟨c, hc, bound⟩ := hyperplaneMinima_le_normalHeight K n
  refine ⟨((2 : ℝ) ^ k) ^ n * c ^ k, by positivity, ?_⟩
  intro a ha
  let f := dotProductEquiv K (Fin (n + 1)) a
  let U := LinearMap.ker f
  have hr : finrank K U = n := by
    have h := f.finrank_ker_add_one_of_ne_zero ((dotProductEquiv K _).map_ne_zero_iff.mpr ha)
    simpa only [Module.finrank_fin_fun, Nat.add_right_cancel_iff] using h
  obtain ⟨b, width⟩ := relativeMinimumBasis U
  let e := Fin.castLE (hk.trans_eq hr.symm)
  let z (i : Fin k) : Vec K (n + 1) := b (e i)
  let L (i : Fin k) := relMinimum U (i.val + 1)
  let M := ∏ i : Fin (finrank K U), relMinimum U (i.val + 1)
  have independent := b.linearIndependent.map' U.subtype U.ker_subtype
  refine ⟨z, fun i ↦ 2 * L i, independent.comp e (Fin.castLE_injective _),
    fun i ↦ ⟨(b (e i)).property, width (e i)⟩, ?_⟩
  have firstMinima : (∏ i, L i) ^ n ≤ M ^ k := by
    have dim : finrank K U = k + (n - k) := by omega
    simpa only [show k + (n - k) = n by omega] using minimaPrefix_pow_le U dim
  have hM : 0 ≤ M := Finset.prod_nonneg fun i _ ↦ zero_le_one.trans (relMinimum_one_le U (by omega) i.isLt)
  have full : M ≤ c * Height.mulHeight a := bound a ha
  rw [Finset.prod_mul_distrib, Fin.prod_const, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (firstMinima.trans ((pow_le_pow_left₀ hM full k).trans_eq (mul_pow ..))) (by positivity)

end DimensionGrowth
