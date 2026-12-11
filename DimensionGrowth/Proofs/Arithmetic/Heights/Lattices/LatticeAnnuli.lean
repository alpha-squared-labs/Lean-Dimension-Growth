/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.TraceFrequencies

/-! Actual coordinate counts on the annuli used after Poisson summation. -/

public noncomputable section
open NumberField
open scoped nonZeroDivisors

namespace DimensionGrowth

open scoped Classical in
/-- The image of a scalar coordinate after reduction has at most as many
elements as the allowed scalar lifts. -/
theorem coordinateImage_card {α γ κ : Type*} (F : Finset α) (u : α → γ) (g : γ → κ)
    {S : Set γ} {X : ℝ} (hS : CardBound S X) (hu : ∀ z ∈ F, u z ∈ S) :
    ((F.image (fun z ↦ g (u z))).card : ℝ) ≤ X := by
  have hcard : (F.image u).card ≤ hS.1.toFinset.card :=
    Finset.card_le_card (Finset.image_subset_iff.mpr (fun z hz ↦ hS.1.mem_toFinset.mpr (hu z hz)))
  change ((F.image (g ∘ u)).card : ℝ) ≤ X
  rw [← Finset.image_image]
  exact (show (((F.image u).image g).card:ℝ) ≤ hS.1.toFinset.card by
    exact_mod_cast Finset.card_image_le.trans hcard).trans (by
      simpa only [← Set.ncard_eq_toFinset_card] using hS.2)

private theorem cardBound_mono {α : Type*} {S T : Set α} {X Y : ℝ}
    (h : CardBound T X) (hS : S ⊆ T) (hX : X ≤ Y) : CardBound S Y :=
  ⟨h.1.subset hS, (show (S.ncard:ℝ) ≤ T.ncard by exact_mod_cast Set.ncard_le_ncard hS h.1).trans
    (h.2.trans hX)⟩

private theorem packing_scale {c A p z : ℝ} (hc : 0 ≤ c) (hA : 1 ≤ A) (hp : 1 ≤ p)
    (hz : z ≤ A*p) : c*max 1 z ≤ (c*A)*p := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (max_le (one_le_mul_of_one_le_of_one_le hA hp) hz) hc

/-- Uniform in both ideals and the scales. On a trace-coordinate ball of
radius R/t there are O(R^[K:ℚ] L) frequencies and O(R^[K:ℚ]) lifts in each
fixed inverse-different coset. Original displacements have O(L) choices.
Here t^[K:ℚ] = B, N(P)L ≥ B, and N(Q) ≤ 2BL. -/
theorem arithmeticAnnulus_packing {K : Type} [Field K] [NumberField K] {r : ℕ}
    (b : Module.Basis (Fin r) ℤ (𝓞 K)) (M : ℝ) (hM : 1 ≤ M) :
    let d := Module.finrank ℚ K
    let D := FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (P Q : Ideal (𝓞 K)) (B L R t : ℝ),
      P ≠ ⊥ → Q ≠ ⊥ → 1 ≤ B → 1 ≤ L → 1 ≤ R → 0 < t → t^d = B →
      B ≤ (P.absNorm:ℝ)*L → (Q.absNorm:ℝ) ≤ 2*B*L →
      let coords := fun z : K ↦ ∀ j, (|(Algebra.trace ℚ K (z*(b j:K)))|:ℚ) ≤ R/t
      CardBound {x : 𝓞 K | x ∈ P ∧ integralWidth (x:K) (M*B)} (A*L) ∧
      CardBound {z : K | z ∈ dualIdeal Q ∧ coords z} (A*(R^d*L)) ∧
      ∀ u : K, CardBound {z : K | z-u ∈ D ∧ coords z} (A*R^d) := by
  classical
  intro d D
  obtain ⟨C, hC, hwidth⟩ := archimedeanWidth_of_traceCoordinates b
  let H := C^d
  let N : ℝ := (differentIdeal ℤ (𝓞 K)).absNorm
  let D₀ : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 D (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
  let N₀ : ℝ := FractionalIdeal.absNorm D
  have hN₀ : 0 < N₀ := by
    dsimp only [N₀]
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg D)
      (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp D₀.ne_zero))
  let A := max M (max (2*H*N) (H/N₀))
  have hAM : M ≤ A := le_max_left ..
  have hA := hM.trans hAM
  have hAQ : 2*H*N ≤ A := (le_max_left ..).trans (le_max_right ..)
  have hAD : H/N₀ ≤ A := (le_max_right ..).trans (le_max_right ..)
  have hH : 0 ≤ H := pow_nonneg (zero_le_one.trans hC) _
  have hc : 0 ≤ (3:ℝ)^d := by positivity
  refine ⟨3^d*A, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hA, ?_⟩
  intro P Q B L R t hP hQ hB hL hR ht htB hPL hQN coords
  have hB0 := zero_lt_one.trans_le hB
  have hR0 : 0 ≤ R^d := pow_nonneg (zero_le_one.trans hR) _
  have hR1 : 1 ≤ R^d := one_le_pow₀ hR
  let Z := H*R^d/B
  have hZ : 0 ≤ Z := div_nonneg (mul_nonneg hH hR0) hB0.le
  have hz (z : K) (h : coords z) (v : InfinitePlace K) : (v z)^d ≤ Z := calc
    _ ≤ (C*(R/t))^d := pow_le_pow_left₀ (apply_nonneg ..)
      (hwidth z (R/t) (div_nonneg (zero_le_one.trans hR) ht.le) h v) _
    _ = _ := by rw [mul_pow, div_pow, htB]; dsimp only [Z, H]; ring
  have hPN : 0 < (P.absNorm:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hP)
  have hpackP := idealCosetWidth_card P hP 0 (M*B) (mul_nonneg (zero_le_one.trans hM) hB0.le)
  refine ⟨cardBound_mono hpackP (by simp) (packing_scale hc hA hL ?_), ?_, ?_⟩
  · apply (div_le_iff₀ hPN).mpr
    calc
      _ ≤ M*(P.absNorm*L) := mul_le_mul_of_nonneg_left hPL (zero_le_one.trans hM)
      _ ≤ A*(P.absNorm*L) := mul_le_mul_of_nonneg_right hAM (by positivity)
      _ = _ := by ring
  · refine cardBound_mono (traceDualCoordinate_card Q hQ Z hZ) ?_ ?_
    · exact fun z h ↦ ⟨h.1, hz z h.2⟩
    apply packing_scale hc hA (one_le_mul_of_one_le_of_one_le hR1 hL)
    calc
      Z*Q.absNorm*N ≤ Z*(2*B*L)*N := by gcongr
      _ = (2*H*N)*(R^d*L) := by dsimp only [Z]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hAQ (mul_nonneg hR0 (zero_le_one.trans hL))
  · intro u
    refine cardBound_mono (fractionalIdealCosetWidth_card D₀ u Z hZ) ?_ ?_
    · exact fun z h ↦ ⟨h.1, hz z h.2⟩
    apply packing_scale hc hA hR1
    change Z/N₀ ≤ A*R^d
    calc
      _ ≤ (H*R^d)/N₀ := div_le_div_of_nonneg_right (div_le_self (mul_nonneg hH hR0) hB) hN₀.le
      _ = (H/N₀)*R^d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAD hR0

/-- The prime intervals of the two-prime differencing estimate supply all norm comparisons used in
differencing and Poisson summation. Once B exceeds the box's diameter
constant, two lifts in the same P-coset cannot agree modulo Q. -/
theorem twoPrime_dyadic_scales {K : Type} [Field K] [NumberField K]
    {P Q : Ideal (𝓞 K)} {B θ M : ℝ} (hB : 0 < B)
    (hp : P ∈ primeDyad K (B^(1-θ))) (hq : Q ∈ primeDyad K (B^(1+θ))) (hne : P ≠ Q)
    (hlarge : 2^(Module.finrank ℚ K)*M < B) :
    let L := B^θ
    IsCoprime P Q ∧ B ≤ (P.absNorm:ℝ)*L ∧ (P.absNorm:ℝ)*L ≤ 2*B ∧
      B*L ≤ (Q.absNorm:ℝ) ∧ (Q.absNorm:ℝ) ≤ 2*B*L ∧
      2^(Module.finrank ℚ K)*(M*B) < (P.absNorm:ℝ)*Q.absNorm := by
  intro L
  have hL : 0 < L := Real.rpow_pos_of_pos hB _
  obtain ⟨hP, hp', hpmin, hpmax⟩ := hp
  obtain ⟨hQ, hq', hqmin, hqmax⟩ := hq
  rw [Real.rpow_sub hB, Real.rpow_one] at hpmin hpmax
  rw [Real.rpow_add hB, Real.rpow_one] at hqmin hqmax
  have hpl : B ≤ (P.absNorm:ℝ)*L := (div_le_iff₀ hL).mp hpmin
  refine ⟨Ideal.isCoprime_iff_sup_eq.mpr ((hp'.isMaximal hP).coprime_of_ne (hq'.isMaximal hQ) hne),
    hpl, (le_div_iff₀ hL).mp (by simpa only [mul_div_assoc] using hpmax),
    hqmin, by simpa only [mul_assoc] using hqmax, ?_⟩
  calc
    _ = (2^(Module.finrank ℚ K)*M)*B := by ring
    _ < B*B := mul_lt_mul_of_pos_right hlarge hB
    _ ≤ (P.absNorm*L)*B := mul_le_mul_of_nonneg_right hpl hB.le
    _ = P.absNorm*(B*L) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hqmin (Nat.cast_nonneg _)

end DimensionGrowth
