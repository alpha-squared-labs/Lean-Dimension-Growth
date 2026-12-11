/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.SectionFirstColumnData
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionFrameMoment

/-! Average the restricted-equation height over all four columns in an
original frame box, including first columns on the cubic. -/

public noncomputable section
open NumberField Module MvPolynomial
namespace DimensionGrowth

private theorem threeIntegralColumns_card {K : Type} [Field K] [NumberField K] {m : ℕ}
    (Y : Finset (Fin 3 → Vec (𝓞 K) m)) (L : Fin 3 → ℝ) (unit : ∀ i, 1 ≤ L i)
    (box : ∀ y ∈ Y, ∀ i j, integralWidth (y i j:K) (L i)) :
    (Y.card:ℝ) ≤ (((3:ℝ)^finrank ℚ K)^m)^3 * (∏ i, L i)^m := by
  let c := (3:ℝ)^finrank ℚ K
  have scalar (i) : CardBound {t : 𝓞 K | integralWidth (t:K) (L i)} (c*L i) := by
    simpa only [sub_zero, Submodule.mem_top, true_and, Ideal.absNorm_top, Nat.cast_one, div_one,
      max_eq_right (unit i)] using idealCosetWidth_card (⊤ : Ideal (𝓞 K)) top_ne_bot 0 (L i) (zero_le_one.trans (unit i))
  have bounds := CardBound.pi (fun i ↦ CardBound.pi (fun _ : Fin m ↦ scalar i))
  have count := (Nat.cast_le.mpr (Set.ncard_le_ncard (s := (Y : Set _)) (fun y hy ↦ box y hy) bounds.1)).trans bounds.2
  change (Y.card:ℝ) ≤ (c^m)^3 * (∏ i, L i)^m
  simpa only [Set.ncard_coe_finset, Fin.prod_const, Finset.prod_pow, Finset.prod_mul_distrib, mul_pow, ← pow_mul,
    Nat.mul_comm 3 m] using count

private theorem integralMatrixMoment (K : Type) [Field K] [NumberField K] (n : ℕ)
    {α η : ℝ} (hα : 0 < α) (small : α < 1/3) (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ F : Poly K (n+1), F.IsHomogeneous 3 → F ≠ 0 →
      ∀ (J : ℝ) (L : Fin 3 → ℝ), 1 ≤ J → (∀ i, J ≤ L i) →
      ∀ (X : Finset (Vec (𝓞 K) (n+1))) (Y : Finset (Fin 3 → Vec (𝓞 K) (n+1))),
        (∀ x ∈ X, ∀ j, integralWidth (x j:K) J) → (∀ y ∈ Y, ∀ i j, integralWidth (y i j:K) (L i)) →
        let T := coeffHeight F * J^3
        (∑ x ∈ X, ∑ y ∈ Y, (coeffHeight (restricted F
          (fun i j ↦ (((Fin.cons x y : Fin 4 → Vec (𝓞 K) (n+1)) i j):K))))^(-α)) ≤
          C*T^η*J^(n+1)*(∏ i, L i)^(n+1)*(T^(-α)+J^(-3/4:ℝ)+J⁻¹) := by
  classical
  let θ := η/2
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  obtain ⟨A, hA, model⟩ := sectionCubic_firstColumnData K n hα small hθ
  obtain ⟨c, hc, fixedColumn⟩ := sectionCubic_fixedFirstColumn K n hα small hθ
  let E := c*A^3*A^θ
  let b := (((3:ℝ)^finrank ℚ K)^(n+1))^3
  have epos : 0 ≤ E := by dsimp only [E]; positivity
  have bpos : 0 ≤ b := by dsimp only [b]; positivity
  refine ⟨max 1 (A*b+2*E*A), le_max_left .., ?_⟩
  intro F hom nz J L hJ wide X Y xbox ybox T
  obtain ⟨s, Q, eq, hQ, nQ, grid, data⟩ := model F hom nz
  obtain ⟨norm, count, zeros, moment⟩ := data J hJ X xbox
  let v (x : Vec (𝓞 K) (n+1)) : ℝ := (Ideal.span {eval x Q}).absNorm
  let V := (∏ i, L i)^(n+1)
  let gain := T^(-α)+J^(-3/4:ℝ)+J⁻¹
  let target := T^η*J^(n+1)*V*gain
  let weight (x : Vec (𝓞 K) (n+1)) (y : Fin 3 → Vec (𝓞 K) (n+1)) :=
    (coeffHeight (restricted F (fun i j ↦ (((Fin.cons x y : Fin 4 → Vec (𝓞 K) (n+1)) i j):K))))^(-α)
  let Ysum x := ∑ y ∈ Y, weight x y
  let good := X.filter (fun x ↦ eval x Q ≠ 0)
  let zero := X.filter (fun x ↦ eval x Q = 0)
  have pj := zero_lt_one.trans_le hJ
  have jT : J ≤ T := (le_self_pow₀ hJ (by decide : 3 ≠ 0)).trans
    (le_mul_of_one_le_left (pow_nonneg pj.le _) (Height.one_le_mulHeight _))
  have ht := hJ.trans jT
  have pt := zero_lt_one.trans_le ht
  have pv : 0 ≤ V := pow_nonneg (Finset.prod_nonneg fun i _ ↦ pj.le.trans (wide i)) _
  have gj : J⁻¹ ≤ gain := le_add_of_nonneg_left (add_nonneg (Real.rpow_nonneg pt.le _) (Real.rpow_nonneg pj.le _))
  have gm : J^(-3/4:ℝ) ≤ gain := (le_add_of_nonneg_left (Real.rpow_nonneg pt.le _)).trans
    (le_add_of_nonneg_right (inv_nonneg.mpr pj.le))
  have pg := (inv_nonneg.mpr pj.le).trans gj
  have jp : J^n = J^(n+1)*J⁻¹ := by rw [pow_succ, mul_assoc, mul_inv_cancel₀ pj.ne', mul_one]
  have scalar : 1 + J*T^(-α) ≤ J*gain := by
    have eq' : 1 + J*T^(-α) = J*(T^(-α)+J⁻¹) := by rw [mul_add, mul_inv_cancel₀ pj.ne', add_comm]
    rw [eq']
    exact mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_right (Real.rpow_nonneg pj.le _)) le_rfl) pj.le
  let B := A*T^θ*J^(n+1)*gain
  have first : ∑ x ∈ good, (v x)^(-α) ≤ B := calc
    _ ≤ A*T^θ*J^n*(1+J*T^(-α)) := moment
    _ ≤ A*T^θ*J^n*(J*gain) := mul_le_mul_of_nonneg_left scalar (by positivity)
    _ = _ := by dsimp only [B]; rw [pow_succ J]; ring
  have large : (good.card:ℝ)*J^(-3/4+θ) ≤ B := by
    have indices := (Nat.cast_le.mpr (Finset.card_filter_le X (fun x ↦ eval x Q ≠ 0))).trans count
    have power : J^(-3/4+θ) ≤ gain*T^θ := by
      rw [Real.rpow_add pj]
      exact mul_le_mul gm (Real.rpow_le_rpow pj.le jT hθ.le) (Real.rpow_nonneg pj.le _) pg
    exact (mul_le_mul indices power (Real.rpow_nonneg pj.le _) (by positivity)).trans_eq (by dsimp only [B]; ring)
  have goodSum : ∑ x ∈ good, Ysum x ≤ (2*E*A)*target := by
    let M := E*T^θ*V
    have pm : 0 ≤ M := mul_nonneg (mul_nonneg epos (Real.rpow_nonneg pt.le _)) pv
    have each (x) (hx : x ∈ good) : Ysum x ≤ M*((v x)^(-α)+J^(-3/4+θ)) := by
      obtain ⟨inX, nx⟩ := Finset.mem_filter.mp hx
      have est := fixedColumn F hom s Q eq hQ nQ x nx J L hJ wide Y ybox
      have hpow : (v x)^θ ≤ A^θ*T^θ :=
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (norm x inX) hθ.le).trans_eq (Real.mul_rpow (zero_le_one.trans hA) pt.le)
      have pre : c*((sectionGridContent Q).absNorm:ℝ)^3*(v x)^θ*V ≤ M := calc
        _ ≤ (c*A^3)*(A^θ*T^θ)*V := mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) grid 3) (zero_le_one.trans hc))
          hpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)) pv
        _ = _ := by dsimp only [M,E]; ring
      exact est.trans (mul_le_mul_of_nonneg_right pre (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg pj.le _)))
    calc
      _ ≤ ∑ x ∈ good, M*((v x)^(-α)+J^(-3/4+θ)) := Finset.sum_le_sum each
      _ = M*((∑ x ∈ good, (v x)^(-α)) + (good.card:ℝ)*J^(-3/4+θ)) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp
      _ ≤ M*(B+B) := mul_le_mul_of_nonneg_left (add_le_add first large) pm
      _ = _ := by
        have loss : T^θ*T^θ = T^η := by rw [← Real.rpow_add pt, show θ+θ = η by dsimp only [θ]; ring]
        dsimp only [M,B,target]
        linear_combination 2*E*A*V*J^(n+1)*gain*loss
  have zeroSum : ∑ x ∈ zero, Ysum x ≤ (A*b)*target := by
    have tails := threeIntegralColumns_card Y L (fun i ↦ hJ.trans (wide i)) ybox
    have per (x) : Ysum x ≤ b*V := (Finset.sum_le_sum (s := Y) (fun y _ ↦
      show weight x y ≤ 1 from Real.rpow_le_one_of_one_le_of_nonpos (Height.one_le_mulHeight _) (neg_nonpos.mpr hα.le))).trans
      (by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using tails)
    calc
      _ ≤ ∑ _x ∈ zero, b*V := Finset.sum_le_sum (fun x _ ↦ per x)
      _ = (zero.card:ℝ)*(b*V) := by simp
      _ ≤ (A*J^n)*(b*V) := mul_le_mul_of_nonneg_right zeros (mul_nonneg bpos pv)
      _ = (A*b)*(1*J^(n+1)*V*J⁻¹) := by rw [jp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.one_le_rpow ht hη.le) (pow_nonneg pj.le _)) pv)
        gj (inv_nonneg.mpr pj.le) (mul_nonneg (mul_nonneg (Real.rpow_nonneg pt.le _) (pow_nonneg pj.le _)) pv))
        (mul_nonneg (zero_le_one.trans hA) bpos)
  have split : (∑ x ∈ zero, Ysum x) + ∑ x ∈ good, Ysum x = ∑ x ∈ X, Ysum x :=
    Finset.sum_filter_add_sum_filter_not X (fun x ↦ eval x Q = 0) _
  calc
    _ = (∑ x ∈ zero, Ysum x) + ∑ x ∈ good, Ysum x := split.symm
    _ ≤ (A*b)*target + (2*E*A)*target := add_le_add zeroSum goodSum
    _ = (A*b+2*E*A)*target := (add_mul ..).symm
    _ ≤ (max 1 (A*b+2*E*A))*target := mul_le_mul_of_nonneg_right (le_max_right ..)
      (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg pt.le _) (pow_nonneg pj.le _)) pv) pg)
    _ = _ := by dsimp only [target,V,gain]; ring

/-- The full height-weighted four-column sum, before dividing by shear
multiplicity. It uses precisely the frame box in the transfer theorem. -/
theorem sectionCubic_frameBoxMoment (K : Type) [Field K] [NumberField K] (n : ℕ)
    {α η : ℝ} (hα : 0 < α) (small : α < 1/3) (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ F : Poly K (n+1), F.IsHomogeneous 3 → F ≠ 0 →
      ∀ W : Fin 4 → ℝ, 1 ≤ W 0 → (∀ i, W 0 ≤ W i) →
        let T := coeffHeight F * (W 0)^3
        (∑ᶠ z ∈ sectionFrameBox K (n+1) W, coeffHeight (restricted F z)^(-α)) ≤
          C*T^η*(∏ i, W i)^(n+1)*(T^(-α)+(W 0)^(-3/4:ℝ)+(W 0)⁻¹) := by
  classical
  obtain ⟨C, hC, rect⟩ := integralMatrixMoment K n hα small hη
  refine ⟨C, hC, ?_⟩
  intro F hom nz W hW order T
  let fin := sectionFrameBox_finite K (n+1) W
  let S := fin.toFinset
  let toInt (t : K) : 𝓞 K := if h : IsIntegral ℤ t then ⟨t,h⟩ else 0
  let lift (z : Fin 4 → Vec K (n+1)) (i : Fin 4) (j : Fin (n+1)) := toInt (z i j)
  have back (z) (hz : z ∈ S) (i j) : (lift z i j:K) = z i j := by
    have integral : IsIntegral ℤ (z i j) := ((fin.mem_toFinset.mp hz) i).1 j
    simp [lift, toInt, integral]
    exact RingOfIntegers.coe_mk (x := z i j) integral
  let head (z : Fin 4 → Vec K (n+1)) := lift z 0
  let tail (z : Fin 4 → Vec K (n+1)) := Fin.tail (lift z)
  let X := S.image head
  let Y := S.image tail
  let join (w : Vec (𝓞 K) (n+1) × (Fin 3 → Vec (𝓞 K) (n+1))) (i : Fin 4) (j : Fin (n+1)) : K :=
    (Fin.cons w.1 w.2 : Fin 4 → Vec (𝓞 K) (n+1)) i j
  let encode (z : Fin 4 → Vec K (n+1)) := (head z, tail z)
  have recover (z) (hz : z ∈ S) : join (encode z) = z := by
    funext i j
    simpa only [join, encode, head, tail, Fin.cons_self_tail] using back z hz i j
  have member (z) (hz : z ∈ S) : encode z ∈ X ×ˢ Y :=
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem head hz, Finset.mem_image_of_mem tail hz⟩
  have injective : Set.InjOn encode S := fun x hx y hy eq ↦
    (recover x hx).symm.trans ((congrArg join eq).trans (recover y hy))
  have box (z) (hz : z ∈ S) (i j) : integralWidth (lift z i j:K) (W i) := by
    rw [back z hz]; exact ⟨((fin.mem_toFinset.mp hz) i).1 j, ((fin.mem_toFinset.mp hz) i).2 j⟩
  have first (x) (hx : x ∈ X) : ∀ j, integralWidth (x j:K) (W 0) := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact box z hz 0
  have rest (y) (hy : y ∈ Y) : ∀ i j, integralWidth (y i j:K) (W i.succ) := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact fun i ↦ box z hz i.succ
  have estimate := rect F hom nz (W 0) (Fin.tail W) hW (fun i ↦ order i.succ) X Y first rest
  rw [finsum_mem_eq_finite_toFinset_sum _ fin]
  calc
    _ ≤ ∑ v ∈ X ×ˢ Y, coeffHeight (restricted F (join v))^(-α) := by
      apply Finset.sum_le_sum_of_injOn encode injective (Finset.image_subset_iff.mpr member)
      · intro z hz; rw [recover z hz]
      · exact fun _ _ _ ↦ Real.rpow_nonneg (Height.mulHeight_pos _).le _
    _ ≤ C*T^η*(W 0)^(n+1)*(∏ i : Fin 3, W i.succ)^(n+1)*(T^(-α)+(W 0)^(-3/4:ℝ)+(W 0)⁻¹) := by
      rw [Finset.sum_product]; exact estimate
    _ = _ := by rw [Fin.prod_univ_succ W, mul_pow]; ring

end DimensionGrowth
