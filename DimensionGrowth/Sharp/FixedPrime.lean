/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.IdealCompression
import Mathlib.Tactic

/-! There is a single dichotomy, independent of the number of coordinates. A
multiple of the fixed prime can be contracted by a factor two. Otherwise it
can serve as pivot for compressing any other side of a larger width. -/
@[expose] public noncomputable section
open NumberField Module
open scoped Classical
namespace DimensionGrowth.SharpBox

structure Scales (K : Type) [Field K] [NumberField K] where
  bad : K → Prop
  u : K
  nz : u ≠ 0
  halve : ∀ x R, integralWidth x R → bad x → integralWidth (u*x) (R/2)
  M : ℝ
  D : ℝ
  oneM : 1 ≤ M
  oneD : 1 ≤ D
  compress : ∀ T U : ℝ, 1 ≤ U → U ≤ T → ∃ s : K, s ≠ 0 ∧ ∃ V : Finset K,
    (V.card:ℝ) ≤ M*(T/U) ∧ ∀ x z : K, integralWidth x T → integralWidth z U →
      ¬bad z → ∃ b ∈ V, integralWidth (s*x-b*z) (D*U)

theorem scalesExist (K : Type) [Field K] [NumberField K] : Nonempty (Scales K) := by
  obtain ⟨C,hC,P,pn,pm,hp,scale⟩ := contractionScale K
  obtain ⟨H,hH,rounding⟩ := roundInteger K
  obtain ⟨u,nu,intu,bu⟩ := scale 1
  rw [pow_one] at intu
  let M : ℝ := P.absNorm
  have m : 1 < M := by dsimp [M]; linarith
  have mp := zero_lt_one.trans m
  let bad := fun x : K ↦ ∃ a ∈ P, (a:K) = x
  let k := finrank ℚ K
  refine ⟨⟨bad,u,nu,?_,M,(C+H)^k,m.le,one_le_pow₀ (by linarith),?_⟩⟩
  · rintro x R width ⟨a,ha,rfl⟩
    refine ⟨intu _ ha,fun v ↦ ?_⟩
    have bound := bu v
    rw [pow_one] at bound
    have small : v u ^ k ≤ 1/2 := bound.trans ((div_le_iff₀ mp).mpr (by dsimp [M]; linarith))
    rw [map_mul,mul_pow]
    exact (mul_le_mul small (width.2 v) (pow_nonneg (apply_nonneg ..) _) (by norm_num)).trans_eq (by ring)
  intro T U hu ht
  have up := zero_lt_one.trans_le hu
  obtain ⟨a,lo,hi⟩ := exists_nat_pow_near ((one_le_div up).mpr ht) m
  obtain ⟨s,ns,pull,bs⟩ := scale (a+1)
  obtain ⟨b,hb,chooseB⟩ := shearCoefficients P (a+1) s pull H rounding
  let Q := 𝓞 K ⧸ P^(a+1)
  have card : Nat.card Q = P.absNorm^(a+1) := by
    rw [←map_pow,Ideal.absNorm_apply]
    rfl
  have : Finite Q := Nat.finite_of_card_ne_zero (card ▸ pow_ne_zero _
    (mt Ideal.absNorm_eq_zero_iff.mp pn))
  let _ := Fintype.ofFinite Q
  refine ⟨s,ns,Finset.univ.image b,?_,?_⟩
  · calc
      _ ≤ (Fintype.card Q:ℝ) := Nat.cast_le.mpr (Finset.card_image_le.trans_eq Finset.card_univ)
      _ = M^(a+1) := by rw [←Nat.card_eq_fintype_card,card,Nat.cast_pow]
      _ ≤ _ := by rw [pow_succ']; exact mul_le_mul_of_nonneg_left lo mp.le
  intro x z hx hz good
  let X : 𝓞 K := ⟨x,hx.1⟩
  let Z : 𝓞 K := ⟨z,hz.1⟩
  obtain ⟨i,integral⟩ := chooseB X Z (fun h ↦ good ⟨Z,h,rfl⟩)
  refine ⟨b i, Finset.mem_image_of_mem _ (Finset.mem_univ i),integral,fun v ↦ ?_⟩
  let t := U^((k:ℝ)⁻¹)
  have tp : 0 ≤ t := Real.rpow_nonneg up.le _
  have tk : t^k = U := Real.rpow_inv_natCast_pow up.le finrank_pos.ne'
  have Cp := zero_lt_one.trans_le hC
  have kpos : 0 < k := finrank_pos
  have cx : v (s*x) ≤ C*t := by
    apply le_of_pow_le_pow_left₀ kpos.ne' (mul_nonneg Cp.le tp)
    rw [map_mul,mul_pow,mul_pow,tk]
    calc
      _ ≤ C/M^(a+1)*T := mul_le_mul (bs v) (hx.2 v)
        (pow_nonneg (apply_nonneg ..) _) (by positivity)
      _ ≤ C*U := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc, mul_comm U]
        exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ up).mp hi).le Cp.le
      _ ≤ C^k*U := mul_le_mul_of_nonneg_right (le_self_pow₀ hC kpos.ne') up.le
  have cz : v (b i*z) ≤ H*t := by
    rw [map_mul]
    exact mul_le_mul (hb i v) (le_of_pow_le_pow_left₀ kpos.ne' tp
      ((hz.2 v).trans_eq tk.symm)) (apply_nonneg ..) (zero_le_one.trans hH)
  have cap : v (s*x-b i*z) ≤ (C+H)*t := by
    rw [add_mul]
    exact (v.val.sub_le_add _ _).trans (add_le_add cx cz)
  exact (pow_le_pow_left₀ (apply_nonneg ..) cap k).trans_eq (by rw [mul_pow,tk])

end DimensionGrowth.SharpBox
