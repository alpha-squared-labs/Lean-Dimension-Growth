/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyOutputMaps
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinearPointHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Arithmetic cost of one source and output height range of the ternary
quadratic system. Only the count of the projective directions is supplied.
The light vectors and the affine four-coordinate fibres are counted in
their actual number-field boxes, including affine translates. -/

public noncomputable section
open Module
namespace DimensionGrowth

private theorem dependentPairCount {α β : Type} {S : Set α} (Y : α → Set β) {s t : ℝ}
    (count : CardBound S s) (ht : 0≤t) (fibres : ∀ a∈S,CardBound (Y a) t) :
    CardBound {z : α×β | z.1∈S ∧ z.2∈Y z.1} (s*t) := by
  classical
  apply cardBound_of_set_cover count _ (fun a ↦ Prod.mk a.val '' Y a.val) _ ht
  · intro a
    obtain ⟨fin,cap⟩ := fibres a.val a.property
    exact ⟨fin.image _,(Nat.cast_le.mpr (Set.ncard_image_le fin)).trans cap⟩
  · rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact ⟨⟨a,ha⟩,b,hb,rfl⟩

private theorem ternaryDirection_minimum {T J : ℝ} (t : 0<T) (j : 0<J) :
    min (T^3) (J^(5/2:ℝ)) ≤ T^(9/5:ℝ)*J := by
  by_cases small : J ≤ T^(6/5:ℝ)
  · apply (min_le_right ..).trans
    calc _ = J^(3/2:ℝ)*J := by
           rw [show (5/2:ℝ)=3/2+1 by norm_num,Real.rpow_add j,Real.rpow_one]
         _ ≤ (T^(6/5:ℝ))^(3/2:ℝ)*J := by gcongr
         _ = T^(9/5:ℝ)*J := by rw [← Real.rpow_mul t.le]; norm_num
  · apply (min_le_left ..).trans
    calc T^3 = T^(9/5:ℝ)*T^(6/5:ℝ) := by
           rw [← Real.rpow_add t,show (9/5:ℝ)+6/5=3 by norm_num,Real.rpow_ofNat]
         _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge small) (Real.rpow_nonneg t.le _)

/-- If a ternary source and its four-component output give at most
`A min(T³,J^(5/2))` different pairs of directions in the specified
height range, every corresponding triple of original quotient vectors
in widths `U,V,W` satisfies the stated count. The two terms include
all boundary contributions of the affine hyperplane lattice. -/
theorem nineTernary_directionSlice (K : Type) [Field K] [NumberField K] :
    ∃ C > (0:ℝ), ∀ (U V W T J A : ℝ), 1≤T → T≤U → 1≤V → 1≤W → 1≤J → 0≤A →
      ∀ (I : Set (Submodule K (Vec K 3) × Submodule K (Vec K 4))),
      CardBound I (A*min (T^3) (J^(5/2:ℝ))) →
      (∀ i∈I,finrank K i.1=1 ∧ T≤planeHeight i.1 ∧ finrank K i.2=3 ∧ J≤planeHeight i.2) →
      ∀ (o : I → Vec K 3 → Vec K 2 → Vec K 4),
      CardBound {z : Vec K 3 × Vec K 2 × Vec K 4 | ∃ i : I,
        z.1 ∈ (i.val.1 : Set _) ∧ z.1∈integralBox K 3 U ∧ z.2.1∈integralBox K 2 V ∧
        z.2.2∈translateSet i.val.2 (o i z.1 z.2.1) ∩ integralBox K 4 W}
        (C*A*(U^3*V^2*W^2+U^(9/5:ℝ)*V^2*W^3)) := by
  classical
  obtain ⟨a,ha,line⟩ := subspaceBox_height_count K 3
  obtain ⟨b,hb,middle⟩ := subspaceBox_height_count K 2
  obtain ⟨c,hc,plane⟩ := subspaceBox_height_count K 4
  let C := 4*a*b*c
  have ap := zero_lt_one.trans_le ha
  have bp := zero_lt_one.trans_le hb
  have cp := zero_lt_one.trans_le hc
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro U V W T J A ht tu hv hw hj ha' I count heights o
  have tp := zero_lt_one.trans_le ht
  have up := tp.trans_le tu
  have vp := zero_lt_one.trans_le hv
  have wp := zero_lt_one.trans_le hw
  have jp := zero_lt_one.trans_le hj
  let N := min (T^3) (J^(5/2:ℝ))
  have nm : 0≤N := le_min (pow_nonneg tp.le _) (Real.rpow_nonneg jp.le _)
  let X (i : I) := (i.val.1 : Set (Vec K 3)) ∩ integralBox K 3 U
  let Y := integralBox K 2 V
  let Z (i : I) (x : Vec K 3) (y : Vec K 2) := translateSet i.val.2 (o i x y) ∩ integralBox K 4 W
  have first (i : I) : CardBound (X i) (2*a*U/T) := by
    obtain ⟨r,lo,_,_⟩ := heights i.val i.property
    have l := line i.val.1 0 r 0 U (ht.trans tu)
    apply (l.weaken ?_).subset
    · intro x hx
      exact ⟨by change x-0∈i.val.1; rw [sub_zero]; exact hx.1,hx.2⟩
    · simp only [pow_zero,Nat.zero_add,pow_one]
      have div := div_le_div_of_nonneg_left up.le tp lo
      have unit := (one_le_div tp).mpr tu
      calc a*(1+U/planeHeight i.val.1) ≤ a*(U/T+U/T) := mul_le_mul_of_nonneg_left (add_le_add unit div) ap.le
           _ = 2*a*U/T := by ring
  have mid : CardBound Y (2*b*V^2) := by
    let D : Submodule K (Vec K 2) := ⊤
    have full : finrank K D=1+1 := by simp [D]
    have bound := middle D 1 full 0 V hv
    apply (bound.weaken ?_).subset
    · exact fun y hy ↦ ⟨(show y-0∈(⊤ : Submodule K (Vec K 2)) from Submodule.mem_top),hy⟩
    · have ge : 1≤planeHeight D := Height.one_le_mulHeight _
      calc b*(V^1+V^(1+1)/planeHeight D) ≤ b*(V^2+V^2) := by
             apply mul_le_mul_of_nonneg_left _ bp.le
             exact add_le_add (pow_le_pow_right₀ hv (by decide)) (div_le_self (sq_nonneg _) ge)
           _ = 2*b*V^2 := by ring
  have last (i : I) (x y) : CardBound (Z i x y) (c*(W^2+W^3/J)) := by
    obtain ⟨_,_,r,lo⟩ := heights i.val i.property
    exact (plane i.val.2 2 r (o i x y) W hw).weaken (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (div_le_div_of_nonneg_left (pow_nonneg wp.le _) jp lo)) cp.le)
  let fibres (i : I) := {z : Vec K 3 × Vec K 2 × Vec K 4 | z.1∈X i ∧ z.2.1∈Y ∧ z.2.2∈Z i z.1 z.2.1}
  have one (i : I) : CardBound (fibres i) ((2*a*U/T)*((2*b*V^2)*(c*(W^2+W^3/J)))) :=
    dependentPairCount _ (first i) (by positivity) (fun x _ ↦ dependentPairCount _ mid (by positivity)
      (fun y _ ↦ last i x y))
  have cover := cardBound_of_set_cover count {z | ∃ i : I, z∈fibres i} fibres
    (fun _ hz ↦ hz) (by positivity) one
  refine (cover.weaken ?_).subset ?_
  swap
  · rintro z ⟨i,x,l,m,h⟩
    exact ⟨i,⟨x,l⟩,m,h⟩
  have low := min_le_left (T^3) (J^(5/2:ℝ))
  have high := ternaryDirection_minimum tp jp
  have a1 : U*N/T≤U^3 := calc
    _ ≤ U*T^3/T := by exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left low up.le) tp.le
    _ = U*T^2 := by field_simp
    _ ≤ U*U^2 := by gcongr
    _ = U^3 := by ring
  have a2 : U*N/T/J≤U^(9/5:ℝ) := calc
    _ ≤ U*(T^(9/5:ℝ)*J)/T/J := by gcongr
    _ = U*T^(4/5:ℝ) := by
      rw [show (9/5:ℝ)=4/5+1 by norm_num,Real.rpow_add tp,Real.rpow_one]; field_simp
    _ ≤ U*U^(4/5:ℝ) := by gcongr
    _ = U^(9/5:ℝ) := by rw [show (9/5:ℝ)=1+4/5 by norm_num,Real.rpow_add up,Real.rpow_one]
  change A*N*((2*a*U/T)*((2*b*V^2)*(c*(W^2+W^3/J)))) ≤ _
  calc
    _ = C*A*((U*N/T)*V^2*W^2+(U*N/T/J)*V^2*W^3) := by dsimp only [C]; ring
    _ ≤ _ := by gcongr

/-- The three ternary inputs, two middle coordinates and four affine
hyperplane coordinates have different original widths. Their height
slice lies strictly inside the twelve-coordinate exponent ten. -/
theorem nineTernary_directionSlice_powers {B D U V W : ℝ} (big : 1≤B) (unit : 1≤D)
    (u : 1≤U) (v : 1≤V) (w : 1≤W)
    (light : U≤D*B^(26/25:ℝ)) (mid : V≤D*B^(69/50:ℝ)) (heavy : W≤D*B^(44/25:ℝ)) :
    U^3*V^2*W^2+U^(9/5:ℝ)*V^2*W^3 ≤ 2*D^7*B^(1239/125:ℝ) := by
  have bp := zero_lt_one.trans_le big
  have dp := zero_lt_one.trans_le unit
  have up := zero_lt_one.trans_le u
  have vp := zero_lt_one.trans_le v
  have wp := zero_lt_one.trans_le w
  have logWidth {X a : ℝ} (xp : 0<X) (bound : X≤D*B^a) :
      Real.log X ≤ Real.log D+a*Real.log B := by
    simpa only [Real.log_mul dp.ne' (Real.rpow_pos_of_pos bp _).ne',Real.log_rpow bp] using
      Real.log_le_log xp bound
  have cost (a b c : ℝ) (an : 0≤a) (bn : 0≤b) (cn : 0≤c) (sum : a+b+c≤7)
      (degree : a*(26/25)+b*(69/50)+c*(44/25)≤1239/125) :
      U^a*V^b*W^c ≤ D^7*B^(1239/125:ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos up _) (Real.rpow_pos_of_pos vp _)).ne'
        (Real.rpow_pos_of_pos wp _).ne',
      Real.log_mul (Real.rpow_pos_of_pos up _).ne' (Real.rpow_pos_of_pos vp _).ne',
      Real.log_mul (pow_pos dp _).ne' (Real.rpow_pos_of_pos bp _).ne',
      Real.log_rpow up,Real.log_rpow vp,Real.log_rpow wp,Real.log_rpow bp,Real.log_pow]
    nlinarith only [mul_le_mul_of_nonneg_left (logWidth up light) an,
      mul_le_mul_of_nonneg_left (logWidth vp mid) bn,mul_le_mul_of_nonneg_left (logWidth wp heavy) cn,
      mul_le_mul_of_nonneg_right sum (Real.log_nonneg unit),
      mul_le_mul_of_nonneg_right degree (Real.log_nonneg big)]
  have h₁ := cost 3 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₂ := cost (9/5) 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num only [Real.rpow_ofNat] at h₁ h₂
  linarith only [h₁,h₂]

end DimensionGrowth
