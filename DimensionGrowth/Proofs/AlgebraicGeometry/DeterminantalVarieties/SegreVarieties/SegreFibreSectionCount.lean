/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreFibreTranslation
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.SharpProjectiveConeBoxes
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.ShortFibreDifferences
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! Occupied normal fibres are translated separately in the original
box. A fixed integral section bound gives coefficient-uniform sharp
counting for cubic perturbations of the Segre form. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
namespace SegreFibreSection
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {F : Poly K n}

@[expose] def bounded (D : SegreFibreSection F) (A : ℝ) : Prop :=
  ∀ B≥(1:ℝ),Set.MapsTo D.sectionMap (integralBox K n B) (integralBox K n (A*B))

/-- Subtract one solution in each occupied fibre, insert the ground-field
section, and clear one common denominator in every coordinate. -/
theorem zeroBox_le_pure_of_scaledTranslations (D : SegreFibreSection F) {B W : ℝ} (wOne : 1≤W) (a : Kˣ)
    (scale : ∀ z,eval z D.pure=0 → eval ((a:K) • z) D.pure=0)
    (width : ∀ x∈integralBox K n B,∀ y∈integralBox K n B,
      (a:K) • (x-y+D.sectionMap x)∈integralBox K n W) :
    (zeroBox F B).ncard≤(zeroBox D.pure W).ncard := by
  classical
  let S := zeroBox F B
  let key (x : S) := D.sectionMap x.val
  let root (t : Set.range key) : S := t.property.choose
  let centre (x : S) := root ⟨key x,Set.mem_range_self x⟩
  have matchKey (x : S) : D.sectionMap (centre x).val=key x := (Set.mem_range_self x : key x∈Set.range key).choose_spec
  let f (x : S) := x.val-(centre x).val+D.sectionMap x.val
  have keyMap (x : S) : D.sectionMap (f x)=key x := by
    simp only [f,map_add,map_sub,matchKey,D.idempotent,key,sub_self,zero_add]
  have inj : Function.Injective f := by
    intro x y eq
    have same : key x=key y := (keyMap x).symm.trans ((congrArg D.sectionMap eq).trans (keyMap y))
    have centres : centre x=centre y := congrArg root (Subtype.ext same)
    apply Subtype.ext
    change x.val-(centre x).val+key x=y.val-(centre y).val+key y at eq
    rw [centres,same] at eq
    exact sub_left_inj.mp (add_right_cancel eq)
  let g (x : S) := (a:K) • f x
  have ginj : Function.Injective g := fun x y h ↦ inj ((smul_right_injective _ a.ne_zero) h)
  have inside (x : S) : g x∈zeroBox D.pure W :=
    ⟨width _ x.property.1 _ (centre x).property.1,scale _ (D.translate (matchKey x).symm x.property.2 (centre x).property.2)⟩
  have m := Set.ncard_le_ncard_of_injOn g (s:=(Set.univ : Set S)) (t:=zeroBox D.pure W)
    (fun x _ ↦ inside x) ginj.injOn (zeroBox_finite D.pure W wOne)
  simpa only [Set.ncard_univ,Nat.card_coe_set_eq] using m

/-- The section recovers the original fibre from the translated point,
so the map is injective across all fibres. -/
theorem zeroBox_le_pure (D : SegreFibreSection F) {A B : ℝ} (size : D.bounded A) (big : 1≤B) :
    let R := (2:ℝ)^finrank ℚ K
    (zeroBox F B).ncard≤(zeroBox D.pure ((R*max R A)*B)).ncard := by
  intro R
  have rOne : 1≤R := one_le_pow₀ (by norm_num)
  let T := max R A*B
  have top : 1≤T := one_le_mul_of_one_le_of_one_le (rOne.trans (le_max_left ..)) big
  have posB := zero_le_one.trans big
  apply D.zeroBox_le_pure_of_scaledTranslations (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le rOne (rOne.trans (le_max_left ..))) big) 1 (by simp)
  intro x hx y hy
  have h := integralDifference_mem posB hx hy
  have normal := size B big hx
  have left (i) : integralWidth ((x-y) i) T := ⟨h.1 i,fun v ↦ (h.2 i v).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) posB)⟩
  have right (i) : integralWidth (D.sectionMap x i) T := ⟨normal.1 i,fun v ↦ (normal.2 i v).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) posB)⟩
  have coord (i) := integralWidth_add_same (zero_le_one.trans top) (left i) (right i)
  have box : x-y+D.sectionMap x∈integralBox K n (R*T) := ⟨fun i ↦ (coord i).1,fun i ↦ (coord i).2⟩
  simpa only [T,mul_assoc,Units.val_one,one_smul] using box

end SegreFibreSection

/-- At every original coefficient height and in every dimension with
at least four coordinates, a uniformly bounded section transfers the
sharp rank-one determinant estimate to all residual cubics. -/
theorem boundedSegreFibreSection_sharp (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 4≤n)
    (A : ℝ) (det : sharp K n (fun F _ ↦ determinantSection (geometric F) 1)) :
    sharp K n (fun F _ ↦ ∃ D : SegreFibreSection F,D.bounded A) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨E,ep,count⟩ := det
  let u := (n:ℝ)-2
  have hu : 2≤u := by
    have four : (4:ℝ)≤n := by exact_mod_cast hn
    dsimp [u]; linarith
  obtain ⟨C,cp,cone⟩ := sharpConeBox_of_projectiveCount K n u E hu ep
  let idCoord := LinearEquiv.refl K (Vec K n)
  obtain ⟨M,mo,project⟩ := projectiveBoxInCoordinates idCoord
  let R := (2:ℝ)^finrank ℚ K
  let V := (R*max R A)*M
  have rOne : 1≤R := one_le_pow₀ (by norm_num)
  have vOne : 1≤V := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le rOne (rOne.trans (le_max_left ..))) mo
  have vp := zero_lt_one.trans_le vOne
  refine ⟨C*V^u,mul_pos cp (Real.rpow_pos_of_pos vp _),?_⟩
  rintro F geo B two ⟨D,size⟩
  have big : 1≤B := by linarith
  have pureCount (T : ℝ) (hT : 2≤T) : CardBound (atHeight (hypersurface D.pure) T) (E*T^u) := by
    have h := count D.pure (D.pure_geoForm geo.1) T hT (trilinearFour_determinantSection D.pure_model)
    simpa only [u,add_zero] using h
  have result := cone D.pure 3 (D.pure_geoForm geo.1).1 pureCount (V*B) (one_le_mul_of_one_le_of_one_le vOne big)
  have cmp := D.zeroBox_le_pure size (one_le_mul_of_one_le_of_one_le mo big)
  have coeff := project F geo.1 B big
  have id : linearPullback idCoord.toLinearMap F=F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  rw [id] at coeff
  have cube : (R*max R A)*(M*B)=V*B := (mul_assoc ..).symm
  change _≤(zeroBox D.pure ((R*max R A)*(M*B))).ncard at cmp
  rw [cube] at cmp
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr (coeff.trans cmp)).trans (result.2.trans_eq ?_)⟩
  rw [Real.mul_rpow vp.le (zero_le_one.trans big),mul_assoc,add_zero]

end DimensionGrowth
