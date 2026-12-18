/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.DoubleLow
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
import Mathlib.Tactic

/-! Count every nonvertex difference only once over the entire upper
range of hyperplane heights. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpDouble
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

def high (F : Poly K (m+3)) (S : Submodule K (Vec K (m+3))) (B : ℝ) :=
  {x ∈ zeroBox F B | x ∉ S ∧ ∃ W : Submodule K (Vec K (m+3)),
    S ≤ W ∧ finrank K W = m+2 ∧ B < planeHeight W ∧ x ∈ W}

theorem imageCost {α β : Type*} {X : Set α} {A : ℝ} (h : CardBound X A) (f : α → β) :
    CardBound (f '' X) A :=
  ⟨h.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le h.1)).trans h.2⟩

theorem twoWalls {F : Poly K (m+3)} (hom : F.IsHomogeneous 3) (S : Submodule K (Vec K (m+3)))
    (B : ℝ) (h : Vec K (m+3)) (nz : h ∉ vertex F) :
    CardBound {W : Submodule K (Vec K (m+3)) | S ≤ W ∧ finrank K W = m+2 ∧
      B < planeHeight W ∧ ∀ x ∈ W, eval x (polar F h) = 0} 2 := by
  have nq : geometric (polar F h) ≠ 0 := by
    exact fun e ↦ nz (MvPolynomial.map_injective _ (algebraMap K (Alg K)).injective (e.trans (map_zero _).symm))
  obtain ⟨A,C,filter⟩ := quadricHyperplane_alternatives nq
    ((cubicPolar_homogeneous hom h).map _).totalDegree_le
  let T := {W : Submodule K (Vec K (m+3)) | S ≤ W ∧ finrank K W = m+2 ∧
      B < planeHeight W ∧ ∀ x ∈ W, eval x (polar F h) = 0}
  let f (W : Submodule K (Vec K (m+3))) : Set (Vec (Alg K) (m+3)) := ↑(baseSpace W)
  have sub : f '' T ⊆ ({A,C} : Set _) := by
    rintro _ ⟨W,hw,rfl⟩
    exact filter (baseSpace W) ((baseSpace_finrank W).trans hw.2.1) (baseSpace_vanishesOn W _ hw.2.2.2)
  have bound : CardBound ({A,C} : Set _) 2 := by
    refine ⟨by simp,?_⟩
    have two := Set.ncard_insert_le A ({C} : Set _)
    rw [Set.ncard_singleton] at two
    exact_mod_cast two
  have upper := bound.subset sub
  have inj : Function.Injective f := by
    intro W Z e
    have eq : baseSpace W = baseSpace Z := SetLike.coe_injective e
    rw [←rationalPart_baseSpace W,eq,rationalPart_baseSpace]
  exact ⟨Set.Finite.of_finite_image upper.1 inj.injOn,by
    simpa only [Set.ncard_image_of_injective _ inj] using upper.2⟩

theorem highCost (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 2 ≤ m) (D : ℝ) (hd : 1 ≤ D) :
    ∃ C > (0:ℝ), ∀ F : Poly K (m+3), geoForm 3 F → ∀ S : Submodule K (Vec K (m+3)),
      finrank K S = m+1 → (S:Set _) ⊆ singularCone F → ∀ B ≥ (1:ℝ), planeHeight S ≤ D*B →
      shortFree F (2^finrank ℚ K*B) → CardBound (high F S B) (C*B^(m+1)) := by
  obtain ⟨a,ha,cosets⟩ := classes K m
  obtain ⟨c,hc,pack⟩ := subspaceBox_height_count K (m+3)
  let R := (2:ℝ)^finrank ℚ K
  have ro : 1 ≤ R := one_le_pow₀ (by norm_num)
  have rp := zero_lt_one.trans_le ro
  have dp := zero_lt_one.trans_le hd
  have cp := zero_lt_one.trans_le hc
  refine ⟨a*D+c*(R^m*D+R^(m+1))*(4*a),by positivity,?_⟩
  intro F geo S dim sing B bo small free
  obtain ⟨M⟩ := pencil geo.1 (by omega : finrank K S + 2 = m+3) sing
  have bp := zero_lt_one.trans_le bo
  let J := planeHeight S
  have jp : 0 < J := Height.mulHeight_pos _
  let X := high F S B
  let I := S.mkQ '' X
  have count : CardBound I (a*J*B^2) := (cosets S dim B bo).1.subset (Set.image_mono
    (fun _ (h : _ ∈ X) ↦ h.1.1))
  choose r mem eq using (show ∀ i : I, ∃ y ∈ X, S.mkQ y = i.val from fun i ↦ i.property)
  let f (h : Vec K (m+3)) (i : Vec K (m+3) ⧸ S) := if hi : i ∈ I then r ⟨i,hi⟩ + h else 0
  let H := {h ∈ translateSet S 0 ∩ integralBox K (m+3) (R*B) | h ∉ vertex F}
  have diff : CardBound H (c*((R*B)^m+(R*B)^(m+1)/J)) :=
    (pack S m dim 0 _ (one_le_mul_of_one_le_of_one_le ro bo)).subset (fun _ h ↦ h.1)
  let Y (h : H) := {W : Submodule K (Vec K (m+3)) | S ≤ W ∧ finrank K W = m+2 ∧
      B < planeHeight W ∧ ∀ x ∈ W, eval x (polar F h.val) = 0}
  let pts (h : H) (W : Y h) := f h.val '' (S.mkQ '' ((W.val:Set _) ∩ integralBox K (m+3) B))
  let E (h : H) := ⋃ W : Y h, pts h W
  have each (h : H) : CardBound (E h) (4*a*J) := by
    have few : CardBound (Y h) 2 := twoWalls geo.1 S B h.val h.property.2
    have per (W : Y h) : CardBound (pts h W) (a*J*2) := by
      obtain ⟨sub,rank,large,_⟩ := W.property
      refine (imageCost ((cosets S dim B bo).2 W.val sub rank) _).weaken ?_
      have less : B/planeHeight W.val ≤ 1 := (div_le_one (Height.mulHeight_pos _ : 0 < planeHeight W.val)).mpr large.le
      exact mul_le_mul_of_nonneg_left (by linarith : 1+B/planeHeight W.val ≤ 2)
        (show 0 ≤ a*J by positivity)
    exact (cardBound_of_set_cover few (E h) (pts h) (fun _ e ↦ Set.mem_iUnion.mp e)
      (by positivity : 0 ≤ a*J*2) per).weaken (le_of_eq (by ring))
  have collisions := cardBound_of_set_cover diff (⋃ h, E h) E (fun _ h ↦ Set.mem_iUnion.mp h)
    (by positivity : 0 ≤ 4*a*J) each
  refine (((imageCost count (f 0)).union collisions).subset ?_).weaken ?_
  · intro x hx
    let i : I := ⟨_,x,hx,rfl⟩
    let y := r i
    let h := x-y
    have ry := mem i
    have same : S.mkQ x = S.mkQ y := (eq i).symm
    have inside : h ∈ S := (Submodule.Quotient.mk_eq_zero S).mp
      (show S.mkQ (x-y) = 0 by rw [map_sub,same,sub_self])
    have fit : h ∈ integralBox K (m+3) (R*B) := integralDifference_mem bp.le hx.1.1 ry.1.1
    by_cases v : h ∈ vertex F
    · have e : x = y := sub_eq_zero.mp (free h ⟨v,fit⟩)
      refine Or.inl ⟨i.val,i.property,?_⟩
      rw [show f 0 i.val = y+0 by simp [f,i.property,y],add_zero,e]
    let z : H := ⟨h,⟨by change h-0 ∈ S; rwa [sub_zero],fit⟩,v⟩
    obtain ⟨W,sub,rank,large,hy⟩ := ry.2.2
    have sum : y+h=x := by unfold h; abel
    have on := polarWall geo.1 dim sing M rank sub hy ry.2.1 ry.1.2 inside (by rw [sum]; exact hx.1.2)
    refine Or.inr (Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨⟨W,sub,rank,large,on⟩,
      i.val,⟨y,⟨hy,ry.1.1⟩,eq i⟩,?_⟩⟩)
    exact (show f z.val i.val = y+h by simp [f,i.property,y,z]).trans sum
  · have first : a*J*B^2 ≤ a*D*B^(m+1) := calc
      _ ≤ a*(D*B)*B^2 := by gcongr
      _ = a*D*B^3 := by ring
      _ ≤ _ := by gcongr;omega
    have last : c*((R*B)^m+(R*B)^(m+1)/J)*(4*a*J) ≤ c*(R^m*D+R^(m+1))*(4*a)*B^(m+1) := calc
      _ = c*(R^m*B^m*J+R^(m+1)*B^(m+1))*(4*a) := by rw [mul_pow,mul_pow];field_simp
      _ ≤ c*(R^m*B^m*(D*B)+R^(m+1)*B^(m+1))*(4*a) := by gcongr
      _ = _ := by rw [pow_succ B m];ring
    rw [add_mul]
    exact add_le_add first last

end DimensionGrowth.SharpDouble
