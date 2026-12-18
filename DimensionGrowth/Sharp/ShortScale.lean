/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.NormalFourfold
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionBadPoints
import Mathlib.Tactic

/-! Transfer to a proper surface and keep the saving from the original
line cutoff. The frame argument specializes that of CappedSurface. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpSections
open SharpCaps
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

theorem frameBound {δ : ℕ} {B L C X : ℝ} (_bp : 0 < B) (hc : 0 < C)
    (F : Poly K n) (geo : geoForm δ F) (S : Set (Point K n)) (sub : S ⊆ atHeight (hypersurface F) B)
    (cl : cap F S 2 L)
    (U : Submodule K (Vec K n)) (dim : finrank K U = m) (pos : 0 < m)
    (w : Basis (Fin m) K U) (integral : geoForm δ (linearPullback (frameEmbedding w) F))
    (ht : ∀ (x : Point K n) (hx : x ∈ linearPoints U),
      Height.mulHeight (w.equivFun ⟨x.rep,hx⟩) ≤ C*x.mulHeight/relMinimum U 1)
    (bound : ∀ G : Poly K m, geoForm δ G → ∀ T ⊆ atHeight (hypersurface G) (C*B/relMinimum U 1),
      cap G T 2 L → CardBound T X) :
    CardBound (S ∩ linearPoints U) X := by
  let G := linearPullback (frameEmbedding w) F
  let A := S ∩ linearPoints U
  let q (x : A) : linearPoints U := ⟨x.val,x.property.2⟩
  let f (x : A) := framePoint w (q x)
  let T := Set.range f
  have inj : Function.Injective f := fun _ _ e ↦
    Subtype.ext (congrArg (fun z : linearPoints U ↦ z.val) (framePoint_injective w e))
  have inc : T ⊆ atHeight (hypersurface G) (C*B/relMinimum U 1) := by
    rintro _ ⟨x,rfl⟩
    have data := sub x.property.1
    refine ⟨framePoint_mem_section w (q x) geo.1 data.1,?_⟩
    change (Projectivization.mk K _ _).mulHeight ≤ _
    rw [Projectivization.mulHeight_mk]
    exact (ht x.val x.property.2).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left data.2 hc.le)
      (zero_le_one.trans (relMinimum_one_le U le_rfl (by omega))))
  have trans {r : ℕ} {W : ℝ} (h : cap F S r W) : cap G T r W := by
    intro V rank van
    let M := V.map (frameEmbedding w)
    have upper : CardBound (S ∩ linearPoints M) (W^2) := by
      refine h M ((Submodule.equivMapOfInjective _ (frameEmbedding_injective w) V).finrank_eq.symm.trans rank) ?_
      rintro _ ⟨x,hx,rfl⟩
      exact (eval_linearPullback _ _ _).symm.trans (van x hx)
    let Y := {x : A | x.val ∈ linearPoints M}
    have inside : T ∩ linearPoints V ⊆ f '' Y := by
      rintro _ ⟨⟨x,rfl⟩,mem⟩
      exact ⟨x,(framePoint_mem_subspace w (q x) V).mp mem,rfl⟩
    have down : Subtype.val '' Y ⊆ S ∩ linearPoints M := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x.property.1,hx⟩
    have y := upper.subset down
    have fy := Set.Finite.of_finite_image y.1 Subtype.val_injective.injOn
    refine (show CardBound (f '' Y) (W^2) from ⟨fy.image _,?_⟩).subset inside
    rw [Set.ncard_image_of_injective _ inj]
    simpa only [Set.ncard_image_of_injective _ Subtype.val_injective] using y.2
  obtain ⟨finite,num⟩ := bound G integral T inc (trans cl)
  let _ := finite.fintype
  let g (x : A) : T := ⟨f x,x,rfl⟩
  have ig : Function.Injective g := fun _ _ h ↦ inj (congrArg Subtype.val h)
  exact ⟨Finite.of_injective g ig,(Nat.cast_le.mpr (Nat.card_le_card_of_injective g ig)).trans num⟩


theorem saving {B T a : ℝ} (bo : 1 ≤ B) (to' : B^(4/5:ℝ) ≤ T) (ha : 0 < a) :
    model (18661/10000) (4/3) (4/3) T (a*B^(1/2:ℝ)) (a*B^(1/2:ℝ)) ≤
      (1+2*a)*B^(-(1/40:ℝ))*T^2 := by
  have bp := zero_lt_one.trans_le bo
  have tp := (Real.rpow_pos_of_pos bp (4/5:ℝ)).trans_le to'
  have row (u v : ℝ) (hu : u ≤ 2) (budget : v+1/40 ≤ 4/5*(2-u)) :
      B^v*T^u ≤ B^(-(1/40:ℝ))*T^2 := by
    have price : B^(v+1/40) ≤ T^(2-u) := calc
      _ ≤ B^(4/5*(2-u)) := Real.rpow_le_rpow_of_exponent_le bo budget
      _ ≤ _ := by rw [Real.rpow_mul bp.le]; gcongr
    rw [Real.rpow_neg bp.le,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    calc
      _ = B^(v+1/40)*T^u := by rw [Real.rpow_add bp]; ring
      _ ≤ T^(2-u)*T^u := by gcongr
      _ = _ := by rw [← Real.rpow_add tp,sub_add_cancel,Real.rpow_two]
  have one := row (18661/10000) 0 (by norm_num) (by norm_num)
  rw [Real.rpow_zero,one_mul] at one
  have two := mul_le_mul_of_nonneg_left (row (4/3) (1/2) (by norm_num) (by norm_num)) ha.le
  unfold model
  linarith

theorem scaled (K : Type) [Field K] [NumberField K] (m : ℕ) {A : ℝ} (ha : 1 ≤ A) :
    ∃ c > (0:ℝ), ∀ B ≥ (1:ℝ), ∀ U : Submodule K (Vec K (m+1)), finrank K U = 4 →
    planeHeight U ≤ A*B^(4/5:ℝ) →
    2*B^(4/5:ℝ) ≤ c*B/relMinimum U 1 ∧
    ∃ w : Basis (Fin 4) K U, ∀ (x : Point K (m+1)) (hx : x ∈ linearPoints U),
      Height.mulHeight (w.equivFun ⟨x.rep,hx⟩) ≤ c*x.mulHeight/relMinimum U 1 := by
  obtain ⟨c,hc,frames⟩ := minimumFrame_coordinateHeight K (m+1) 4 (by decide)
  obtain ⟨M,hm,first⟩ := firstMinimum_pow_le_planeHeight K (m+1)
  let C := max c (2*(M*A)^(1/4:ℝ))
  refine ⟨C,hc.trans_le (le_max_left ..),?_⟩
  intro B bo U dim small
  have up := zero_lt_one.trans_le (relMinimum_one_le U le_rfl (by omega))
  obtain ⟨b,_,ht⟩ := frames U dim
  refine ⟨?_,b,fun q h ↦ (ht q h).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left ..) q.mulHeight_pos.le) up.le)⟩
  have bp := zero_lt_one.trans_le bo
  have lim := first U (by omega)
  rw [dim] at lim
  have lower := Real.rpow_le_rpow (by positivity) (lim.trans
    (mul_le_mul_of_nonneg_left small (zero_le_one.trans hm))) (by norm_num : (0:ℝ) ≤ 1/4)
  rw [←Real.rpow_natCast_mul up.le,←mul_assoc,Real.mul_rpow (by positivity)
    (Real.rpow_nonneg bp.le _),← Real.rpow_mul bp.le] at lower
  norm_num at lower
  apply (le_div_iff₀ up).mpr
  calc
    _ ≤ 2*B^(4/5:ℝ)*((M*A)^(1/4:ℝ)*B^(1/5:ℝ)) := by gcongr
    _ = 2*(M*A)^(1/4:ℝ)*B := by
      rw [show 2*B^(4/5:ℝ)*((M*A)^(1/4:ℝ)*B^(1/5:ℝ)) =
         2*(M*A)^(1/4:ℝ)*(B^(4/5:ℝ)*B^(1/5:ℝ)) by ring,←Real.rpow_add bp]
      norm_num
    _ ≤ C*B := mul_le_mul_of_nonneg_right (le_max_right ..) bp.le

end DimensionGrowth.SharpSections
