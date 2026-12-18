/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.CappedDivisors
public import DimensionGrowth.Sharp.BadHyperplanes
import Mathlib.Tactic

/-! The two-dimensional base and functoriality of the bounds per linear space. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpCaps

def Claim.quarticCappedSurface : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C > (0:ℝ), ∀ F : Poly K 4, geoForm 4 F →
    ∀ B L : ℝ, 2 ≤ B → 0 < L → ∀ S ⊆ atHeight (hypersurface F) B, cap F S 2 L →
      CardBound S (C*(B^(7/4:ℝ)+L*B))

theorem Result.quarticCappedSurface : Claim.quarticCappedSurface := by
  intro K _ _
  obtain ⟨a,ha,lines⟩ := Result.quarticCappedDivisors K 1
  obtain ⟨M,hm,c,hc,off⟩ := Result.sharpSurfaceOffLines K 4 le_rfl
  refine ⟨c+a*M+a,by positivity,?_⟩
  intro F geo B L hb hl S sub cl
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨T,incl,size,rest⟩ := off F geo B hb
  have hit := lines F geo B L bo hl S sub cl T incl
  rw [pow_one,show ((↑(1:ℕ):ℝ)+1)/2 = 1 by norm_num,Real.rpow_one] at hit
  refine ((rest.union hit).subset ?_).weaken ?_
  · intro q h
    by_cases inside : ∃ U ∈ T, q ∈ linearPoints U
    · exact Or.inr ⟨h,inside⟩
    · exact Or.inl ⟨sub h,fun U hu mem ↦ inside ⟨U,hu,mem⟩⟩
  · have s : (T.card:ℝ)*B ≤ M*B^(7/4:ℝ) := by
      refine (mul_le_mul_of_nonneg_right size bp.le).trans_eq ?_
      rw [mul_assoc,←Real.rpow_add_one bp.ne',show (3/4:ℝ)+1=7/4 by norm_num]
    have h := mul_le_mul_of_nonneg_left s ha.le
    linarith [show 0 ≤ a*B^(7/4:ℝ) by positivity,show 0 ≤ (c+a*M)*(L*B) by positivity]

namespace SharpCaps
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

theorem frameTransferThree {δ u v : ℕ} {B L P J C X : ℝ} (_bp : 0 < B) (hc : 0 < C)
    (F : Poly K n) (geo : geoForm δ F) (S : Set (Point K n)) (sub : S ⊆ atHeight (hypersurface F) B)
    (cl : cap F S 2 L) (cp : cap F S u P) (cj : cap F S v J)
    (U : Submodule K (Vec K n)) (dim : finrank K U = m) (pos : 0 < m)
    (good : ¬SharpPencil.bad F δ U) (w : Basis (Fin m) K U)
    (ht : ∀ (x : Point K n) (hx : x ∈ linearPoints U),
      Height.mulHeight (w.equivFun ⟨x.rep,hx⟩) ≤ C*x.mulHeight/relMinimum U 1)
    (bound : ∀ G : Poly K m, geoForm δ G → ∀ T ⊆ atHeight (hypersurface G) (C*B/relMinimum U 1),
      cap G T 2 L → cap G T u P → cap G T v J → CardBound T X) :
    CardBound (S ∩ linearPoints U) X := by
  let G := linearPullback (frameEmbedding w) F
  have im : (frameEmbedding w).range = U := by
    rw [frameEmbedding,LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr w.equivFun.symm.surjective),Submodule.range_subtype]
  have integral : geoForm δ G := Classical.byContradiction fun h ↦ good ⟨m,_,im,h⟩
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
  obtain ⟨finite,num⟩ := bound G integral T inc (trans cl) (trans cp) (trans cj)
  let _ := finite.fintype
  let g (x : A) : T := ⟨f x,x,rfl⟩
  have ig : Function.Injective g := fun _ _ h ↦ inj (congrArg Subtype.val h)
  exact ⟨Finite.of_injective g ig,(Nat.cast_le.mpr (Nat.card_le_card_of_injective g ig)).trans num⟩

theorem frameTransfer {δ u : ℕ} {B L P C X : ℝ} (_bp : 0 < B) (hc : 0 < C)
    (F : Poly K n) (geo : geoForm δ F) (S : Set (Point K n)) (sub : S ⊆ atHeight (hypersurface F) B)
    (cl : cap F S 2 L) (cp : cap F S u P)
    (U : Submodule K (Vec K n)) (dim : finrank K U = m) (pos : 0 < m)
    (good : ¬SharpPencil.bad F δ U) (w : Basis (Fin m) K U)
    (ht : ∀ (x : Point K n) (hx : x ∈ linearPoints U),
      Height.mulHeight (w.equivFun ⟨x.rep,hx⟩) ≤ C*x.mulHeight/relMinimum U 1)
    (bound : ∀ G : Poly K m, geoForm δ G → ∀ T ⊆ atHeight (hypersurface G) (C*B/relMinimum U 1),
      cap G T 2 L → cap G T u P → CardBound T X) :
    CardBound (S ∩ linearPoints U) X := by
  exact frameTransferThree _bp hc F geo S sub cl cp cp U dim pos good w ht
    (fun G geo T sub c d _ ↦ bound G geo T sub c d)

end SharpCaps
end DimensionGrowth
