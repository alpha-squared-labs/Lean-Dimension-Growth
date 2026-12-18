/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.QuarticCurveWeights
public import DimensionGrowth.Sharp.QuarticPairs
import Mathlib.Tactic

/-! Transfer the actual points on the selected lines to the minimum
frame, keeping the cap imposed in the ambient coordinates. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpCaps
open SharpQuartic

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def linePart (S : Set (Point K n)) (I : Finset (Submodule K (Vec K n))) :=
  {p ∈ S | ∃ V ∈ I, p ∈ linearPoints V}

theorem longFrame (K : Type) [Field K] [NumberField K] (n : ℕ) (E : ℝ) (_he : 1 ≤ E) :
    ∃ A > (0:ℝ), ∀ F : Poly K n, geoForm 4 F → ∀ B W : ℝ, 2 ≤ B → 0 < W →
      ∀ S ⊆ atHeight (hypersurface F) B, cap F S 2 W →
      ∀ U : Submodule K (Vec K n), finrank K U = 4 → planeHeight U ≤ E*B → ¬SharpPencil.bad F 4 U →
      ∀ I : Finset (Submodule K (Vec K n)), (∀ V ∈ I, V ∈ onLines F ∧ V ≤ U) →
      CardBound (linePart S I) (A*((I.card:ℝ)+W*B*(relMinimum U 1)⁻¹)) := by
  obtain ⟨c,hc₀,frames⟩ := minimumFrame_coordinateHeight K n 4 (by decide)
  obtain ⟨M,hm,mins⟩ := latticeMinima K n
  obtain ⟨a,ha,lines⟩ := Result.quarticLineCost K
  let C := max c (2*M*E)
  have hc : 0 < C := hc₀.trans_le (le_max_left ..)
  refine ⟨a+a*C,by positivity,?_⟩
  intro F geo B W hb hw S sub cl U dim small good I selected
  have bp : 0 < B := by linarith
  have up := zero_lt_one.trans_le (relMinimum_one_le U le_rfl (by omega))
  obtain ⟨w,_,ht₀⟩ := frames U dim
  have ht (x : Point K n) (hx : x ∈ linearPoints U) :=
    (ht₀ x hx).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show c ≤ C from le_max_left ..) x.mulHeight_pos.le) up.le)
  have high : 2 ≤ C*B/relMinimum U 1 := by
    have lim := (mins U).2.1
    rw [dim] at lim
    have le : relMinimum U 1 ≤ M*planeHeight U := by
      apply le_trans _ lim
      rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : Fin 4))]
      exact le_mul_of_one_le_left up.le (Finset.one_le_prod₀ fun j _ ↦ relMinimum_one_le U (by omega)
        (by rw [dim];omega))
    apply (le_div_iff₀ up).mpr
    calc
      _ ≤ 2*(M*(E*B)) := by gcongr; exact le.trans (by gcongr)
      _ = (2*M*E)*B := by ring
      _ ≤ C*B := mul_le_mul_of_nonneg_right (le_max_right ..) bp.le
  let G := linearPullback (frameEmbedding w) F
  have im : (frameEmbedding w).range = U := by
    rw [frameEmbedding,LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr w.equivFun.symm.surjective),Submodule.range_subtype]
  have integral : geoForm 4 G := Classical.byContradiction fun h ↦ good ⟨4,_,im,h⟩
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

  let inv (V : Submodule K (Vec K n)) := V.comap (frameEmbedding w)
  have eq (V) (hv : V ∈ I) : (inv V).map (frameEmbedding w) = V := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hx
      have ran : x ∈ (frameEmbedding w).range := im.symm ▸ (selected V hv).2 hx
      obtain ⟨z,rfl⟩ := ran
      exact ⟨z,hx,rfl⟩
  let J := I.image inv
  have incl : ↑J ⊆ linearDivisors G := by
    intro V hv
    obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp hv
    have dim := (Submodule.equivMapOfInjective _ (frameEmbedding_injective w) (inv Y)).finrank_eq
    rw [eq Y hy] at dim
    exact ⟨dim.trans (selected Y hy).1.1,fun z hz ↦
      (eval_linearPullback _ _ _).trans ((selected Y hy).1.2 _ hz)⟩
  have cost := lines G integral _ W high hw T inc (trans cl) J incl
  let P := linePart S I
  have mem (x : P) : x.val ∈ A := by
    obtain ⟨h,V,hv,hx⟩ := x.property
    exact ⟨h,(selected _ hv).2 hx⟩
  let lift (x : P) : A := ⟨x.val,mem x⟩
  have target : Set.range (fun x : P ↦ f (lift x)) ⊆ linePart T J := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨V,hv,hx⟩ := x.property.2
    refine ⟨⟨_,rfl⟩,inv V,Finset.mem_image_of_mem inv hv,?_⟩
    apply (framePoint_mem_subspace w (q (lift x)) (inv V)).mpr
    rw [eq V hv]
    exact hx
  have image := cost.subset target
  have mono : Function.Injective (fun x : P ↦ f (lift x)) :=
    fun x y h ↦ Subtype.ext (congrArg (fun z : A ↦ z.val) (inj h))
  have card := image.2
  rw [Set.ncard_range_of_injective mono,Nat.card_coe_set_eq] at card
  refine ⟨(atHeight_finite _ _).subset (fun _ hx ↦ sub hx.1),card.trans ?_⟩
  have num : (J.card:ℝ) ≤ I.card := Nat.cast_le.mpr Finset.card_image_le
  rw [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left num ha.le,show 0 ≤ a*C*I.card by positivity,
    show 0 ≤ a*W*B*(relMinimum U 1)⁻¹ by positivity]

end DimensionGrowth.SharpCaps
