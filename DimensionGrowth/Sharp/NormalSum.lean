/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ThreeCaps
public import DimensionGrowth.Sharp.NormalSurface
import Mathlib.Tactic

/-! A step with a better bound on stable hyperplanes. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth.SharpNormal
open SharpCaps
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}

theorem frameRegular {B L P C X : ℝ} (hc : 0 < C)
    (F : Poly K n) (geo : geoForm 3 F) (S : Set (Point K n)) (sub : S ⊆ atHeight (hypersurface F) B)
    (cl : cap F S 2 L) (cp : cap F S 3 P)
    (U : Submodule K (Vec K n)) (dim : finrank K U = m) (pos : 0 < m)
    (ok : stable (geometric F) (baseSpace U)) (w : Basis (Fin m) K U)
    (ht : ∀ (x : Point K n) (hx : x ∈ linearPoints U),
      Height.mulHeight (w.equivFun ⟨x.rep,hx⟩) ≤ C*x.mulHeight/relMinimum U 1)
    (bound : ∀ G : Poly K m, geoForm 3 G → regular (geometric G) →
      ∀ T ⊆ atHeight (hypersurface G) (C*B/relMinimum U 1), cap G T 2 L → cap G T 3 P → CardBound T X) :
    CardBound (S ∩ linearPoints U) X := by
  let G := linearPullback (frameEmbedding w) F
  obtain ⟨integral,reg⟩ := inFrame geo.1 ok w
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
  obtain ⟨finite,num⟩ := bound G integral reg T inc (trans cl) (trans cp)
  let _ := finite.fintype
  let g (x : A) : T := ⟨f x,x,rfl⟩
  have ig : Function.Injective g := fun _ _ h ↦ inj (congrArg Subtype.val h)
  exact ⟨Finite.of_injective g ig,(Nat.cast_le.mpr (Nat.card_le_card_of_injective g ig)).trans num⟩

def regEstimate (K : Type) [Field K] [NumberField K] (r : ℕ) (p q s t : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ F : Poly K r, geoForm 3 F → regular (geometric F) → ∀ B L P J : ℝ, 2 ≤ B → 0 < L → 0 < P → 0 < J → L^3 ≤ J →
    ∀ S ⊆ atHeight (hypersurface F) B, cap F S 2 (cubeCap L) → cap F S 3 (cubeCap P) →
      CardBound S (C*budget p q s t B L P J)

theorem sumRegular
    (K : Type) [Field K] [NumberField K] (r : ℕ) (hr : 1 ≤ r)
    (p q s t a b d e E : ℝ) (he : 1 ≤ E)
    (mp : momentAt K r p 0) (mq : momentAt K r q 0) (ms : momentAt K r s 0) (mt : momentAt K r t 0)
    (pa : nextExponent 0 r p ≤ a) (qb : nextExponent 0 r q ≤ b)
    (sd : nextExponent 0 r s ≤ d) (te : nextExponent 0 r t ≤ e)
    (prev : regEstimate K r p q s t) :
    ∃ C > (0:ℝ), ∀ F : Poly K (r+1), geoForm 3 F → ∀ B L P J : ℝ, 2 ≤ B → 0 < L → 0 < P → 0 < J → L^3 ≤ J →
      ∀ S ⊆ atHeight (hypersurface F) B, cap F S 2 (cubeCap L) → cap F S 3 (cubeCap P) →
      CardBound {x ∈ S | ∃ U : Submodule K (Vec K (r+1)), finrank K U = r ∧
        planeHeight U ≤ E*B^(1/(r:ℝ)) ∧ stable (geometric F) (baseSpace U) ∧ x ∈ linearPoints U}
          (C*budget a b d e B L P J) := by
  obtain ⟨c,hc,heights⟩ := scaleHeight K r hr E he
  obtain ⟨A,hA,first⟩ := weightSum K r hr p c E 0 mp hc he
  obtain ⟨D,hD,second⟩ := weightSum K r hr q c E 0 mq hc he
  obtain ⟨G,hG,third⟩ := weightSum K r hr s c E 0 ms hc he
  obtain ⟨V,hV,fourth⟩ := weightSum K r hr t c E 0 mt hc he
  obtain ⟨_,_,all⟩ := Result.sharpFrameCount K (r+1) r
  obtain ⟨M,hm,lower⟩ := prev
  refine ⟨M*(A+D+G+V),by positivity,?_⟩
  intro F geo B L P J hb hl hP hJ scale S inc cl cp
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let R := E*B^(1/(r:ℝ))
  have high : 1 ≤ R := one_le_mul_of_one_le_of_one_le he (Real.one_le_rpow bo (by positivity))
  let X := {U : Submodule K (Vec K (r+1)) | finrank K U = r ∧ planeHeight U ≤ R ∧ stable (geometric F) (baseSpace U)}
  have fin : X.Finite := (all R high).1.subset (fun _ h ↦ ⟨h.1,h.2.1⟩)
  let T := fin.toFinset
  let H (U : Submodule K (Vec K (r+1))) := c*B/relMinimum U 1
  let pts (U) := S ∩ linearPoints U
  have each (U) (hu : U ∈ T) : CardBound (pts U) (M*budget p q s t (H U) L P J) := by
    obtain ⟨dim,size,good⟩ := fin.mem_toFinset.mp hu
    obtain ⟨large,w,ht⟩ := heights B bo U dim size
    exact frameRegular hc F geo S inc cl cp U dim hr good w ht
      (fun Y hY reg ↦ lower Y hY reg (H U) L P J large hl hP hJ scale)
  have cover := sumCover T pts (fun U ↦ M*budget p q s t (H U) L P J) each
  refine (cover.subset ?_).weaken ?_
  · rintro x ⟨mem,U,dim,small,good,hit⟩
    exact ⟨U,fin.mem_toFinset.mpr ⟨dim,small,good⟩,mem,hit⟩
  have ok (U) (hu : U ∈ T) : finrank K U = r ∧ planeHeight U ≤ E*B^(1/(r:ℝ)) :=
    ⟨(fin.mem_toFinset.mp hu).1,(fin.mem_toFinset.mp hu).2.1⟩
  have t1 : ∑ U ∈ T, (H U)^p ≤ (A+D+G+V)*B^a := (first B bo T ok).trans
    (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le bo pa) (by positivity) (by positivity))
  have t2 : ∑ U ∈ T, (H U)^q ≤ (A+D+G+V)*B^b := (second B bo T ok).trans
    (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le bo qb) (by positivity) (by positivity))
  have t3 : ∑ U ∈ T, (H U)^s ≤ (A+D+G+V)*B^d := (third B bo T ok).trans
    (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le bo sd) (by positivity) (by positivity))
  have t4 : ∑ U ∈ T, (H U)^t ≤ (A+D+G+V)*B^e := (fourth B bo T ok).trans
    (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le bo te) (by positivity) (by positivity))
  simp only [budget,model,←Finset.mul_sum,Finset.sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add t1 (mul_le_mul_of_nonneg_left t2 hl.le))
    (mul_le_mul_of_nonneg_left t3 hP.le)) (mul_le_mul_of_nonneg_left t4 hJ.le)) hm.le).trans_eq
  ring

theorem baseEstimate (K : Type) [Field K] [NumberField K] :
    regEstimate K 4 (7/4) 0 0 0 := by
  obtain ⟨C,hc,base⟩ := Result.cubicRegularSurface K
  refine ⟨C,hc,?_⟩
  intro F geo reg B L P J hb hl hp hj high S sub cl _
  refine (base F geo reg B L hb hl S sub cl).weaken (mul_le_mul_of_nonneg_left ?_ hc.le)
  simp only [budget,model,Real.rpow_zero,mul_one]
  linarith

end DimensionGrowth.SharpNormal
