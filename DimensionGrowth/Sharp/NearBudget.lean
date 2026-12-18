/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.NearTags
public import DimensionGrowth.Sharp.Numerics
import Mathlib.Tactic

/-! Cancellation of the Plücker height in the count for one type. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth.SharpNear

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {B R c η : ℝ}
  {C A : Submodule K (Vec K n)} {S T : Set (Vec K n)}

theorem oneType (hr : 1 ≤ R) (le : R ≤ B) (hc : 0 < c)
    (box : S ⊆ integralBox K n B) (sub : A ≤ C)
    (small : thin (integralBoxSpan A R) (finrank K (integralBoxSpan A R)-1) S)
    (centred : T ⊆ S) (sep : separated C R T) (img : imageLimit S A R B η c)
    (budget : ∀ (j : ℕ), 1 ≤ j → ∀ J > (0:ℝ),
      R^j/J*(J*B^((n:ℝ)-j-2+η))*(B/R)^(j-1) ≤ B^((n:ℝ)-2)) :
    CardBound (targets S T A R)
      (diffConst K n*c*packConst K n*B^((n:ℝ)-2)) := by
  let U := integralBoxSpan A R
  let H := {h ∈ (A : Set _) ∩ integralBox K n R | h ≠ 0}
  let j := finrank K U
  let J := planeHeight U
  have jp : 0 < J := zero_lt_one.trans_le (Height.one_le_mulHeight _)
  have rp := zero_lt_one.trans_le hr
  have bp := rp.trans_le le
  have pc := packPos K n
  have dc := diffPos K n
  by_cases pos : 1 ≤ j
  case neg =>
    have bot : U = ⊥ := Submodule.finrank_eq_zero.mp (by dsimp [j] at pos; omega)
    have eq : targets S T A R = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro x ⟨_,y,_,diff,width,ne⟩
      have m : x-y ∈ U := Submodule.subset_span ⟨diff,width⟩
      rw [bot,Submodule.mem_bot] at m
      exact ne (sub_eq_zero.mp m)
    rw [eq]
    exact ⟨Set.finite_empty,by rw [Set.ncard_empty,Nat.cast_zero]; positivity⟩
  have number : CardBound H (diffConst K n*(R^j/J)) :=
    (shortCount A hr).subset fun _ h ↦ h.1
  let part (h : H) := {x ∈ S | x-h.val ∈ T}
  have cost (h : H) : CardBound (part h)
      (c*(J*B^((n:ℝ)-j-2+η))*(packConst K n*(B/R)^(j-1))) :=
    tag rp le box small ((integralBoxSpan_le ..).trans sub) centred sep h.val
      (img h.val h.property.1.1 h.property.1.2 h.property.2)
  refine (cardBound_of_set_cover number (targets S T A R) part ?_ (by positivity) cost).weaken ?_
  · rintro x ⟨hx,y,hy,m,w,ne⟩
    exact ⟨⟨x-y,⟨m,w⟩,sub_ne_zero.mpr ne⟩,hx,by simpa using hy⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (budget j pos J jp)
      (by positivity : 0 ≤ diffConst K n*c*packConst K n))
    exact le_of_eq (by ring)

theorem regular {ρ t : ℝ} {m : ℕ} (hb : 1 ≤ B) (hc : 0 < c) (he : 0 < η)
    (slack : η < ρ) (smallρ : ρ ≤ 1) (gap : (finrank K C:ℝ)*ρ < t)
    (A : Fin m → Submodule K (Vec K n)) (sub : ∀ i, A i ≤ C)
    (box : S ⊆ integralBox K n B) (imgs : CardBound (C.mkQ '' S) (c*B^((n:ℝ)-2-t)))
    (types : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x-y ∈ C →
      x-y ∈ integralBox K n (B^(1-ρ)) → ∃ i, x-y ∈ A i)
    (small : ∀ i, let U := integralBoxSpan (A i) (B^(1-ρ))
                  thin U (finrank K U-1) S)
    (img : ∀ i, imageLimit S (A i) (B^(1-ρ)) B η c) :
    CardBound S ((c*packConst K n+m*(diffConst K n*c*packConst K n))*B^((n:ℝ)-2)) := by
  let R := B^(1-ρ)
  have hr : 1 ≤ R := Real.one_le_rpow hb (by linarith)
  have rp := zero_lt_one.trans_le hr
  have le : R ≤ B := by
    simpa using (Real.rpow_le_rpow_of_exponent_le hb (by linarith : 1-ρ ≤ (1:ℝ)))
  have pc := packPos K n
  have dc := diffPos K n
  have bp := zero_lt_one.trans_le hb
  have fin : S.Finite := (translatedBox_minima (⊤ : Submodule K (Vec K n)) 0 B hb).1.subset
    fun _ h ↦ ⟨show _ ∈ (⊤ : Submodule K (Vec K n)) from Submodule.mem_top,box h⟩
  obtain ⟨T,ts,sep,hit⟩ := centres C S R fin
  obtain ⟨first,second⟩ := Result.sharpNeighbourBudget n (finrank K C) B ρ η t hb he slack gap
  have count : CardBound T (c*packConst K n*B^((n:ℝ)-2)) := by
    have full : thin C (finrank K C) S := fun _ _ ↦ ⟨C,le_rfl,fun _ _ h ↦ h⟩
    apply (countByImage rp le box full le_rfl ts sep (imgs.subset (Set.image_mono ts))).weaken
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left first
      (by positivity : 0 ≤ c*packConst K n))
  let parts (i : Fin m) := targets S T (A i) R
  have cost i := oneType hr le hc box (sub i) (small i) ts sep (img i) second
  have rest := cardBound_of_finite_cover (S \ T) parts (by
    rintro x ⟨hx,miss⟩
    obtain ⟨y,hy,dir,w⟩ := hit x hx miss
    have ne : x ≠ y := fun eq ↦ miss (eq ▸ hy)
    obtain ⟨i,inside⟩ := types x hx y (ts hy) ne dir w
    exact ⟨i,hx,y,hy,inside,w,ne⟩) cost
  rw [Fintype.card_fin] at rest
  rw [add_mul,mul_assoc (m:ℝ)]
  exact (count.union rest).subset fun x hx ↦ or_iff_not_imp_left.mpr fun miss ↦ ⟨hx,miss⟩

end DimensionGrowth.SharpNear
