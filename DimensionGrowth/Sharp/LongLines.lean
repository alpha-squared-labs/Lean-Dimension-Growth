/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.LongFrame
public import DimensionGrowth.Sharp.ExceptionalMoment
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.LineCount
import Mathlib.Tactic

/-! The long-line estimate under the geometric exception condition.
All original heights refer to a common ambient space. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth
open SharpQuartic SharpCaps

theorem capOffShortLines (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ c > (0:ℝ), ∀ F : Poly K n, ∀ B D : ℝ, 2 ≤ B → 1 ≤ D → D ≤ B^2 →
    ∀ S ⊆ atHeight (hypersurface F) B, (∀ p ∈ S, ∀ U ∈ onLines F, p ∈ linearPoints U → D < planeHeight U) →
    cap F S 2 (c*B/Real.sqrt D) := by
  obtain ⟨A,ha,lines⟩ := lineCount K n
  refine ⟨Real.sqrt (2*A),by positivity,?_⟩
  intro F B D hb hd small S sub away U dim van
  have dp := zero_lt_one.trans_le hd
  by_cases h : (S ∩ linearPoints U).Nonempty
  · obtain ⟨p,hp,hU⟩ := h
    have height := away p hp U ⟨dim,van⟩ hU
    refine ((lines U dim B hb).subset (S:=S ∩ linearPoints U) (fun _ hx ↦ ⟨hx.2,(sub hx.1).2⟩)).weaken ?_
    have le : 1 ≤ B^2/D := (one_le_div dp).mpr small
    calc
      _ ≤ A*(B^2/D + B^2/D) := mul_le_mul_of_nonneg_left (add_le_add le
        (div_le_div_of_nonneg_left (sq_nonneg _) dp height.le)) ha.le
      _ = _ := by rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt dp.le]; ring
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact ⟨Set.finite_empty,by simp; positivity⟩

def Claim.quarticLongLines : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n g : ℕ) (E : ℝ), 1 ≤ E →
    ∃ C > (0:ℝ), ∀ F : Poly K (n+1), geoForm 4 F →
    ∀ B R D : ℝ, 2 ≤ B → 1 ≤ R → R ≤ E*B → 1 ≤ D → D ≤ B^2 →
    ∀ S ⊆ atHeight (hypersurface F) B, (∀ p ∈ S, ∀ U ∈ onLines F, p ∈ linearPoints U → D < planeHeight U) →
    ∀ (T : Finset (Submodule K (Vec K (n+1)))) (I : Submodule K (Vec K (n+1)) →
      Finset (Submodule K (Vec K (n+1)))),
    (∀ U ∈ T, finrank K U = 4 ∧ planeHeight U ≤ R ∧ ¬SharpPencil.bad F 4 U ∧
      ∀ L ∈ I U, L ∈ onLines F ∧ L ≤ U) →
    ∀ V : Set (Vec (Alg K) (4*(n+1))), complexity V g → dimAtMost V ((4*(n+1)-1:ℕ):ℤ) →
    (∀ z : Fin 4 → Vec K (n+1), LinearIndependent K z →
      let U := Submodule.span K (Set.range z)
      U ∈ T → g < (I U).card → geometricFrame z ∈ V) →
    CardBound {p | ∃ U ∈ T, p ∈ linePart S (I U)}
      (C*((∑ U ∈ T, ((I U).card:ℝ)) + B^2/D*R^(n+1) + B^2/Real.sqrt D*R^((n:ℝ)+1/2)))

set_option maxHeartbeats 800000 in
theorem Result.quarticLongLines : Claim.quarticLongLines := by
  intro K _ _ n g E he
  obtain ⟨A,ha,minima⟩ := sharpExceptionalMoment K n 3 1 g 1 (by norm_num) (by norm_num)
  obtain ⟨L,hl,all⟩ := sharpFrameCount K (n+1) 4
  obtain ⟨c,hc,bound⟩ := capOffShortLines K (n+1)
  obtain ⟨M,hm,frames⟩ := longFrame K (n+1) E he
  let C := M+g*c^2*L+M*c*A
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro F geo B R D hb hr er hd small S sub away T I data V cx dim exc
  have bp : 0 < B := by linarith
  have dp := zero_lt_one.trans_le hd
  have rp := zero_lt_one.trans_le hr
  let W := c*B/Real.sqrt D
  have wp : 0 < W := by unfold W; positivity
  have capS : cap F S 2 W := bound F B D hb hd small S sub away
  let bad (U) := g < (I U).card
  let P := T.filter bad
  have sum : ∑ U ∈ P, (relMinimum U 1)⁻¹ ≤ A*R^((n:ℝ)+1/2) := by
    have test := minima R hr P (fun U h ↦ by
      obtain ⟨d,s,_⟩ := data _ (Finset.mem_filter.mp h).1
      exact ⟨d,s⟩) V cx dim (fun z hz h ↦ exc z hz (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)
    norm_num at test
    convert test using 3
    ring
  have count : (T.card:ℝ) ≤ L*R^(n+1) := by
    have sub' : ↑T ⊆ {U : Submodule K (Vec K (n+1)) | finrank K U = 4 ∧ planeHeight U ≤ R} :=
      fun U h ↦ ⟨(data _ h).1,(data _ h).2.1⟩
    simpa only [Set.ncard_coe_finset] using ((all R hr).subset sub').2
  let w U := M*(I U).card+g*W^2+M*W*B*(if bad U then (relMinimum U 1)⁻¹ else 0)
  have per (U) (hu : U ∈ T) : CardBound (linePart S (I U)) (w U) := by
    obtain ⟨rank,ht,good,sel⟩ := data U hu
    unfold w
    split
    · exact (frames F geo B W hb wp S sub capS U rank (ht.trans er) good _ sel).weaken
        (by linarith only [show 0 ≤ (g:ℝ)*W^2 by positivity])
    next small =>
      have few : (↑(I U).card:ℝ) ≤ g := Nat.cast_le.mpr (le_of_not_gt small)
      have total := sumCover (I U) (fun V ↦ S ∩ linearPoints V) (fun _ ↦ W^2)
        (fun V hv ↦ capS V (sel V hv).1.1 (sel V hv).1.2)
      refine (total.subset ?_).weaken ?_
      · rintro p ⟨h,V,hv,mem⟩
        exact ⟨V,hv,h,mem⟩
      · rw [Finset.sum_const,nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_right few (sq_nonneg W),show 0 ≤ M*(I U).card by positivity]
  refine (sumCover T (fun U ↦ linePart S (I U)) w per).weaken ?_
  unfold w
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ←Finset.mul_sum,←Finset.mul_sum,←Finset.sum_filter]
  let N := ∑ U ∈ T, ((I U).card:ℝ)
  have hN : 0 ≤ N := Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _)
  calc
    _ ≤ M*N + L*R^(n+1)*(g*W^2) + M*W*B*(A*R^((n:ℝ)+1/2)) := by
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right count (by positivity)))
        (mul_le_mul_of_nonneg_left sum (by positivity))
    _ = M*N + g*c^2*L*(B^2/D*R^(n+1)) + M*c*A*(B^2/Real.sqrt D*R^((n:ℝ)+1/2)) := by
      unfold W
      rw [div_pow,Real.sq_sqrt dp.le]
      ring
    _ ≤ _ := by
      rw [mul_add C,mul_add C]
      have a : M ≤ C := by unfold C; exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
      have b : (g:ℝ)*c^2*L ≤ C := by unfold C; exact (le_add_of_nonneg_left hm.le).trans (le_add_of_nonneg_right (by positivity))
      have d : M*c*A ≤ C := le_add_of_nonneg_left (by positivity)
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right a hN)
        (mul_le_mul_of_nonneg_right b (by positivity))) (mul_le_mul_of_nonneg_right d (by positivity))

end DimensionGrowth
