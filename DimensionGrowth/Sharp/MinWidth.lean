/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.Rectangle
import Mathlib.Tactic

/-! Use the third smallest side as the pivot width, even when it is much
larger than the lower bound shared by all the sides. -/
public noncomputable section
open scoped Classical
namespace DimensionGrowth
open SharpBox

theorem threeSmallSides {m : ℕ} (hm : 3 ≤ m) (T : Vec ℝ m) (B : ℝ)
    (lo : ∀ i, B ≤ T i) (hb : 1 ≤ B) :
    ∃ J : Finset (Fin m), ∃ U ≥ (1:ℝ), J.card = 3 ∧ (∀ i ∈ J, T i ≤ U) ∧
      (∀ i ∉ J, U ≤ T i) ∧ B^2*U ≤ ∏ i ∈ J, T i := by
  have h : Finset.univ.Nonempty (α:=Fin m) := Finset.card_pos.mp (by simp; omega)
  obtain ⟨i,hi,mi⟩ := Finset.exists_min_image _ T h
  let A := Finset.univ.erase i
  have ca : A.card = m-1 := by simp [A]
  obtain ⟨j,hj,mj⟩ := Finset.exists_min_image A T (Finset.card_pos.mp (by omega))
  let D := A.erase j
  have cd : D.card = m-2 := by rw [show D = _ from rfl,Finset.card_erase_of_mem hj,ca]; omega
  obtain ⟨k,hk,mk⟩ := Finset.exists_min_image D T (Finset.card_pos.mp (by omega))
  have ji := (Finset.mem_erase.mp hj).1
  obtain ⟨kj,ka⟩ := Finset.mem_erase.mp hk
  have ki := (Finset.mem_erase.mp ka).1
  refine ⟨{i,j,k},T k,hb.trans (lo k),by simp [ji.symm,ki.symm,kj.symm],?_,?_,?_⟩
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro a (rfl|rfl|rfl)
    · exact mi _ (Finset.mem_univ _)
    · exact mj _ ka
    · exact le_rfl
  · intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
    exact mk a (Finset.mem_erase.mpr ⟨ha.2.1,Finset.mem_erase.mpr ⟨ha.1,Finset.mem_univ _⟩⟩)
  · simp only [Finset.prod_insert (show i ∉ ({j,k}:Finset (Fin m)) by simp [ji.symm,ki.symm]),
      Finset.prod_insert (show j ∉ ({k}:Finset (Fin m)) by simp [kj.symm]),Finset.prod_singleton,
      ← mul_assoc,sq]
    have bp := zero_le_one.trans hb
    exact mul_le_mul_of_nonneg_right (mul_le_mul (lo i) (lo j) bp (bp.trans (lo i))) (bp.trans (lo k))

theorem sharpRectangleFactors (K : Type) [Field K] [NumberField K] (m : ℕ) (hm : 3 ≤ m)
    (c : ℝ) (hc : 0 < c) : ∃ C > (0:ℝ), ∀ S : Set (Vec K m), squares S c →
      ∀ (e : Vec K m ≃ₗ[K] Vec K m) (w : Vec ℝ m) (B : ℝ),
      1 ≤ B → (∀ i, 1 ≤ w i) →
      CardBound ((e '' S) ∩ rectBox (fun i ↦ w i * B)) (C*B^(m-2)*(∏ i, w i)) := by
  obtain ⟨C,hC,rect⟩ := Result.sharpRectangle K m hm c hc
  refine ⟨C,hC,?_⟩
  intro S sqs e w B hb units
  let T := fun i ↦ w i * B
  have bp := zero_lt_one.trans_le hb
  have lo (i) : B ≤ T i := le_mul_of_one_le_left bp.le (units i)
  obtain ⟨J,U,hu,card,low,high,mass⟩ := threeSmallSides hm T B lo hb
  refine (rect S sqs e T J U card hu low high).weaken ?_
  apply le_of_mul_le_mul_left _ (pow_pos bp 2)
  calc
    _ = C*(B^2*U)*(∏ i ∈ Jᶜ, T i) := by ring
    _ ≤ C*(∏ i ∈ J, T i)*(∏ i ∈ Jᶜ, T i) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mass hC.le)
        (Finset.prod_nonneg fun i _ ↦ bp.le.trans (lo i))
    _ = C * ∏ i, T i := by rw [mul_assoc,J.prod_mul_prod_compl]
    _ = _ := by
      dsimp only [T]
      rw [Finset.prod_mul_distrib, Fin.prod_const]
      have split : B^m = B^(m-2)*B^2 := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
      rw [split]
      ring

end DimensionGrowth
