/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.PrimePivot
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibilityGrid
import Mathlib.Tactic

/-! The three narrowest coordinates are contracted *together*. As a result
every recursive call costs at most half the budget of the previous one.
No condition on the ratios of widths is needed. -/
@[expose] public noncomputable section
open Module NumberField
open scoped Classical
namespace DimensionGrowth
namespace SharpBox
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

theorem allBad (P : Scales K) (S : Set (Vec K m)) (e : Vec K m ≃ₗ[K] Vec K m)
    (T : Vec ℝ m) (J : Finset (Fin m)) (U A : ℝ)
    (shrink : ∀ g : Vec K m ≃ₗ[K] Vec K m, CardBound ((g '' S) ∩ rectBox (sides J (U/2) T)) A) :
    CardBound {x ∈ (e '' S) ∩ rectBox (sides J U T) | ∀ j ∈ J, P.bad (x j)} A := by
  let d (i : Fin m) : K := if i ∈ J then P.u else 1
  have nz (i) : d i ≠ 0 := by by_cases h : i ∈ J <;> simp [d,h,P.nz]
  let f : Vec K m ≃ₗ[K] Vec K m := LinearEquiv.piCongrRight
    (fun i ↦ LinearEquiv.smulOfNeZero K K (d i) (nz i))
  refine (pullBound f _ (shrink (e.trans f))).subset ?_
  rintro x ⟨⟨⟨y,hy,eq⟩,b⟩,bad⟩
  refine ⟨⟨y,hy,congrArg f eq⟩,fun i ↦ ?_⟩
  change integralWidth (d i * x i) _
  have wi := b i
  by_cases h : i ∈ J
  · simp only [sides,d,h,ite_true] at wi ⊢
    exact P.halve _ _ wi (bad i h)
  · simpa [d,sides,h] using wi

theorem sized (P : Scales K) (hm : 3 ≤ m) {c : ℝ} (hc : 0 < c)
    (S : Set (Vec K m)) (box : squares S c) (T : Vec ℝ m)
    (J : Finset (Fin m)) (card : J.card = 3) {C : ℝ}
    (grid : 4*((3:ℝ)^finrank ℚ K)^m ≤ C)
    (large : 2*3*(P.M^m*c*P.D^(m-2)) ≤ C)
    (n : ℕ) (U : ℝ) (hu : 1 ≤ U) (lo : ∀ i ∉ J, U ≤ T i)
    (small : U ≤ 2^n) (e : Vec K m ≃ₗ[K] Vec K m) :
    CardBound ((e '' S) ∩ rectBox (sides J U T)) (C*U*(∏ i ∈ Jᶜ, T i)) := by
  induction n generalizing U e
  all_goals
    have up := zero_lt_one.trans_le hu
    have lower (i) : U ≤ sides J U T i := by
      by_cases h : i ∈ J <;> simp [sides,h]
      exact lo i h
    have prod : 0 ≤ ∏ i ∈ Jᶜ, T i :=
      Finset.prod_nonneg fun i hi ↦ up.le.trans (lo i (Finset.mem_compl.mp hi))
    by_cases tiny : U ≤ 2
    · have free := (rectangularIntegralGrid K _ fun i ↦ hu.trans (lower i)).1
      rw [sidesProd J card] at free
      refine (free.subset Set.inter_subset_right).weaken ?_
      rw [←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ prod
      have q : U^2 ≤ 4 := by nlinarith
      rw [pow_succ,←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left q (by positivity)).trans
        (by rw [mul_comm]; exact grid)) up.le
  ·
    rw [pow_zero] at small
    linarith
  · rename_i n ih
    have half : 1 ≤ U/2 := by linarith
    have next : U/2 ≤ 2^n := by rw [pow_succ] at small; linarith
    have bad := allBad P S e T J U _ (ih (U/2) half (fun i h ↦
      (half_le_self up.le).trans (lo i h)) next)
    let X := (e '' S) ∩ rectBox (sides J U T)
    let Y (j : ↥J) := {x ∈ X | ¬ P.bad (x j)}
    let G := {x ∈ X | ¬ ∀ j ∈ J, P.bad (x j)}
    have hit : ∀ x ∈ G, ∃ j, x ∈ Y j := by
      rintro x ⟨hx,h⟩
      push Not at h
      obtain ⟨j,hj,unit⟩ := h
      exact ⟨⟨j,hj⟩,hx,unit⟩
    have good := cardBound_of_finite_cover G Y hit (fun j ↦
      unitCount P S e (sides J U T) j hu lower (by simp [sides]) box hc)
    rw [Fintype.card_coe,card,Nat.cast_ofNat,budget hu hm J card] at good
    refine ((bad.union good).subset (fun x hx ↦ ?_)).weaken ?_
    · by_cases h : ∀ j ∈ J, P.bad (x j)
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h⟩
    · linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right large up.le) prod]

end SharpBox
open SharpBox

def Claim.sharpRectangle : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 3 ≤ m → ∀ c > (0:ℝ),
    ∃ C > (0:ℝ), ∀ S : Set (Vec K m), squares S c →
      ∀ (e : Vec K m ≃ₗ[K] Vec K m) (T : Vec ℝ m) (J : Finset (Fin m)) (U : ℝ),
      J.card = 3 → 1 ≤ U → (∀ i ∈ J, T i ≤ U) → (∀ i ∉ J, U ≤ T i) →
      CardBound ((e '' S) ∩ rectBox T) (C*U*(∏ i ∈ Jᶜ, T i))

theorem Result.sharpRectangle : Claim.sharpRectangle := by
  intro K _ _ m hm c hc
  obtain ⟨P⟩ := scalesExist K
  refine ⟨max (4*((3:ℝ)^finrank ℚ K)^m) (2*3*(P.M^m*c*P.D^(m-2))),
    lt_of_lt_of_le (by positivity) (le_max_left ..),?_⟩
  intro S box e T J U card hu hi lo
  obtain ⟨n,_,cap⟩ := exists_nat_pow_near hu (by norm_num : (1:ℝ) < 2)
  refine (sized P hm hc S box T J card (le_max_left ..) (le_max_right ..)
    (n+1) U hu lo cap.le e).subset ?_
  rintro x ⟨hx,w⟩
  refine ⟨hx,fun i ↦ ⟨(w i).1,fun v ↦ ((w i).2 v).trans ?_⟩⟩
  by_cases h : i ∈ J <;> simp [sides,h]
  exact hi i h

end DimensionGrowth
