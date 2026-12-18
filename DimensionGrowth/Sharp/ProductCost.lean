/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.LineGenerators
import Mathlib.Tactic

/-! A first point of height at most X and a second of height at most
X² divided by the first height. Summing first with the lower exponent
avoids a logarithm. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth.SharpQuartic

theorem productCost {α β : Type*} (p q : ℝ) (hp : 0 < p) (pq : p < q) :
    ∃ C > (0:ℝ), ∀ A M : ℝ, 0 < A → 0 < M →
    ∀ (h : α → ℝ), (∀ x, 1 ≤ h x) → ∀ (S : Set α), ∀ X ≥ (2:ℝ),
    (∀ R ≥ (2:ℝ), CardBound {x ∈ S | h x ≤ R} (A*R^q)) →
    ∀ f : α → Set β, (∀ x ∈ S, h x ≤ X → CardBound (f x) (M*(X^2/h x)^p)) →
    CardBound {y | ∃ x ∈ S, h x ≤ X ∧ y ∈ f x} (C*A*M*X^(p+q)) := by
  let k := q/p-1
  have hk : 0 < k := sub_pos.mpr ((one_lt_div hp).mpr pq)
  let c := 2*(2:ℝ)^k⁻¹
  have cp : 0 < c := by dsimp [c]; positivity
  refine ⟨c*2^q,by positivity,?_⟩
  intro A M ha hm h one S X hx count f each
  have xp : 0 < X := by linarith
  let D := X^p
  have unit : 1 ≤ D := Real.one_le_rpow (by linarith) hp.le
  have pos (x) := zero_lt_one.trans_le (one x)
  let H (x) := h x ^ p
  let L := A*2^q
  have hl : 0 < L := by unfold L; positivity
  have low (R : ℝ) (hr : 1 ≤ R) (_ : R ≤ D) :
      CardBound {x ∈ S | H x ≤ R} (L*R^(k+1)) := by
    have rp := zero_lt_one.trans_le hr
    have t : 1 ≤ R^p⁻¹ := Real.one_le_rpow hr (by positivity)
    refine ((count (2*R^p⁻¹) (by linarith)).subset ?_).weaken (le_of_eq ?_)
    · rintro x ⟨m,le⟩
      exact ⟨m,((Real.le_rpow_inv_iff_of_pos (pos x).le rp.le hp).mpr le).trans (by linarith)⟩
    · rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity),←Real.rpow_mul rp.le,
        inv_mul_eq_div,show k+1 = q/p by unfold k; ring,←mul_assoc]
  have fin := (count X hx).1
  let T := fin.toFinset
  have mem (x) : x ∈ T ↔ x ∈ S ∧ h x ≤ X := fin.mem_toFinset
  have pay := heightInitialReal k hk hl H (fun x ↦ Real.one_le_rpow (one x) hp.le) S D unit low T
    (fun x mx ↦ ⟨((mem x).mp mx).1,
      Real.rpow_le_rpow (pos x).le ((mem x).mp mx).2 hp.le⟩)
  have all := SharpCaps.sumCover T f (fun x ↦ M*(X^2/h x)^p)
    (fun x mx ↦ each x ((mem x).mp mx).1 ((mem x).mp mx).2)
  refine (all.subset ?_).weaken ?_
  · rintro y ⟨x,m,l,a⟩
    exact ⟨x,(mem x).mpr ⟨m,l⟩,a⟩
  calc
    _ = (M*(X^2)^p)*∑ x ∈ T, (H x)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.div_rpow (by positivity) (pos x).le,
        div_eq_mul_inv,←mul_assoc]
    _ ≤ (M*(X^2)^p)*(c*L*D^k) := mul_le_mul_of_nonneg_left pay (by positivity)
    _ = _ := by
      have pow : (X^2)^p * D^k = X^(p+q) := by
        unfold D
        rw [←Real.rpow_natCast_mul xp.le,←Real.rpow_mul xp.le,←Real.rpow_add xp]
        congr 1
        unfold k
        push_cast
        field_simp
        ring
      rw [←pow]
      unfold L
      ring

end DimensionGrowth.SharpQuartic
