/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.GoodSum
public import DimensionGrowth.Sharp.ProperSurface
import Mathlib.Tactic

/-! Partition by a short hyperplane. Keep the rational low divisors global. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth.SharpCaps
open SharpQuartic

def lowBudget (K : Type) [Field K] [NumberField K] (k : ℕ) (a b d : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∀ F : Poly K (k+3), geoForm 4 F → ∀ B L P : ℝ, 2 ≤ B → 0 < L → 0 < P →
    ∀ S ⊆ atHeight (hypersurface F) B, cap F S 2 L → cap F S 3 P →
      CardBound {q ∈ S | q ∉ offFlats k F B} (c*model a b d B L P)

theorem step (K : Type) [Field K] [NumberField K] (k : ℕ)
    (p q s a b d : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (pr : p ≤ ((k+2:ℕ):ℝ)) (qr : q ≤ ((k+2:ℕ):ℝ)) (sr : s ≤ ((k+2:ℕ):ℝ))
    (pa : liftedPower (k+2) p ≤ a) (qb : liftedPower (k+2) q ≤ b) (sd : liftedPower (k+2) s ≤ d)
    (loss : 1/((k+2:ℕ):ℝ)*↑(3:ℕ)+((k:ℝ)+1/10) ≤ a)
    (est : ∀ δ, 2 ≤ δ → δ ≤ 4 → varietyEstimate K (k+2) δ (· = k) (1/10))
    (prev : estimate K (k+2) p q s) (low : lowBudget K k a b d) :
    estimate K (k+3) a b d := by
  obtain ⟨E,he,through⟩ := normalCover K (k+2) (by omega)
  obtain ⟨A,ha,flat⟩ := low
  obtain ⟨C,hc,good⟩ := goodSum K (k+2) (by omega) p q s a b d E he hp hq hs pr qr sr pa qb sd prev
  obtain ⟨D,hd,bad⟩ := Result.sharpBadHyperplanes K (k+2) 4 (by omega) (by decide)
  obtain ⟨M,hm,piece⟩ := properSection K (k+2) k (by omega) 4 (by decide) le_rfl (1/10) (by norm_num) est
  have ep := zero_lt_one.trans_le he
  refine ⟨A+C+D*E^3*M,by positivity,?_⟩
  intro F geo B L P hb hl hP S sub cl cp
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let R := E*B^(1/((k+2:ℕ):ℝ))
  have hr : 1 ≤ R := one_le_mul_of_one_le_of_one_le he (Real.one_le_rpow bo (by positivity))
  let T := {U : Submodule K (Vec K (k+3)) |
    finrank K U = k+2 ∧ planeHeight U ≤ R ∧ SharpPencil.bad F 4 U}
  let X (U : T) := atHeight ((hypersurface F ∩ linearPoints U.val) ∩ offFlats k F B) B
  have parts := cardBound_of_set_cover (bad F geo R hr) (⋃ i, X i) X
    (fun _ h ↦ Set.mem_iUnion.mp h) (by positivity : 0 ≤ M*B^((k:ℝ)+1/10))
    (fun i ↦ piece F geo.1 i.val i.property.1 (properHyperplane F geo (by decide) _ i.property.1) B hb)
  have small : D*R^3*(M*B^((k:ℝ)+1/10)) ≤ D*E^3*M*model a b d B L P := by
    have le : (B^(1/((k+2:ℕ):ℝ)))^3 * B^((k:ℝ)+1/10) ≤ B^a := by
      rw [←Real.rpow_mul_natCast bp.le,←Real.rpow_add bp]
      exact Real.rpow_le_rpow_of_exponent_le bo loss
    have incl : B^a ≤ model a b d B L P := by
      dsimp [model]
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    exact le_trans (le_of_eq (by dsimp only [R]; ring)) (mul_le_mul_of_nonneg_left
      (le.trans incl) (by positivity : 0 ≤ D*E^3*M))
  have lowCount := flat F geo B L P hb hl hP S sub cl cp
  have goodCount := good F geo B L P hb hl hP S sub cl cp
  rw [add_mul (A+C),add_mul A C]
  refine ((lowCount.union goodCount).union (parts.weaken small)).subset ?_
  intro x hx
  obtain ⟨van,height⟩ := sub hx
  obtain ⟨U,rank,short,inside⟩ := through B bo x height
  by_cases large : x ∈ offFlats k F B
  · by_cases fail : SharpPencil.bad F 4 U
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨U,rank,short,fail⟩,⟨⟨van,inside⟩,large⟩,height⟩)
    · exact Or.inl (Or.inr ⟨hx,U,rank,short,fail,inside⟩)
  · exact Or.inl (Or.inl ⟨hx,large⟩)

end DimensionGrowth.SharpCaps
