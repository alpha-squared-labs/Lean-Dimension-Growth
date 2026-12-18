/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.LocalDistinguished
public import DimensionGrowth.Sharp.HeavyThin
import Mathlib.Tactic

/-! Re-test the five-coordinate condition after taking each layer. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth.SharpHeavy
open SharpNear

def collisions {K : Type} [Field K] (L : Vec K 9 →ₗ[K] Vec K 7)
    (w : Vec ℝ 7) (X : Set (Vec K 9)) := {x ∈ X | ¬distinguishedByFive (L '' X) w (L x)}

theorem layerSum (lattice : Claim.latticeMinima) (K : Type) [Field K] [NumberField K]
    {A M c : ℝ} (hA : 1 ≤ A) (hm : 1 ≤ M) (hc : 0 < c) :
    ∃ C > (0:ℝ), ∀ {m j : ℕ}, j ≤ 5 →
      ∀ (F : Poly K 9) (G : Poly K 7) (w : Vec ℝ 7) (L : Vec K 9 →ₗ[K] Vec K 7)
        (Z : Vec K 9 →ₗ[K] Vec K m) (B : ℝ) (S : Set (Vec K 9)),
      1 ≤ B → coeffHeight F ≤ B^(19/25:ℝ) → fivefoldHeavyFrame A F B G w L →
      S ⊆ integralBox K 9 (M*B) → SharpNear.thin Z.ker j S →
      (∀ X ⊆ S, narrow Z X ((M*B)^(99/100:ℝ)) →
        CardBound (collisions L w X) (c*(M*B)^(7-(j:ℝ)/100))) →
      CardBound S (C*B^7) := by
  obtain ⟨d,hd,quick⟩ := localDistinguished lattice K A M hA hm
  have pc := packPos K 9
  have mp := zero_lt_one.trans_le hm
  refine ⟨packConst K 9*(d+c)*M^7,by positivity,?_⟩
  intro m j hj F G w L Z B S hb low frame box tiny bound
  let R := M*B
  let r := R^(99/100:ℝ)
  let p : ℝ := 7-(j:ℝ)/100
  have bp := zero_lt_one.trans_le hb
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hm hb
  have rp := zero_lt_one.trans_le hR
  have pr : 0 < r := Real.rpow_pos_of_pos rp _
  have le : r ≤ R := (Real.rpow_le_rpow_of_exponent_le hR
    (show (99/100:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  obtain ⟨sur,_,weights,_,raw,long,_⟩ := frame
  have each (X) (sub : X ⊆ S) (width : narrow Z X r) :
      CardBound X ((d+c)*R^p) := by
    have first := quick F X L w B sur (fun i ↦ (weights.1 i).1) hb low (raw _ hR) long.le (sub.trans box)
    have size : B^(69/10:ℝ) ≤ R^p := by
      have h : (j:ℝ) ≤ 5 := by exact_mod_cast hj
      exact (Real.rpow_le_rpow bp.le (le_mul_of_one_le_left bp.le hm) (by norm_num :
        (0:ℝ) ≤ 69/10)).trans (Real.rpow_le_rpow_of_exponent_le hR (by dsimp [p]; linarith))
    rw [add_mul]
    apply ((first.weaken (mul_le_mul_of_nonneg_left size hd.le)).union (bound X sub width)).subset
    intro x hx
    exact (em _).imp (fun good ↦ ⟨hx,good⟩) (fun bad ↦ ⟨hx,bad⟩)
  have num := layers Z pr le box tiny (by positivity) each
  have scale : (R/r)^j * R^p = R^7 := by
    have eq : R/r = R^(1/100:ℝ) := by
      rw [show (1/100:ℝ) = 1-99/100 by norm_num,Real.rpow_sub rp,Real.rpow_one]
    rw [eq,←Real.rpow_mul_natCast rp.le,←Real.rpow_add rp,
        show (1/100:ℝ)*j+p = 7 by dsimp [p]; ring,Real.rpow_ofNat]
  refine num.weaken (le_of_eq ?_)
  calc
    _ = packConst K 9*(d+c)*((R/r)^j*R^p) := by ring
    _ = _ := by rw [scale]; dsimp only [R]; ring

end DimensionGrowth.SharpHeavy
