/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.CubicDivisors
public import DimensionGrowth.Sharp.GoodSum
public import DimensionGrowth.Sharp.ExactMoment
import Mathlib.Tactic

/-! The line term uses the exact moment of order 4/3. The other
exponent is just below the critical surface exponent 28/15. -/
@[expose] public noncomputable section
open Module
namespace DimensionGrowth
open SharpCaps

def cubeCap (W : ℝ) := Real.sqrt (W^3)

def Claim.cubicCappedSurface : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    estimateWith 3 2 cubeCap cubeCap K 4 (18661/10000) (4/3) (4/3)

theorem Result.cubicCappedSurface : Claim.cubicCappedSurface := by
  intro K _ _
  obtain ⟨a,ha,lines⟩ := Result.cubicCappedDivisors K 1
  obtain ⟨M,hm,c,hc,off⟩ := Result.cubicSurfaceCover K
  refine ⟨c+a*M+a,by positivity,?_⟩
  intro F geo B L P hb hl hp S sub cl _
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨T,incl,size,rest⟩ := off F geo B hb
  have hit := lines F geo B L bo hl S sub cl T incl
  rw [pow_one,show ((↑(1:ℕ):ℝ)+1)*2/3 = 4/3 by norm_num] at hit
  refine ((rest.union hit).subset ?_).weaken ?_
  · intro x h
    by_cases inside : ∃ U ∈ T, x ∈ linearPoints U
    · exact Or.inr ⟨h,inside⟩
    · exact Or.inl ⟨sub h,fun U hu mem ↦ inside ⟨U,hu,mem⟩⟩
  · have s : (T.card:ℝ)*B ≤ M*B^(18661/10000:ℝ) := by
      refine (mul_le_mul_of_nonneg_right size bp.le).trans_eq ?_
      rw [mul_assoc,←Real.rpow_add_one bp.ne',show (8661/10000:ℝ)+1=18661/10000 by norm_num]
    have h := mul_le_mul_of_nonneg_left s ha.le
    dsimp only [model]
    have a1 : 0 ≤ a*B^(18661/10000:ℝ) := by positivity
    have a2 : 0 ≤ (c+a*M)*(L*B^(4/3:ℝ)) := by positivity
    have a3 : 0 ≤ (c+a*M+a)*(P*B^(4/3:ℝ)) := by positivity
    linarith only [h,a1,a2,a3]

theorem cubicGoodSections (K : Type) [Field K] [NumberField K] (E : ℝ) (he : 1 ≤ E) :
    ∃ C > (0:ℝ), ∀ F : Poly K 5, geoForm 3 F → ∀ B L : ℝ, 2 ≤ B → 0 < L →
      ∀ S ⊆ atHeight (hypersurface F) B, cap F S 2 (cubeCap L) →
      CardBound {x ∈ S | ∃ U : Submodule K (Vec K 5), finrank K U = 4 ∧
        planeHeight U ≤ E*B^(1/4:ℝ) ∧ ¬SharpPencil.bad F 3 U ∧ x ∈ linearPoints U}
        (C*(B^3+L*B^(5/2:ℝ))) := by
  have mom (p : ℝ) (hp : 0 < p) (small : 2*p ≤ 4) : momentAt K 4 p 0 := by
    simpa only [momentAt,add_zero] using Result.sharpHyperplaneMoment K 4 (by decide) p hp
      (by exact_mod_cast small)
  have endpoint := mom (4/3) (by norm_num) (by norm_num)
  obtain ⟨C,hc,good⟩ := goodSumWith 3 2 cubeCap cubeCap 0 K 4 (by decide)
    (18661/10000) (4/3) (4/3) 3 (5/2) (5/2) E he (mom _ (by norm_num) (by norm_num))
    endpoint endpoint (by norm_num [nextExponent]) (by norm_num [nextExponent])
    (by norm_num [nextExponent]) (Result.cubicCappedSurface K)
  refine ⟨2*C,by positivity,?_⟩
  intro F geo B L hb hl S sub cl
  have bound := good F geo B L L hb hl hl S sub cl cl
  rw [Nat.cast_ofNat,model,Real.rpow_ofNat B 3] at bound
  have bp : 0 < B := by linarith
  exact bound.weaken (by linarith only [show 0 ≤ C*B^3 by positivity])

end DimensionGrowth
