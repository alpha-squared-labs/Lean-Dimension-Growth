/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import Mathlib.Algebra.MvPolynomial.Funext
public import DimensionGrowth.Sharp.HeavyResidual
public import DimensionGrowth.Sharp.LightWeights
public import DimensionGrowth.Sharp.LightSquare
public import DimensionGrowth.Sharp.RankVertex
public import DimensionGrowth.Sharp.StrongCutoff
public import DimensionGrowth.Sharp.CubicRankSix
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Tactic

/-! Closed families for the rank seven reduction. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.SharpHeavy

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem join {P Q : Family K n} (p : sharp K n P) (q : sharp K n Q) :
    sharp K n (fun F B ↦ P F B ∨ Q F B) := by
  obtain ⟨a,ha,left⟩ := p
  obtain ⟨b,hb,right⟩ := q
  refine ⟨a+b,by positivity,?_⟩
  intro F geo B hb' h
  rcases h with hp|hq
  · exact (left F geo B hb' hp).weaken
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb.le) (by positivity))
  · exact (right F geo B hb' hq).weaken
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) (by positivity))

theorem toFamily {P : Family K n} (hn : 2 ≤ n)
    (h : ∃ c > (0:ℝ), ∀ F : Poly K n, geoForm 3 F → ∀ B ≥ (2:ℝ), P F B →
      CardBound (atHeight (hypersurface F) B) (c*B^(n-2))) : sharp K n P := by
  obtain ⟨c,hc,t⟩ := h
  refine ⟨c,hc,?_⟩
  intro F geo B hb hp
  rw [show (n:ℝ)-2+0 = ((n-2:ℕ):ℝ) by rw [Nat.cast_sub hn]; norm_num,Real.rpow_natCast]
  exact t F geo B hb hp

theorem highFamily (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 4 ≤ n) :
    sharp K n (fun F B ↦ B^(19/25:ℝ) ≤ coeffHeight F) :=
  toFamily (by omega) (Result.cubicNormalCut K n hn)

theorem singularFamily (K : Type) [Field K] [NumberField K] :
    sharp K 9 (fun F _ ↦ singularCodim F 1) := by
  obtain ⟨c,hc,t⟩ := Result.cubicNonnormalSmall K 9 (by decide)
  exact toFamily (by decide) ⟨c,hc,fun F geo B hb sing ↦ t F geo sing B hb⟩

theorem eightFamily (K : Type) [Field K] [NumberField K] :
    sharp K 8 (fun F _ ↦ effective F = 7) := by
  obtain ⟨c,hc,t⟩ := Result.cubicSixfold K
  exact toFamily (by decide) ⟨c,hc,fun F geo B hb _ ↦ t F geo B hb⟩

theorem heavyFamily (K : Type) [Field K] [NumberField K] (A : ℝ) (ha : 1 < A) :
    sharp K 9 (fivefoldRankTwoResidual A) := by
  let idCoord := LinearEquiv.refl K (Vec K 9)
  obtain ⟨M,hm,transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨c,hc,t⟩ := Result.cubicHeavyResidual K A M ha.le hm
  apply toFamily (by decide)
  refine ⟨c,hc,?_⟩
  intro F geo B hb h
  have eq : linearPullback idCoord.toLinearMap F = F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  have proj := transfer F geo.1 B (by linarith)
  rw [eq] at proj
  exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans (t F B geo hb h).2⟩

theorem linear (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount) (K : Type) [Field K] [NumberField K] (n a t m : ℕ)
    (hm : 1 ≤ m) (size : n = a+t+(m+1)) (D E : ℝ) (hE : 0 < E) :
    sharp K n (SharpQuotient.linearFamily n a t m D E 2 (1/100)) := by
  obtain ⟨c,hc,t⟩ := SharpQuotient.linearCountSaved boxes lattice lin K n a t m hm size D E hE
    2 (1/100) (by norm_num)
  refine ⟨c,hc,?_⟩
  intro F geo B hb h
  rw [add_zero]
  exact t F geo B hb h

end DimensionGrowth.SharpHeavy
