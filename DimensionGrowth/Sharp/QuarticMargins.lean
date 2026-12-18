/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
public import DimensionGrowth.Sharp.SectionReduction
public import DimensionGrowth.Sharp.ExceptionalConics
import Mathlib.Tactic

/-! The common loss is chosen after the dimension. Both line terms need no loss. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpPlane


theorem timeBounds {r : ℝ} (hr : 6 ≤ r) :
    0 < sectionPower r ∧ sectionPower r < 1 ∧
    2-(1-1/r)+sectionPower r*(r+1) < r-1 ∧
    2-(1-1/r)/2+sectionPower r*(r+1/2) < r-1 ∧
    ∃ η > (0:ℝ), 4/3+sectionPower r*(r+1-1/3+η) ≤ r-1-3*η ∧
      3/2+η+sectionPower r*(r+1-1/2) ≤ r-1-3*η ∧
      5/3+sectionPower r*(r+1-2/3) ≤ r-1-3*η := by
  have q : (r-2)/r-(1/r-3/r^3) = sectionPower r := by
    unfold sectionPower; field_simp; ring
  have exp := Result.quarticExponents r hr
  dsimp only at exp
  rw [q] at exp
  obtain ⟨_,pos,low,_,_,_,_,b,_,_,_,l,m⟩ := exp
  have a : 4/3+(r+1-1/3)*sectionPower r < r-1 := by
    obtain ⟨z,hz,rfl⟩ := le_iff_exists_nonneg_add.mp hr
    unfold sectionPower
    apply sub_pos.mp
    field_simp
    ring_nf
    positivity
  have c := Result.quarticExceptionalConics.1 r hr
  let H := max (4/3+(r+1-1/3)*sectionPower r) (max (3/2+(r+1-1/2)*sectionPower r)
    (5/3+(r+1-2/3)*sectionPower r))
  have head : H < r-1 := max_lt a (max_lt (by linarith) c)
  have aa : 4/3+(r+1-1/3)*sectionPower r ≤ H := le_max_left ..
  have bb : 3/2+(r+1-1/2)*sectionPower r ≤ H := (le_max_left ..).trans (le_max_right ..)
  have cc : 5/3+(r+1-2/3)*sectionPower r ≤ H := (le_max_right ..).trans (le_max_right ..)
  let η := (r-1-H)/4
  have he : 0 < η := div_pos (sub_pos.mpr head) (by norm_num)
  refine ⟨pos,low,by linarith only [l],by linarith only [m],η,he,?_,?_,?_⟩
  · linarith only [aa,mul_le_of_le_one_left he.le low.le,show 4*η = r-1-H by unfold η; ring]
  · linarith only [bb,show 4*η = r-1-H by unfold η; ring]
  · linarith only [cc,he,show 4*η = r-1-H by unfold η; ring]

theorem expand {B A s : ℝ} (hb : 1 ≤ B) (ha : 1 ≤ A) (hs : 1 ≤ s)
    {C : ℝ} (hc : 0 < C) {t p u v q d : ℝ} (le : t+p+q*u ≤ d) (eq : v = t+p) :
    s^t*B^t*(C*B^p*(A*B^q)^u) ≤ s^t*C*A^u*B^d := by
  have bp := zero_lt_one.trans_le hb
  calc
    _ = s^t*C*A^u*B^(v+q*u) := by
      rw [Real.mul_rpow (zero_le_one.trans ha) (Real.rpow_nonneg bp.le _),←Real.rpow_mul bp.le,
        Real.rpow_add bp v,eq,Real.rpow_add bp t]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb (by linarith)) (by positivity)

theorem expandSimple {B A s : ℝ} (hb : 1 ≤ B) (ha : 1 ≤ A) (hs : 1 ≤ s)
    {C : ℝ} (hc : 0 < C) {t u q d : ℝ} (le : t+q*u ≤ d) :
    s^t*B^t*(C*(A*B^q)^u) ≤ s^t*C*A^u*B^d := by
  simpa only [Real.rpow_zero,mul_one] using
    expand (p:=0) hb ha hs hc (q:=q) (u:=u) (d:=d) (t:=t) (v:=t) (by linarith) (by ring)

end DimensionGrowth.SharpPlane
