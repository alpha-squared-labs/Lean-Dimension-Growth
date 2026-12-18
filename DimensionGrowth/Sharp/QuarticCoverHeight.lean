/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.IndependentCubicSurfaces
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeProjectiveCurves
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.FiniteFieldPlaneCurveCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import Mathlib.Tactic

public import DimensionGrowth.Sharp.SurfaceCut

/-! Keep the coefficient saving in the quartic auxiliary degree.
The large-height range is absorbed before choosing a frame. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
namespace SharpPlane

def factor (T h : ℝ) := T^(3/4:ℝ)*h^(-1/16:ℝ)

private theorem logs {η : ℝ} (p : 0 < η) :
    ∃ A ≥ (1:ℝ), ∀ T h : ℝ, 2 ≤ T → 1 ≤ h →
      projectiveCoverCost 2 4 T h ≤ A*T^η*(1+factor T h) := by
  let C := 1+Real.log 2
  have c : 1 ≤ C := le_add_of_nonneg_right (Real.log_nonneg (by norm_num))
  have pc := zero_lt_one.trans_le c
  let D := C+24/η
  let E := C+32
  have d : 1 ≤ D := c.trans (le_add_of_nonneg_right (by positivity))
  have e : 1 ≤ E := by dsimp [E]; linarith
  refine ⟨D+E,d.trans (le_add_of_nonneg_right (zero_le_one.trans e)),?_⟩
  intro T h ht hh
  have t : 1 ≤ T := by linarith
  have tp := zero_lt_one.trans_le t
  have hp := zero_lt_one.trans_le hh
  have v := Real.one_le_rpow t p.le
  have l : C+24*Real.log T ≤ D*T^η := by
    unfold D
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right pc.le v) (by
      rw [div_mul_eq_mul_div,mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (Real.log_le_rpow_div tp.le p) (by norm_num))
  have first : C+Real.log T ≤ D*T^η := by linarith [Real.log_nonneg t]
  have root : (4:ℝ)^(1/2:ℝ) = 2 := by rw [←Real.sqrt_eq_rpow]; norm_num
  have f : 0 < factor T h := by unfold factor; positivity
  have cost : projectiveCoverCost 2 4 T h = C+Real.log T+factor T h*(C+Real.log h) := by
    unfold projectiveCoverCost C factor
    push_cast
    rw [root,Real.log_mul (by norm_num) hp.ne',Real.log_mul (by norm_num) tp.ne']
    ring
  rw [cost]
  rcases le_total h (T^(24:ℕ)) with small|large
  · have log := Real.log_le_log hp small
    rw [Real.log_pow] at log
    norm_num at log
    have s := mul_le_mul_of_nonneg_left (show C+Real.log h ≤ D*T^η by linarith) f.le
    linarith only [first,s,show 0 ≤ E*T^η*(1+factor T h) by positivity]
  · have x : T^(3/4:ℝ) ≤ h^(1/32:ℝ) := by
      have m := Real.rpow_le_rpow (by positivity) large (by norm_num : (0:ℝ) ≤ 1/32)
      rwa [←Real.rpow_natCast_mul tp.le,show (↑(24:ℕ):ℝ)*(1/32) = 3/4 by norm_num] at m
    have z : factor T h ≤ h^(-1/32:ℝ) := by
      unfold factor
      exact (mul_le_mul_of_nonneg_right x (by positivity : 0 ≤ h^(-1/16:ℝ))).trans_eq
        (by rw [←Real.rpow_add hp]; norm_num)
    have tail : factor T h*(C+Real.log h) ≤ E := calc
      _ ≤ h^(-1/32:ℝ)*(C+h^(1/32:ℝ)/(1/32)) :=
        mul_le_mul z (add_le_add le_rfl (Real.log_le_rpow_div hp.le (by norm_num)))
          (add_nonneg pc.le (Real.log_nonneg hh)) (by positivity)
      _ = h^(-1/32:ℝ)*C+32 := by
        rw [mul_add,←mul_div_assoc,←Real.rpow_add hp]
        norm_num
      _ ≤ E := add_le_add (mul_le_of_le_one_left pc.le
        (Real.rpow_le_one_of_one_le_of_nonpos hh (by norm_num))) le_rfl
    have b := one_le_mul_of_one_le_of_one_le (d.trans (le_add_of_nonneg_right (zero_le_one.trans e))) v
    linarith only [first,tail,le_mul_of_one_le_right (zero_le_one.trans e) v,
      mul_nonneg (zero_le_one.trans b) f.le]

end SharpPlane
open SharpPlane

def Claim.quarticCoverHeight : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (η : ℝ), 0 < η → ∃ A ≥ (1:ℝ),
    ∀ F : Poly K 4, geoForm 4 F → ∀ T ≥ (2:ℝ),
      ∃ (Z : SurfaceCurveCover F T) (u : ℕ), 1 ≤ u ∧ (∑ i, Z.degree i) ≤ u ∧
        (u:ℝ) ≤ A*T^η*(1+factor T (coeffHeight F))

theorem Result.quarticCoverHeight : Claim.quarticCoverHeight := by
  intro K _ _ η positive
  obtain ⟨E,cover⟩ : projectiveCoverAt K 2 4 := publishedCover.1 K 2 4 (by decide) (by decide)
  obtain ⟨D,hd,cost⟩ := SharpPlane.logs positive
  let A := max 1 E
  have ha : 1 ≤ A := le_max_left ..
  refine ⟨4*(A*D)+1,le_add_of_nonneg_left (by positivity),?_⟩
  intro F geo T ht
  have t : 1 ≤ T := by linarith
  have h : 1 ≤ coeffHeight F := Height.one_le_mulHeight _
  have unit := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow t positive.le)
    (le_add_of_nonneg_right (by unfold factor; positivity : 0 ≤ factor T (coeffHeight F)))
  obtain ⟨m,G,size,hom,proper,hit⟩ := cover F T geo ht
  have bound : (m:ℝ) ≤ A*(D*T^η*(1+factor T (coeffHeight F))) := size.trans
    (mul_le_mul (le_max_right ..) (cost _ _ ht h)
      (zero_le_one.trans (projectiveCoverCost_one_le _ _ ht h)) (zero_le_one.trans ha))
  obtain ⟨n,I,d,budget,prime,pos,dim,contains,points⟩ :=
    surfaceSection_curveFamily geo (by decide) hom proper
  let Z : SurfaceCurveCover F T := ⟨n,I,d,prime,pos,dim,contains,
    fun p hp ↦ points p.rep p.rep_ne_zero hp.1 (hit hp)⟩
  refine ⟨Z,m*4+1,by omega,le_trans budget (Nat.le_succ _),?_⟩
  push_cast
  linarith

end DimensionGrowth
