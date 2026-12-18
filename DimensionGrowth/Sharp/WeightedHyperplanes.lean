/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.CappedSurface
public import DimensionGrowth.Sharp.MinimumMoment
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import Mathlib.Tactic

/-! A first minimum on the point annihilator, followed by the weighted
moment over all possible hyperplanes. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth.SharpCaps

def nextExponent (η : ℝ) (r : ℕ) (p : ℝ) := p+((r:ℝ)+1-p/r+η)/r

abbrev liftedPower := nextExponent (1/1000)

def momentAt (K : Type) [Field K] [NumberField K] (r : ℕ) (p η : ℝ) : Prop :=
  ∃ C > (0:ℝ), ∀ D ≥ (1:ℝ), ∀ T : Finset (Submodule K (Vec K (r+1))),
    (∀ U ∈ T, finrank K U = r ∧ planeHeight U ≤ D) →
    ∑ U ∈ T, ((relMinimum U 1)^p)⁻¹ ≤ C*D^((r:ℝ)+1-p/r+η)

theorem relaxedMoment (K : Type) [Field K] [NumberField K] (r : ℕ) (hr : 1 ≤ r)
    (p : ℝ) (hp : 0 ≤ p) (top : p ≤ (r:ℝ)) : momentAt K r p (1/1000) := by
  simpa only [momentAt,Nat.cast_succ] using
    Result.sharpMinimumMoment K (r+1) r hr p (1/1000) hp top (by norm_num)

theorem weightSum (K : Type) [Field K] [NumberField K] (r : ℕ) (hr : 0 < r)
    (p c E η : ℝ) (hm : momentAt K r p η) (hc : 0 < c) (he : 1 ≤ E) :
    ∃ A > (0:ℝ), ∀ B ≥ (1:ℝ), ∀ T : Finset (Submodule K (Vec K (r+1))),
      (∀ U ∈ T, finrank K U = r ∧ planeHeight U ≤ E*B^(1/(r:ℝ))) →
      ∑ U ∈ T, (c*B/relMinimum U 1)^p ≤ A*B^(nextExponent η r p) := by
  obtain ⟨C,hC,sum⟩ := hm
  let t := (r:ℝ)+1-p/r+η
  have ep := zero_lt_one.trans_le he
  refine ⟨c^p*C*E^t,by positivity,?_⟩
  intro B hb T hT
  have bp := zero_lt_one.trans_le hb
  have high := one_le_mul_of_one_le_of_one_le he (Real.one_le_rpow hb (by positivity : 0 ≤ 1/(r:ℝ)))
  have cost := sum _ high T hT
  calc
    _ = (c*B)^p * ∑ U ∈ T, ((relMinimum U 1)^p)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hu ↦ ?_
      rw [Real.div_rpow (by positivity) (zero_le_one.trans (relMinimum_one_le U le_rfl
        (by rw [(hT U hu).1]; omega))),div_eq_mul_inv]
    _ ≤ (c*B)^p*(C*(E*B^(1/(r:ℝ)))^t) := mul_le_mul_of_nonneg_left cost (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hc.le bp.le,Real.mul_rpow ep.le (by positivity),←Real.rpow_mul bp.le,
        nextExponent,Real.rpow_add bp,one_div,inv_mul_eq_div]
      dsimp [t]
      ring

theorem normalCover (K : Type) [Field K] [NumberField K] (r : ℕ) (hr : 1 ≤ r) :
    ∃ E ≥ (1:ℝ), ∀ B ≥ (1:ℝ), ∀ q : Point K (r+1), q.mulHeight ≤ B →
      ∃ U : Submodule K (Vec K (r+1)), finrank K U = r ∧ planeHeight U ≤ E*B^(1/(r:ℝ)) ∧
        q ∈ linearPoints U := by
  obtain ⟨c,_,through⟩ := shortSectionThroughPoint K r 1 hr
  let E := max 1 c
  have he : 1 ≤ E := le_max_left ..
  refine ⟨E,he,?_⟩
  intro B hb q small
  obtain ⟨U,inside,dim,short⟩ := through q.rep q.rep_ne_zero
  have height : Height.mulHeight q.rep = q.mulHeight := by
    simpa only [Projectivization.mulHeight_mk] using congrArg Projectivization.mulHeight q.mk_rep
  rw [pow_one,height] at short
  have ep := zero_lt_one.trans_le he
  have bp := zero_lt_one.trans_le hb
  refine ⟨U,Nat.add_right_cancel dim,?_,inside⟩
  apply le_of_pow_le_pow_left₀ (n:=r) (by omega) (by positivity)
  rw [mul_pow,one_div,Real.rpow_inv_natCast_pow bp.le (by omega : r ≠ 0)]
  exact short.trans (mul_le_mul ((le_max_right 1 c).trans (le_self_pow₀ he (by omega))) small
    q.mulHeight_pos.le (by positivity))

theorem scaleHeight (K : Type) [Field K] [NumberField K] (r : ℕ) (hr : 1 ≤ r)
    (E : ℝ) (he : 1 ≤ E) :
    ∃ C > (0:ℝ), ∀ B ≥ (1:ℝ), ∀ U : Submodule K (Vec K (r+1)), finrank K U = r →
      planeHeight U ≤ E*B^(1/(r:ℝ)) → 2 ≤ C*B/relMinimum U 1 ∧
        ∃ w : Basis (Fin r) K U, ∀ (x : Point K (r+1)) (hx : x ∈ linearPoints U),
        Height.mulHeight (w.equivFun ⟨x.rep,hx⟩) ≤ C*x.mulHeight/relMinimum U 1 := by
  obtain ⟨c,hc,frames⟩ := minimumFrame_coordinateHeight K (r+1) r hr
  obtain ⟨M,hm,mins⟩ := latticeMinima K (r+1)
  have ep := zero_lt_one.trans_le he
  have mp := zero_lt_one.trans_le hm
  let C := max c (2*M*E)
  refine ⟨C,hc.trans_le (le_max_left ..),?_⟩
  intro B hb U dim small
  have μ := relMinimum_one_le U le_rfl (hr.trans_eq dim.symm)
  have up := zero_lt_one.trans_le μ
  have bp := zero_lt_one.trans_le hb
  obtain ⟨b,_,ht⟩ := frames U dim
  refine ⟨?_,b,fun q h ↦ (ht q h).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left ..) q.mulHeight_pos.le) up.le)⟩
  have lim := (mins U).2.1
  rw [dim] at lim
  have le : relMinimum U 1 ≤ M*planeHeight U := by
    apply le_trans _ lim
    let i : Fin r := ⟨0,hr⟩
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact le_mul_of_one_le_left up.le (Finset.one_le_prod₀ fun j _ ↦ relMinimum_one_le U (by omega)
      (by rw [dim];omega))
  have exp : 1/(r:ℝ) ≤ 1 := div_le_self zero_le_one (by exact_mod_cast hr)
  apply (le_div_iff₀ up).mpr
  calc
    _ ≤ 2*(M*(E*B)) := by
      have q := le.trans (mul_le_mul_of_nonneg_left
        (small.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hb exp) ep.le)) mp.le)
      linarith
    _ = 2*M*E*B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) bp.le

end DimensionGrowth.SharpCaps
