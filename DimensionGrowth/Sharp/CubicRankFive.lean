/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Sharp.LinearMargin
public import DimensionGrowth.Sharp.CubicFourfold
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBaseWeights
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibility
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.LinearCubicQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexSubspaces
import Mathlib.Tactic

/-! Cones over cubic threefolds, including the case of two long
vertex directions. Adapted from ThreefoldBaseWeights and ThreefoldBaseCount. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
open SharpQuotient

theorem SharpQuotient.quinary {B H A : ℝ} (bo : 1 ≤ B) (ho : 1 ≤ H)
    (uo : 1 ≤ A) (small : H ≤ A*B^(81/100:ℝ)) (p : Fin 5) (w : Vec ℝ 5)
    (weights : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (product : (∏ j ∈ Finset.univ.erase p, H^(w j)) ≤ H^2) :
    let T (i : Fin 5) := A*B*H^(w i)
    (∀ i, B ≤ T i ∧ T i ≤ (A*A)*B^2) ∧
      (∏ i ∈ Finset.univ.erase p, T i) ≤ (A^4*A^2)*B^(((4:ℕ):ℝ)+(2:ℕ)-19/50) := by
  intro T
  have bp := zero_lt_one.trans_le bo
  have up := zero_lt_one.trans_le uo
  have hp := zero_lt_one.trans_le ho
  constructor
  · intro i
    have one := Real.one_le_rpow ho (weights i).1
    have bound : H^(w i) ≤ A*B :=
      (Real.rpow_le_self_of_one_le ho (weights i).2).trans (small.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le bo (by norm_num)) up.le))
    refine ⟨(le_mul_of_one_le_left bp.le uo).trans (le_mul_of_one_le_right (mul_nonneg up.le bp.le) one),?_⟩
    exact (mul_le_mul_of_nonneg_left bound (mul_nonneg up.le bp.le)).trans_eq (by ring)
  · change (∏ j ∈ Finset.univ.erase p, A*B*H^(w j)) ≤ _
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ p)]
    change (A*B)^4 * (∏ j ∈ Finset.univ.erase p, H^(w j)) ≤ _
    refine (mul_le_mul_of_nonneg_left (product.trans (pow_le_pow_left₀ hp.le small 2))
      (pow_nonneg (mul_nonneg up.le bp.le) _)).trans_eq ?_
    rw [mul_pow,mul_pow,←Real.rpow_mul_natCast bp.le,
      show (((4:ℕ):ℝ)+(2:ℕ)-19/50) = 4+81/100*(2:ℕ) by norm_num,
      Real.rpow_add bp 4,Real.rpow_ofNat B 4]
    ring

def Claim.cubicRankFive : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 6 ≤ n → sharpEffective K n 3 5

theorem Result.cubicRankFive : Claim.cubicRankFive := by
  intro K _ _ n hn
  by_cases h : n = 6
  · subst n
    obtain ⟨M,hm,all⟩ := Result.cubicFourfold K
    exact ⟨M,hm,fun F geo _ ↦ all F geo⟩
  obtain ⟨a,rfl⟩ : ∃ a, n = a+1+6 := ⟨n-7,by omega⟩
  obtain ⟨v,hv,low⟩ := Result.sharpCubicSurfaceBase K (a+1+6) (by omega)
  obtain ⟨b,hb,high⟩ := sharpCoefficientInVariables Result.cubicGeneralCut K (a+1+6) (by omega)
  obtain ⟨A,hA,frame⟩ := quotientMonomials K ((a+1)+6) 5
  obtain ⟨c,hc,minima⟩ := latticeMinima K ((a+1)+6)
  let D := Real.sqrt (c*A^3)
  have unit : 1 ≤ D := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hA.le))
  have dp := zero_lt_one.trans_le unit
  have ap := zero_lt_one.trans hA
  obtain ⟨g,hg,short⟩ := Result.sharpVertex K (a+1) 6 3 (by decide) (by decide)
    (fun _ ↦ Result.cubicFourfold K) (2*D) (by positivity)
  obtain ⟨r,hr,long⟩ := linearCountSaved boxesAndGrid_proved latticeMinima resultantCount K (a+1+6)
    a 2 4 (by decide) (by omega) (A*A) (A^4*A^2) (by positivity) 2 (19/50) (by norm_num)
  refine ⟨v+b+g+r,by positivity,?_⟩
  intro F geo rank B hB
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  by_cases small : effective F ≤ 4
  · exact (low F geo small B hB).weaken
      (mul_le_mul_of_nonneg_right (by linarith : v ≤ v+b+g+r) (by positivity))
  by_cases large : B^(81/100:ℝ) ≤ coeffHeight F
  · exact (high F geo B hB large).weaken
      (mul_le_mul_of_nonneg_right (by linarith : b ≤ v+b+g+r) (by positivity))
  have rk : effective F = 5 := by omega
  have little := le_of_not_ge large
  obtain ⟨G,w,hw⟩ := frame F geo rk
  obtain ⟨L,onto,values,geoG,rankG,weights,box,cases⟩ := quinaryQuotient_weightCases hA.le geo rk hw
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_fin_fun, finrank_fin_fun] at dim
  have ker : finrank K (LinearMap.ker L) = a+2 := by omega
  by_cases cheap : relMinimum (LinearMap.ker L) (a+1) ≤ D*B
  · obtain ⟨P,Q,sur,factors,bound⟩ := shortQuotient_of_penultimate (a:=a) (s:=5) L G ker
      (mul_nonneg dp.le bp.le) cheap
    exact (short F P Q geo sur (fun x ↦ (values x).trans (factors x)) B hB
      (by rwa [mul_assoc])).weaken (mul_le_mul_of_nonneg_right (by linarith : g ≤ v+b+g+r) (by positivity))
  rcases cases with height | ⟨p,linear,widths⟩
  · have cap : relMinimum (LinearMap.ker L) (a+1)^2 ≤ (D*B)^2 := calc
      _ ≤ _ := penultimateMinimum_sq (LinearMap.ker L) ker
      _ ≤ c*planeHeight (LinearMap.ker L) := (minima _).2.1
      _ ≤ c*(A^3*(coeffHeight F)^2) := mul_le_mul_of_nonneg_left height (zero_le_one.trans hc)
      _ ≤ c*(A^3*B^2) := by
        have le := little.trans (Real.rpow_le_self_of_one_le bo (by norm_num))
        gcongr
        exact (Height.mulHeight_pos _).le
      _ = (D*B)^2 := by rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ c*A^3)]; ring
    exact (cheap (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg dp.le bp.le) cap)).elim
  · have big := (le_mul_of_one_le_left bp.le unit).trans (le_of_not_ge cheap)
    have ho : 1 ≤ A*coeffHeight F := one_le_mul_of_one_le_of_one_le hA.le (Height.one_le_mulHeight _)
    have bounds := quinary bo ho hA.le (mul_le_mul_of_nonneg_left little ap.le) p w weights.1 widths
    have count := long F geo B hB ⟨G,L,p,_,onto,values,le_antisymm linear (effective_degreeOf_pos rankG p),
      ker,big,box B bo,bounds⟩
    rw [show ((a+1+6:ℕ):ℝ)-2 = ((a+1+6-2:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast] at count
    exact count.weaken (mul_le_mul_of_nonneg_right (by linarith : r ≤ v+b+g+r) (by positivity))

end DimensionGrowth
