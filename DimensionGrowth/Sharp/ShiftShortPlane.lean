/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Flags
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.InvariantVertexMinima
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.TangentResidueScale
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticePacking

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TrueShiftPlane
public import DimensionGrowth.Sharp.ShiftFull
import Mathlib.Tactic

/-! Exact endpoint. Adapted from TrueShiftPlane. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpCongruence

theorem shortPlane (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ B ≥ (1:ℝ), let L := B^(1/5:ℝ)
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ D : Submodule K (Vec K n),
      (∃ U ≤ D, finrank K U = 2 ∧ relMinimum U 2 ≤ C*L) ∨
      CardBound {h ∈ shiftPool (K := K) n I B | (fun i ↦ (h i : K)) ∈ D} (C*L) := by
  classical
  obtain ⟨c,hc,scale⟩ := shortInverseIdealScalar K
  let k := ((8:ℝ)^finrank ℚ K)^n
  let C := max ((2*c)^2) (k*c)
  have cp := zero_lt_one.trans_le hc
  have c2 : 1 ≤ 2*c := by linarith
  have first : 2*c ≤ C := (le_self_pow₀ c2 (by decide : (2:ℕ) ≠ 0)).trans (le_max_left ..)
  refine ⟨C,c2.trans first,?_⟩
  intro B bo L I inI D
  have bp := zero_lt_one.trans_le bo
  have lo : 1 ≤ L := Real.one_le_rpow bo (by norm_num)
  let T := c*L
  have one : 1 ≤ T := one_le_mul_of_one_le_of_one_le hc lo
  have tp := zero_lt_one.trans_le one
  let V := integralBoxSpan D T
  by_cases rk : 2 ≤ finrank K V
  · left
    have d2 := rk.trans (Submodule.finrank_mono (integralBoxSpan_le D T))
    have dmin := relMinimum_le_of_rank D tp.le rk
    obtain ⟨U,sub,dim,_,width⟩ := firstTwoMinimaPlane D d2
    have q := width.trans (mul_le_mul_of_nonneg_left dmin (by norm_num))
    exact ⟨U,sub,dim,q.trans (by rw [show 2*T=2*c*L by dsimp [T]; ring]; gcongr)⟩
  · right
    obtain ⟨s,ns,inv,arch⟩ := scale I inI.1
    obtain ⟨integral,_⟩ := inverseIdealScalar_square I inI.1 s inv
    let push (x : Vec (𝓞 K) n) : Vec K n := s • (fun i ↦ (x i : K))
    have inj : Function.Injective push := fun x y eq ↦ funext fun i ↦ RingOfIntegers.coe_injective
      ((mul_right_inj' ns).mp (congrFun eq i))
    let S := {h ∈ shiftPool (K := K) n I B | (fun i ↦ (h i : K)) ∈ D}
    have maps : Set.MapsTo push S (translateSet V 0 ∩ integralBox K n T) := by
      rintro x ⟨hx,xd⟩
      have ip := (Real.rpow_pos_of_pos bp (4/5:ℝ)).trans_le inI.2.2.1
      have size : c/I.absNorm*B ≤ T := by
        rw [div_mul_eq_mul_div,div_le_iff₀ ip]
        calc c*B = c*L*B^(4/5:ℝ) := by rw [mul_assoc,← Real.rpow_add bp]; norm_num
             _ ≤ _ := mul_le_mul_of_nonneg_left inI.2.2.1 tp.le
      have box : push x ∈ integralBox K n T := by
        refine ⟨fun i ↦ ?_,fun i v ↦ ?_⟩
        · obtain ⟨z,eq⟩ := integral _ (hx.1 i)
          change IsIntegral ℤ (s*(x i:K))
          rw [← eq]
          exact z.isIntegral_coe
        · change (v (s*(x i:K)))^finrank ℚ K ≤ T
          rw [map_mul,mul_pow]
          exact (mul_le_mul (arch v) (hx.2.2 i v) (pow_nonneg (apply_nonneg ..) _) (div_nonneg cp.le ip.le)).trans size
      refine ⟨?_,box⟩
      change push x - 0 ∈ V
      rw [sub_zero]
      exact Submodule.subset_span ⟨D.smul_mem s xd,box⟩
    have pack := translatedBox_minima V 0 T one
    have scalar : (∏ i : Fin (finrank K V), max 1 (T/relMinimum V (i.val+1))) ≤ T := calc
      _ ≤ ∏ _i : Fin (finrank K V), T := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans (le_max_left ..))
        (fun i _ ↦ max_le one (div_le_self tp.le (relMinimum_one_le V (by omega) i.isLt)))
      _ = T^finrank K V := Fin.prod_const ..
      _ ≤ T := by simpa using pow_le_pow_right₀ one (show finrank K V ≤ 1 by omega)
    refine ⟨Set.Finite.of_injOn maps inj.injOn pack.1,((Nat.cast_le.mpr
      (Set.ncard_le_ncard_of_injOn _ maps inj.injOn pack.1)).trans pack.2).trans ?_⟩
    calc
      _ ≤ k*T := mul_le_mul_of_nonneg_left scalar (by dsimp only [k]; positivity)
      _ = (k*c)*L := (mul_assoc ..).symm
      _ ≤ C*L := mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans lo)

end DimensionGrowth.SharpCongruence
