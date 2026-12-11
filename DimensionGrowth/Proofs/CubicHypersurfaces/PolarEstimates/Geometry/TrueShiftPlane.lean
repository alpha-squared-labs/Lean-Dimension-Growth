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

/-! A single inverse-ideal scalar is used for every displacement in the
small-prime lattice. Two independent short vectors give the plane needed
in the quadric-span count in effective rank at least ten. All the true shifts in the other case cost O(L). -/

public noncomputable section
open Module NumberField
open scoped Classical
namespace DimensionGrowth

theorem shiftPool_truePlane (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ B ≥ (1:ℝ), let L := B^(1/5:ℝ)
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ D : Submodule K (Vec K n),
      (∃ U ≤ D, finrank K U = 2 ∧ relMinimum U 1*relMinimum U 2 ≤ C*B ∧
        Real.sqrt (relMinimum U 1)*relMinimum U 2 ≤ C*Real.sqrt B ∧ relMinimum U 2 ≤ C*B) ∨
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
    let p := relMinimum U 1
    let q' := relMinimum U 2
    have ord : p ≤ q' := relMinimum_mono U (by decide) dim.ge
    have po : 1 ≤ p := relMinimum_one_le U le_rfl (by omega)
    have qo := po.trans ord
    have small : q' ≤ (2*c)*L := q.trans_eq (mul_assoc ..).symm
    have ps : p ≤ (2*c)*L := ord.trans small
    have sq : L^2 ≤ Real.sqrt B := by
      dsimp only [L]; rw [← Real.rpow_mul_natCast bp.le,Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le bo (by norm_num)
    have sqB : Real.sqrt B ≤ B := by rw [Real.sqrt_eq_rpow]; simpa using
      Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (1/2:ℝ) ≤ 1)
    have both : p*q' ≤ C*Real.sqrt B := calc
      _ ≤ ((2*c)*L)*((2*c)*L) := mul_le_mul ps small (zero_le_one.trans qo) (by positivity)
      _ = (2*c)^2*L^2 := by ring
      _ ≤ C*Real.sqrt B := mul_le_mul (le_max_left ..) sq (sq_nonneg _) (zero_le_one.trans (c2.trans first))
    refine ⟨U,sub,dim,both.trans (mul_le_mul_of_nonneg_left sqB (by positivity)),?_,?_⟩
    · have sqrt : Real.sqrt p ≤ p := by
        rw [Real.sqrt_eq_rpow]; simpa using Real.rpow_le_rpow_of_exponent_le po (by norm_num : (1/2:ℝ)≤1)
      exact (mul_le_mul_of_nonneg_right sqrt (zero_le_one.trans qo)).trans both
    · have le : L ≤ B := by simpa [L] using Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (1/5:ℝ) ≤ 1)
      exact small.trans (mul_le_mul first le (zero_le_one.trans lo) (zero_le_one.trans (c2.trans first)))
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

end DimensionGrowth
