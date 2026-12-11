/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibilityCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameCofactors
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! Bounded integral sections of the actual quotient of a flag. A row
minor is taken after restricting the quotient forms to a short integral
basis of the original subspace. -/

public noncomputable section
open Module Matrix NumberField
namespace DimensionGrowth

theorem flagWidth_le_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) (i : ι) : w i ≤ ∏ j, w j := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  exact le_mul_of_one_le_left (zero_le_one.trans (hw i)) (Finset.one_le_prod₀ (fun j _ ↦ hw j))

/-- Each vector of one field basis has integral coordinates of polynomial
size in the height of the plane. The exponent is uniform in its rank. -/
theorem flagSmallPlaneBasis (K : Type) [Field K] [NumberField K] (n : ℕ) (A : ℝ) :
    ∃ t ≥ (1:ℝ), ∀ B ≥ (2:ℝ), ∀ W : Submodule K (Vec K n), planeHeight W ≤ B^A →
      ∃ e : Basis (Fin (finrank K W)) K W, ∀ i, (e i : Vec K n) ∈ integralBox K n (B^t) := by
  obtain ⟨C,hC,mins⟩ := minimaProduct_le_planeHeight K n
  obtain ⟨t,ht,cap⟩ := constant_times_power_bound (2*C) A
  refine ⟨t,ht,?_⟩
  intro B hB W height
  obtain ⟨e,small⟩ := relativeMinimumBasis W
  refine ⟨e,fun i ↦ ⟨(small i).1,fun j v ↦ ((small i).2 j v).trans ?_⟩⟩
  let μ (j : Fin (finrank K W)) := relMinimum W (j.val+1)
  have unit (j : Fin (finrank K W)) : 1 ≤ μ j := relMinimum_one_le W (by omega) j.isLt
  have upper := (flagWidth_le_product unit i).trans ((mins W).trans (mul_le_mul_of_nonneg_left height hC))
  calc
    _ ≤ 2*(C*B^A) := mul_le_mul_of_nonneg_left upper (by norm_num)
    _ = (2*C)*B^A := (mul_assoc ..).symm
    _ ≤ B^t := cap B hB

/-- If the quotient coordinates have polynomial-size integral values on
boxes in the original space, their restriction to a plane of polynomial
height has a section up to a nonzero common algebraic integer. All
columns of the section are integral and have uniformly polynomial house. -/
theorem flagBoundedLift (K : Type) [Field K] [NumberField K] (n b : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ p ≥ (1:ℝ), ∀ B ≥ (2:ℝ), ∀ (W : Submodule K (Vec K n)) (q : Vec K n →ₗ[K] Vec K b),
      planeHeight W ≤ B^A → Function.Surjective (q.comp W.subtype) →
      (∀ T ≥ (1:ℝ), ∀ x ∈ integralBox K n T, ∀ i, integralWidth (q x i) (B^A*T)) →
      ∃ (c : K) (L : Vec K b →ₗ[K] Vec K n), c ≠ 0 ∧ IsIntegral ℤ c ∧
        (∀ z, L z ∈ W) ∧ (∀ z, q (L z) = c • z) ∧
        ∀ i j, HouseBound (L (Pi.single i 1) j) (B^p) := by
  classical
  obtain ⟨t,ht,basis⟩ := flagSmallPlaneBasis K n A
  let C := max 1 (((b*b.factorial:ℕ):ℝ)^finrank ℚ K)
  obtain ⟨s,_,cofCap⟩ := constant_times_power_bound C ((A+t)*b)
  obtain ⟨p,hp,liftCap⟩ := constant_times_power_bound n (s+t)
  refine ⟨p,hp,?_⟩
  intro B hB W q height onto chart
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have tu := Real.one_le_rpow bo (zero_le_one.trans ht)
  let U := B^(A+t)
  have uu : 1 ≤ U := Real.one_le_rpow bo (by linarith)
  obtain ⟨e,small⟩ := basis B hB W height
  let Z := W.subtype.comp e.equivFun.symm.toLinearMap
  have zi (j) : Z (Pi.single j 1) = (e j : Vec K n) := by
    apply congrArg Subtype.val
    apply e.equivFun.injective
    change e.equivFun (e.equivFun.symm (Pi.single j 1)) = e.equivFun (e j)
    rw [LinearEquiv.apply_symm_apply]
    funext i
    simp [Basis.equivFun_self,Pi.single_apply,eq_comm]
  let M := (q.comp Z).toMatrix'
  have ontoM : Function.Surjective M.mulVec := fun y ↦ by
    obtain ⟨x,hx⟩ := onto y
    exact ⟨e.equivFun x,((q.comp Z).toMatrix'_mulVec _).trans (by simpa [Z] using hx)⟩
  have ind : LinearIndependent K M.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,M.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp ontoM])
  obtain ⟨cols,nz⟩ := some_minor_ne_zero M ind
  have entry (i j) : integralWidth (M i j) U := by
    have hv := chart _ tu _ (small j) i
    rw [← Real.rpow_add bp] at hv
    simpa only [M, LinearMap.toMatrix'_apply, LinearMap.comp_apply, zi, U] using hv
  have row (i) : M.row i ∈ integralBox K (finrank K W) U :=
    ⟨fun j ↦ (entry i j).1,fun j ↦ (entry i j).2⟩
  let c := rowMinor M cols
  have ic : IsIntegral ℤ c :=
    (integralDet_width (M.submatrix id cols) U (zero_le_one.trans uu) (fun i j ↦ entry i (cols j))).1
  let v := frameCofactorLift M cols
  let L := Fintype.linearCombination K fun i ↦ Z (v i)
  have images (i) : q (Z (v i)) = c • Pi.single i 1 := by
    have eq := frameCofactorLift_image M cols i
    rw [show M.mulVecLin = q.comp Z from LinearMap.mulVecLin_toMatrix' _] at eq
    exact eq
  refine ⟨c,L,nz,ic,fun z ↦ ?_,fun z ↦ ?_,fun i j ↦ ?_⟩
  · change (∑ i, z i • Z (v i)) ∈ W
    exact W.sum_mem fun i _ ↦ W.smul_mem (z i) (e.equivFun.symm (v i)).property
  · change q (∑ i, z i • Z (v i)) = c • z
    simp only [map_sum,map_smul,images]
    funext i
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  · have cof := frameCofactorLift_relativeBox M (fun _ ↦ U) (fun _ ↦ uu) row cols i
    have cost : ((b*b.factorial:ℕ):ℝ)^finrank ℚ K * cofactorWidth (fun _ ↦ U) i ≤ B^s := by
      calc
        _ ≤ C*U^b := by
          apply mul_le_mul (le_max_right ..) _ (Finset.prod_nonneg fun _ _ ↦ zero_le_one.trans uu) (le_trans zero_le_one (le_max_left ..))
          simp
          exact pow_le_pow_right₀ uu (Nat.sub_le ..)
        _ = C*B^((A+t)*b) := by rw [Real.rpow_mul_natCast bp.le]
        _ ≤ B^s := cofCap B hB
    have vh (l) : HouseBound (v i l) (B^s) := HouseBound.of_width
      ⟨cof.1 l,fun w ↦ (cof.2 l w).trans cost⟩
      ((one_le_mul_of_one_le_of_one_le (le_max_left ..) (one_le_pow₀ uu (n := b))).trans
        (by simpa only [U,← Real.rpow_mul_natCast bp.le] using cofCap B hB))
    have eh (l) := HouseBound.of_width (show integralWidth ((e l: Vec K n) j) (B^t) from
      ⟨(small l).1 j,(small l).2 j⟩) tu
    have sum := HouseBound.sum_const Finset.univ fun l _ ↦ (vh l).mul (eh l)
    rw [show L (Pi.single i 1) = Z (v i) by simp [L,Fintype.linearCombination_apply_single]]
    change HouseBound ((e.equivFun.symm (v i) : Vec K n) j) (B^p)
    rw [Basis.equivFun_symm_apply]
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply sum.mono
    rw [Finset.card_univ,Fintype.card_fin,← Real.rpow_add bp]
    have dim : finrank K W ≤ n := W.finrank_le.trans_eq (Module.finrank_fin_fun K)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr dim) (Real.rpow_nonneg bp.le _)).trans (liftCap B hB)

end DimensionGrowth
