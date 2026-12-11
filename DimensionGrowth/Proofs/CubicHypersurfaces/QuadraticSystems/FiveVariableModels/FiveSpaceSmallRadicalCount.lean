/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalLine
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexBoxes
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightLinear
import Mathlib.Algebra.MvPolynomial.Funext

/-! The descended height-small radical with one essential direction.
All seven base widths come from the original lattice and are paid for
by its Plücker height. -/

public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth

/-- A rational singular subspace with one nonvertex direction is linear
in that extra quotient coordinate. Its Plücker height can cost up to one
power of B per original vertex direction in a short-free box. -/
theorem singularLine_heightShortFree (frames : Claim.quotientMonomials) (boxes : Claim.boxesAndGrid)
    (lattice : Claim.latticeMinima) (lin : Claim.resultantCount) (K : Type) [Field K] [NumberField K]
    (n m t : ℕ) (hm : 1≤m) (ht : 1≤t) (hn : m+1+t≤n) (A₀ : ℝ) (one : 1≤A₀) :
    withEpsilon K n (fun F B ↦ effective F=m+1 ∧ coeffHeight F≤B^(19/25:ℝ) ∧
      shortFree F B ∧ ∃ U : Submodule K (Vec K n),
        kernelSpace F≤U ∧ (U : Set _)⊆singularCone F ∧
        finrank K U+m=n ∧ planeHeight U≤A₀*B^t) := by
  classical
  obtain ⟨A,hA,make⟩ := frames K n (m+1)
  obtain ⟨E,hE,minimum⟩ := shortVertexImageWidths K n m
  let D := E*A₀
  let C := max (A*A) D
  have dpos : 0 < D := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hE one)
  have main := linearQuotientPolynomialBox_count boxes lattice lin K n 0 (n-(m+1)) m hm (by omega) C D dpos (t+3)
  intro η hη
  obtain ⟨N,hN,count⟩ := main η hη
  refine ⟨N,hN,?_⟩
  rintro F geo B hB ⟨rank,low,free,U,vU,singU,sizeU,height⟩
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨G,w,L,sur,vals,weights,_,image⟩ := make F geo rank
  have rankN : finrank K (coordinateAnnihilator U)=m := by
    have h := coordinateAnnihilator_rank U
    omega
  obtain ⟨Q,W,surQ,kerQ,unit,prod,base⟩ := minimum U rankN
  have original := MvPolynomial.funext (fun x ↦ (vals x).trans (eval_linearPullback L x G).symm)
  have sub : L.ker ≤ Q.ker := by
    rw [kerQ]
    intro x hx
    apply vU
    apply Submodule.subset_span
    change polar F x = 0
    rw [original,polar_linearPullback,LinearMap.mem_ker.mp hx,show polar G 0 = 0 by simp [polar],map_zero]
  obtain ⟨p,P,M,onto,values,deg,ker,coord⟩ := singularLineQuotientFrame geo.1 rank L sur vals Q surQ sub
    (kerQ ▸ singU)
  have cost : (∏ i,W i) ≤ D*B^t := prod.trans
    ((mul_le_mul_of_nonneg_left height (zero_le_one.trans hE)).trans_eq (mul_assoc ..).symm)
  let f := A*B*(A*coeffHeight F)^(w p)
  let widths : Vec ℝ (m+1) := Fin.cons f (fun i ↦ W i * B)
  have lo : 1 ≤ A*coeffHeight F := one_le_mul_of_one_le_of_one_le hA.le (Height.one_le_mulHeight _)
  have fmin : B ≤ f := (le_mul_of_one_le_left bp.le hA.le).trans
    (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hA.le) bp.le) (Real.one_le_rpow lo (weights.1 _).1))
  have cap : f ≤ C*B^(t+3) := calc
    _ ≤ A*B*(A*coeffHeight F) := mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le lo (weights.1 _).2).trans_eq (Real.rpow_one _)) (by positivity)
    _ ≤ A*B*(A*B) := by
      gcongr
      exact low.trans ((Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (19/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one B))
    _ = A*A*B^2 := by ring
    _ ≤ C*B^(t+3) := mul_le_mul (le_max_left ..) (pow_le_pow_right₀ bo (by omega))
      (sq_nonneg B) (dpos.le.trans (le_max_right ..))
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have long := quotientKernel_firstMinimum_of_shortFree (A:=1) (B:=B) L vals (by omega)
    (by simpa only [one_mul] using free) le_rfl bp.le
  apply count F geo B hB
  refine ⟨P,M,0,widths,onto,values,deg,?_,ker ▸ long,?_,?_,?_⟩
  · rw [ker]; omega
  · rintro _ ⟨x,hx,rfl⟩ j
    rw [coord]
    cases j using Fin.cases with
    | zero => exact image B bo ⟨_,hx,rfl⟩ p
    | succ j => exact base B bo hx j
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨fmin,cap⟩
    | succ j =>
      have single : W j ≤ ∏ i,W i := by
        rw [← Finset.prod_erase_mul _ W (Finset.mem_univ j)]
        exact le_mul_of_one_le_left (zero_le_one.trans (unit j)) (Finset.one_le_prod₀ fun i _ ↦ unit i)
      refine ⟨le_mul_of_one_le_left bp.le (unit j),?_⟩
      calc
        W j * B ≤ (D*B^t)*B := mul_le_mul_of_nonneg_right (single.trans cost) bp.le
        _ ≤ D*B^(t+3) := by
          rw [mul_assoc,←pow_succ]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ bo (by omega)) dpos.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  · have identity : (∏ i ∈ Finset.univ.erase (0:Fin (m+1)),widths i) = ∏ j : Fin m,W j*B := by
      apply mul_left_cancel₀ (show widths 0 ≠ 0 from (bp.trans_le fmin).ne')
      rw [Finset.mul_prod_erase _ _ (Finset.mem_univ 0),Fin.prod_univ_succ]; rfl
    rw [identity,Finset.prod_mul_distrib,Fin.prod_const]
    calc
      _ ≤ (D*B^t)*B^m := mul_le_mul_of_nonneg_right cost (by positivity)
      _ = D*B^(m+t) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ bo (by omega)) dpos.le

/-- For one radical direction beyond the full vertex, seven
minimum rows have width product O(B⁷ J_U). One bounded original
quotient row detects the linear coordinate. -/
theorem eightVariable_singularLineCount (frames : Claim.quotientMonomials) (boxes : Claim.boxesAndGrid)
    (lattice : Claim.latticeMinima) (lin : Claim.resultantCount) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 10 ≤ n) (A₀ : ℝ) (one : 1 ≤ A₀) :
    withEpsilon K n (fun F B ↦ effective F = 8 ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧
      shortFree F B ∧ ∃ U : Submodule K (Vec K n),
        kernelSpace F ≤ U ∧ (U : Set _) ⊆ singularCone F ∧
        finrank K U+7=n ∧ planeHeight U ≤ A₀*B^2) :=
  singularLine_heightShortFree frames boxes lattice lin K n 7 2 (by decide) (by decide) (by omega) A₀ one

/-- Apply the singular-line count to a descended radical of a normal flag. -/
theorem fiveSpaceSmallRadicalLine_count (frames : Claim.quotientMonomials) (boxes : Claim.boxesAndGrid)
    (lattice : Claim.latticeMinima) (lin : Claim.resultantCount) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 10 ≤ n) (A₀ : ℝ) (one : 1 ≤ A₀) :
    withEpsilon K n (fun F B ↦ effective F = 8 ∧ singularCodim F 3 ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧
      shortFree F B ∧ ∃ (U : Submodule K (Vec K n)) (S H : Submodule (Alg K) (Vec (Alg K) n)) (R : ℕ),
        normalFlag (geometric F) (baseSpace U) S H R ∧ finrank (Alg K) S+3=n ∧
        finrank K U+7=n ∧ planeHeight U ≤ A₀*B^2) := by
  apply (eightVariable_singularLineCount frames boxes lattice lin K n hn A₀ one).monoFamily
  rintro F B geo ⟨eff,cod,low,free,U,S,H,R,flag,width,dim,height⟩
  obtain ⟨inside,singular⟩ := normalFlag_descendedRadical geo.1 cod U flag width
  exact ⟨eff,low,free,U,inside,singular,dim,height⟩

end DimensionGrowth
