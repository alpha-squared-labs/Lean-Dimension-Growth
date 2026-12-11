/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldSquareFrame
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumQuotientBox
import Mathlib.Algebra.MvPolynomial.Variables

/-! Reframe the six retained coordinates at their minimum widths. The
remaining binary coordinate is linear and keeps its original box width.
The new seven-coordinate map has the same two vertex minima. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

theorem binarySquare_linearQuotient {m : ℕ} {K : Type} [Field K] [NumberField K] {n : ℕ} (F : Poly K n)
    (rank : effective F = m+2) (G : Poly K (m+2)) (L : Vec K n →ₗ[K] Vec K (m+2)) (sur : Function.Surjective L)
    (factor : ∀ x, eval x F = eval (L x) G) (σ : Equiv.Perm (Fin (m+2))) (q : Vec (Poly K m) 6) (t : K)
    (values : ∀ x, eval x G = affineBinaryValue (fun i ↦ eval (binaryBlockBase σ x) (q i)) (x (σ (binaryFirstIndex m))) (x (σ (binarySecondIndex m))))
    (ab : q 1 = C (2*t)*q 0) (ac : q 2 = C (t^2)*q 0) (T : Vec K (m+1) ≃ₗ[K] Vec K (m+1)) :
    ∃ (G' : Poly K (m+2)) (M : Vec K n →ₗ[K] Vec K (m+2)), Function.Surjective M ∧
      (∀ x, eval x F = eval (M x) G') ∧ G'.degreeOf 0 = 1 ∧ LinearMap.ker M = LinearMap.ker L ∧
      ∀ x, M x = Fin.cons (L x (σ (binarySecondIndex m))) (T (binarySquareMap L σ t x)) := by
  let Q := binarySquareMap L σ t
  let M : Vec K n →ₗ[K] Vec K (m+2) := LinearMap.pi (Fin.cons ((LinearMap.proj (σ (binarySecondIndex m))).comp L)
    (fun j : Fin (m+1) ↦ (LinearMap.proj j).comp (T.toLinearMap.comp Q)))
  have coord (x) : M x = Fin.cons (L x (σ (binarySecondIndex m))) (T (Q x)) := by
    funext i
    cases i using Fin.cases <;> simp [M]
  have onto : Function.Surjective M := by
    intro z
    obtain ⟨x,yVal,zVal⟩ := binarySquareMap_lift sur σ t (z 0) (T.symm (Fin.tail z))
    exact ⟨x,by rw [coord,yVal,show Q x = _ from zVal,T.apply_symm_apply,Fin.cons_self_tail]⟩
  let tail : Vec K (m+1) →ₗ[K] Vec K m := LinearMap.pi fun j ↦ LinearMap.proj j.succ
  let P (i : Fin 6) := linearPullback (tail.comp T.symm.toLinearMap) (q i)
  let V := linearPullback T.symm.toLinearMap (X 0)
  let free := P 4-C t*P 3
  let rest := P 0*V^2+P 3*V+P 5
  let G' : Poly K (m+2) := rename Fin.succ rest + rename Fin.succ free*X 0
  have qval (x i) : eval (T (Q x)) (P i) = eval (binaryBlockBase σ (L x)) (q i) := by
    simp only [P,eval_linearPullback,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
    apply congrArg (fun z ↦ eval z (q i))
    change Fin.tail (Q x) = _
    rw [show Q x = _ from binarySquareMap_coordinates L σ t x,Fin.tail_cons,binaryParameterMap_apply]
  have linVal (x) : eval (T (Q x)) V = L x (σ (binaryFirstIndex m))+t*L x (σ (binarySecondIndex m)) := by
    simp only [V,eval_linearPullback,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,eval_X,Q,
      binarySquareMap_coordinates,Fin.cons_zero]
  have model (x) : eval x F = eval (M x) G' := by
    have tailEq : M x ∘ Fin.succ = T (Q x) := by rw [coord]; rfl
    have first : M x 0 = L x (σ (binarySecondIndex m)) := by rw [coord,Fin.cons_zero]
    change eval x F = eval (M x) (rename Fin.succ rest + rename Fin.succ free*X 0)
    rw [map_add,map_mul,eval_rename,eval_rename,tailEq,eval_X,first]
    simp only [rest,free,map_add,map_sub,map_pow,map_mul,eval_C,qval,linVal]
    simpa only [map_sub,map_mul,eval_C,mul_comm] using (factor x).trans (rankOneBinaryBlock_value values ab ac (L x))
  have miss (P : Poly K (m+1)) : (rename Fin.succ P).degreeOf 0 = 0 := by
    by_contra h
    obtain ⟨i,_,eq⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
    exact i.succ_ne_zero eq
  have le : G'.degreeOf 0 ≤ 1 := (degreeOf_add_le ..).trans
    (max_le (by rw [miss]; decide) ((degreeOf_mul_X_self ..).trans (by rw [miss])))
  have pos := effective_degreeOf_pos ((surjectiveQuotient_effective M onto model).symm.trans rank) 0
  have ker : LinearMap.ker L = LinearMap.ker M := by
    apply Submodule.eq_of_le_of_finrank_le
    · intro x hx
      have zero := LinearMap.mem_ker.mp hx
      have z : binaryParameterMap L σ x = 0 := by rw [binaryParameterMap_apply,zero]; rfl
      have v : Q x = 0 := by
        rw [binarySquareMap_coordinates,zero,z]
        ext i; cases i using Fin.cases <;> simp
      rw [LinearMap.mem_ker,coord,v,map_zero,zero]
      ext i; cases i using Fin.cases <;> simp
    · have m := M.finrank_range_add_finrank_ker
      have l := L.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr onto,finrank_top] at m
      rw [LinearMap.range_eq_top.mpr sur,finrank_top] at l
      omega
  exact ⟨G',M,onto,model,by omega,ker.symm,coord⟩

def fivefoldSquareFamily {K : Type} [Field K] [NumberField K] (A : ℝ) : Family K 9 := fun F B ↦
  effective F = 7 ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧
  ∃ (G : Poly K 7) (w : Vec ℝ 7) (L : Vec K 9 →ₗ[K] Vec K 7), Function.Surjective L ∧
    (∀ x, eval x F = eval (L x) G) ∧ normalWeights G w ∧ w (Tuple.sort w 6) ≤ 1/2 ∧
    (∀ R ≥ (1:ℝ), L '' integralBox K 9 R ⊆ rectBox (fun i ↦ A*R*(A*coeffHeight F)^(w i))) ∧
    B ≤ relMinimum (LinearMap.ker L) 1 ∧
    ∃ q : Vec (Poly K 5) 6, (∀ i, (q i).IsHomogeneous (3-(conicExponent i).degree)) ∧
      (∀ x, eval x G = affineBinaryValue (fun i ↦ eval (binaryBlockBase (Tuple.sort w) x) (q i))
        (x (Tuple.sort w 5)) (x (Tuple.sort w 6))) ∧ q 0 ≠ 0 ∧ affineBinaryDiscriminant q = 0

theorem fivefoldRankTwo_squareCount (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount) (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1 < A) :
    withEpsilon K 9 (fivefoldSquareFamily A) := by
  classical
  obtain ⟨D,hD,height⟩ := fivefoldSquare_heightBudget K A hA
  obtain ⟨E,hE,minimum⟩ := minimumQuotientBox K 9 6
  let C := max (A*A) (E*D)
  have ep : 0 < E*D := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hE hD)
  have linear := linearQuotientPolynomialBox_count boxes lattice lin K 9 0 2 6 (by decide) (by decide) C (E*D) ep 3
  intro η hη
  obtain ⟨N,hN,count⟩ := linear η hη
  refine ⟨N,hN,?_⟩
  rintro F geo B hB ⟨rank,low,G,w,L,sur,factor,weights,light,frame,long,q,hom,values,na,disc⟩
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let σ := Tuple.sort w
  have ha : (q 0).IsHomogeneous 1 := by simpa [conicExponent] using hom 0
  have hb : (q 1).IsHomogeneous 1 := by simpa [conicExponent,Finsupp.degree_eq_sum,Fin.sum_univ_two] using hom 1
  obtain ⟨t,ab,ac⟩ := linearBinaryPencil_square ha hb na disc
  let Q := binarySquareMap L σ t
  have polar := binarySquare_originalPolar F G L sur factor σ q t hom values na ab ac
  have budget := height F G L w t B geo rank sur factor weights light frame bo low polar
  have surQ (z : Vec K 6) : ∃ x, Q x = z := by
    obtain ⟨x,_,h⟩ := binarySquareMap_lift sur σ t 0 z
    exact ⟨x,h⟩
  obtain ⟨T,R,unit,image,prod⟩ := minimum Q surQ
  have cost : (∏ i, R i) ≤ (E*D)*B^2 := prod.trans
    ((mul_le_mul_of_nonneg_left budget (zero_le_one.trans hE)).trans_eq (mul_assoc ..).symm)
  obtain ⟨G',M,onto,eq,deg,ker,coord⟩ := binarySquare_linearQuotient F rank G L sur factor σ q t values ab ac T
  let f := A*B*(A*coeffHeight F)^(w (σ 6))
  let widths : Vec ℝ 7 := Fin.cons f (fun i ↦ B*R i)
  have hF : 1 ≤ coeffHeight F := Height.one_le_mulHeight _
  have base := one_le_mul_of_one_le_of_one_le hA.le hF
  have fmin : B ≤ f := (le_mul_of_one_le_left bp.le hA.le).trans
    (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hA.le) bp.le) (Real.one_le_rpow base (weights.1 _).1))
  have cap : f ≤ C*B^3 := calc
    _ ≤ A*B*(A*coeffHeight F) := mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le base (weights.1 _).2).trans_eq (Real.rpow_one _))
      (mul_nonneg (zero_le_one.trans hA.le) bp.le)
    _ ≤ A*B*(A*B) := by gcongr; exact low.trans ((Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (19/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one B))
    _ = (A*A)*B^2 := by ring
    _ ≤ C*B^3 := mul_le_mul (le_max_left ..) (pow_le_pow_right₀ bo (by decide)) (sq_nonneg B)
      (ep.le.trans (le_max_right ..))
  apply count F geo B hB
  refine ⟨G',M,0,widths,onto,eq,deg,?_,ker ▸ long,?_,?_,?_⟩
  · have dim := M.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
    omega
  · rintro _ ⟨x,hx,rfl⟩ i
    rw [coord]
    cases i using Fin.cases with
    | zero => exact frame B bo ⟨x,hx,rfl⟩ (σ 6)
    | succ j => exact image B bo ⟨x,hx,rfl⟩ j
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨fmin,cap⟩
    | succ j =>
      have oneSide : R j ≤ ∏ i, R i := by
        rw [← Finset.prod_erase_mul _ R (Finset.mem_univ j)]
        exact le_mul_of_one_le_left (zero_le_one.trans (unit j)) (Finset.one_le_prod₀ fun i _ ↦ unit i)
      refine ⟨le_mul_of_one_le_right bp.le (unit j),?_⟩
      calc
        B*R j ≤ B*((E*D)*B^2) := mul_le_mul_of_nonneg_left (oneSide.trans cost) bp.le
        _ = (E*D)*B^3 := by ring
        _ ≤ C*B^3 := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  · have ident : (∏ i ∈ Finset.univ.erase (0:Fin 7), widths i) = ∏ j : Fin 6, B*R j := by
      apply mul_left_cancel₀ (show widths 0 ≠ 0 from (bp.trans_le fmin).ne')
      rw [Finset.mul_prod_erase _ _ (Finset.mem_univ 0),Fin.prod_univ_succ]; rfl
    rw [ident,Finset.prod_mul_distrib,Fin.prod_const]
    exact (mul_le_mul_of_nonneg_left cost (pow_nonneg bp.le _)).trans_eq (by ring)

end DimensionGrowth
