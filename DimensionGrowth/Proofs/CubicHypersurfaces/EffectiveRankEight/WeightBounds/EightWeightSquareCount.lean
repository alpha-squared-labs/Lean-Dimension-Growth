/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightSquareHeight
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldSquareCount

/-! The rank-one square and its recovered linear coordinate in the count for codimension-two spans
of maximal singular components. All seven other coordinates are reframed on the original
ten-dimensional lattice. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The transverse square in the original gradient defines the rank-one
flag in the given quotient presentation. Its radical is exactly the
kernel of the seven retained coordinates, including the square direction. -/
theorem eightWeight_squareFlag {K : Type} [Field K] [NumberField K] {n : ℕ} (F : Poly K n)
    (G : Poly K 8) (L : Vec K n →ₗ[K] Vec K 8) (sur : Function.Surjective L)
    (values : ∀ x, eval x F = eval (L x) G) (σ : Equiv.Perm (Fin 8)) (q : Vec (Poly K 6) 6) (t : K)
    (hom : ∀ i, (q i).IsHomogeneous (3-(conicExponent i).degree))
    (model : ∀ x, eval x G = affineBinaryValue (fun i ↦ eval (binaryBlockBase σ x) (q i)) (x (σ 6)) (x (σ 7)))
    (na : q 0 ≠ 0) (ab : q 1 = C (2*t)*q 0) (ac : q 2 = C (t^2)*q 0) :
    ∃ H, normalFlag F (LinearMap.ker (binarySquareMap L σ t))
      (LinearMap.ker (Matrix.of (eightWeightParameterRows L σ)).mulVecLin) H 1 := by
  let Z := binaryParameterMap L σ
  let Q := binarySquareMap L σ t
  let a := Q.toMatrix'.row 0
  have square (x) : dot a x = Q x 0 := congrFun (Q.toMatrix'_mulVec x) 0
  have param : (Matrix.of (eightWeightParameterRows L σ)).mulVecLin = Z := by
    rw [← LinearMap.mulVecLin_toMatrix' Z]
    rfl
  obtain ⟨b,nb,tangent,gradient⟩ := binarySquare_originalGradient F G L sur values σ q t hom model na ab ac
  have tail (x) : Fin.tail (Q x) = Z x := by rw [binarySquareMap_coordinates,Fin.tail_cons]
  have active : ∃ v ∈ LinearMap.ker Z, dot a v ≠ 0 := by
    obtain ⟨v,_,h⟩ := binarySquareMap_lift sur σ t 0 (Fin.cons 1 (0 : Vec K 6))
    have vv : Q v = Fin.cons 1 (0 : Vec K 6) := h
    refine ⟨v,LinearMap.mem_ker.mpr (by rw [← tail,vv,Fin.tail_cons]),?_⟩
    rw [square,vv,Fin.cons_zero]; exact one_ne_zero
  have flag := squareGradient_normalFlag F (LinearMap.ker Z) b a nb (fun x hx ↦ tangent x hx) active
    (fun x hx j ↦ (gradient x hx j).trans (by rw [square]; ring))
  have kernel : LinearMap.ker Z ⊓ LinearMap.ker (dotProductEquiv K (Fin n) a) = LinearMap.ker Q := by
    ext x
    change (Z x = 0 ∧ dot a x = 0) ↔ Q x = 0
    rw [square]
    constructor
    · rintro ⟨z,h⟩
      funext i
      cases i using Fin.cases with
      | zero => exact h
      | succ j => exact congrFun ((tail x).trans z) j
    · intro h
      exact ⟨by rw [← tail,h]; rfl,congrFun h 0⟩
  rw [kernel] at flag
  rw [param]
  exact ⟨_,flag⟩

def eightWeightSquareFamily {K : Type} [Field K] [NumberField K] (A : ℝ) (condition : Poly K 8 → Vec ℝ 8 → Prop) : Family K 10 :=
  fun F B ↦ effective F = 8 ∧ coeffHeight F ≤ B^(19/25:ℝ) ∧ shortFree F (A*B) ∧
    ∃ (G : Poly K 8) (w : Vec ℝ 8), quotientFrame F A G w ∧ condition G w ∧
      ∃ q : Vec (Poly K 6) 6, (∀ i, (q i).IsHomogeneous (3-(conicExponent i).degree)) ∧
        (∀ x, let σ := Tuple.sort w
          eval x G = affineBinaryValue (fun i ↦ eval (binaryBlockBase σ x) (q i)) (x (σ 6)) (x (σ 7))) ∧
        q 0 ≠ 0 ∧ affineBinaryDiscriminant q = 0

def eightWeightSquareBinary {K : Type} [Field K] [NumberField K] (A : ℝ) : Family K 10 :=
  eightWeightSquareFamily A eightWeightBinaryBlock

def eightWeightBudgetedSquare {K : Type} [Field K] [NumberField K] (A : ℝ) : Family K 10 :=
  eightWeightSquareFamily A fun _ w ↦ 1+2*(∑ i : Fin 6,w (Tuple.sort w (i.castAdd 2)))-w (Tuple.sort w 0)≤100/19

/-- The seven retained coordinates have width product O(B⁹), and the
eighth is linear. LIN then gives the required O(B^(8+η)) bound. -/
theorem eightWeight_squareBinaryCount_of_parameterBudget (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount) (K : Type) [Field K] [NumberField K] {A : ℝ} (hA : 1 ≤ A) :
    withEpsilon K 10 (eightWeightBudgetedSquare A) := by
  classical
  obtain ⟨D,hD,height⟩ := eightWeight_squareFlagHeight_of_parameterBudget K 10 hA
  obtain ⟨E,hE,minimum⟩ := minimumQuotientBox K 10 7
  let C := max (A*A) (E*D)
  have ep : 0 < E*D := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le hE hD)
  have linear := linearQuotientPolynomialBox_count boxes lattice lin K 10 0 2 7 (by decide) (by decide) C (E*D) ep 3
  intro η hη
  obtain ⟨N,hN,count⟩ := linear η hη
  refine ⟨N,hN,?_⟩
  rintro F geo B hB ⟨rank,low,free,G,w,⟨L,sur,values,weights,_,frame⟩,block,q,hom,model,na,disc⟩
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let σ := Tuple.sort w
  have ha : (q 0).IsHomogeneous 1 := by simpa [conicExponent] using hom 0
  have hb : (q 1).IsHomogeneous 1 := by simpa [conicExponent,Finsupp.degree_eq_sum,Fin.sum_univ_two] using hom 1
  obtain ⟨t,ab,ac⟩ := linearBinaryPencil_square ha hb na disc
  let Q := binarySquareMap L σ t
  obtain ⟨H,flag⟩ := eightWeight_squareFlag F G L sur values σ q t hom model na ab ac
  have budget := height F w L B (LinearMap.ker Q) H geo sur block (by simpa using frame 1 le_rfl) flag bo low
  have ontoQ (z : Vec K 7) : ∃ x, Q x = z := by
    obtain ⟨x,_,h⟩ := binarySquareMap_lift sur σ t 0 z
    exact ⟨x,h⟩
  obtain ⟨T,R,unit,image,prod⟩ := minimum Q ontoQ
  have cost : (∏ i,R i) ≤ (E*D)*B^2 :=
    prod.trans ((mul_le_mul_of_nonneg_left budget (zero_le_one.trans hE)).trans_eq (mul_assoc ..).symm)
  obtain ⟨G',M,onto,eq,deg,ker,coord⟩ := binarySquare_linearQuotient F rank G L sur values σ q t model ab ac T
  let f := A*B*(A*coeffHeight F)^(w (σ 7))
  let widths : Vec ℝ 8 := Fin.cons f (fun i ↦ B*R i)
  have base : 1 ≤ A*coeffHeight F := one_le_mul_of_one_le_of_one_le hA (Height.one_le_mulHeight _)
  have fmin : B ≤ f := (le_mul_of_one_le_left bp.le hA).trans
    (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hA) bp.le) (Real.one_le_rpow base (weights.1 _).1))
  have cap : f ≤ C*B^3 := calc
    _ ≤ A*B*(A*coeffHeight F) := mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le base (weights.1 _).2).trans_eq (Real.rpow_one _))
      (mul_nonneg (zero_le_one.trans hA) bp.le)
    _ ≤ A*B*(A*B) := by gcongr; exact low.trans ((Real.rpow_le_rpow_of_exponent_le bo (by norm_num : (19/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one B))
    _ = (A*A)*B^2 := by ring
    _ ≤ C*B^3 := mul_le_mul (le_max_left ..) (pow_le_pow_right₀ bo (by decide)) (sq_nonneg B) (ep.le.trans (le_max_right ..))
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have long := quotientKernel_firstMinimum_of_shortFree L values (by omega) free hA bp.le
  apply count F geo B hB
  refine ⟨G',M,0,widths,onto,eq,deg,?_,ker ▸ long,?_,?_,?_⟩
  · rw [ker]; omega
  · rintro _ ⟨x,hx,rfl⟩ i
    rw [coord]
    cases i using Fin.cases with
    | zero => exact frame B bo ⟨x,hx,rfl⟩ (σ 7)
    | succ j => exact image B bo ⟨x,hx,rfl⟩ j
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨fmin,cap⟩
    | succ j =>
      have single : R j ≤ ∏ i,R i := by
        rw [← Finset.prod_erase_mul _ R (Finset.mem_univ j)]
        exact le_mul_of_one_le_left (zero_le_one.trans (unit j)) (Finset.one_le_prod₀ fun i _ ↦ unit i)
      refine ⟨le_mul_of_one_le_right bp.le (unit j),?_⟩
      calc
        B*R j ≤ B*((E*D)*B^2) := mul_le_mul_of_nonneg_left (single.trans cost) bp.le
        _ = (E*D)*B^3 := by ring
        _ ≤ C*B^3 := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  · have ident : (∏ i ∈ Finset.univ.erase (0:Fin 8),widths i) = ∏ j : Fin 7,B*R j := by
      apply mul_left_cancel₀ (show widths 0 ≠ 0 from (bp.trans_le fmin).ne')
      rw [Finset.mul_prod_erase _ _ (Finset.mem_univ 0),Fin.prod_univ_succ]; rfl
    rw [ident,Finset.prod_mul_distrib,Fin.prod_const]
    exact (mul_le_mul_of_nonneg_left cost (pow_nonneg bp.le _)).trans_eq (by ring)

theorem eightWeight_squareBinaryCount (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount) (K : Type) [Field K] [NumberField K] {A : ℝ} (hA : 1 ≤ A) :
    withEpsilon K 10 (eightWeightSquareBinary A) := by
  apply (eightWeight_squareBinaryCount_of_parameterBudget boxes lattice lin K hA).monoFamily
  rintro F B _ ⟨rank,low,free,G,w,frame,block,shape⟩
  exact ⟨rank,low,free,G,w,frame,block.squareBudget,shape⟩

end DimensionGrowth
