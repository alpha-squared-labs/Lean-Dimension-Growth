/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBinarySquare
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldSquareHeight
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBaseWeights
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The rank-one square is cut out in the original nine coordinates.
A polar in a unit coordinate direction detects its double hyperplane. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth

variable {m : ℕ}

def binaryParameterMap {k : Type} [Field k] {n : ℕ} (L : Vec k n →ₗ[k] Vec k (m+2))
    (σ : Equiv.Perm (Fin (m+2))) : Vec k n →ₗ[k] Vec k m :=
  LinearMap.pi fun i ↦ (LinearMap.proj (σ (i.castAdd 2))).comp L

theorem binaryParameterMap_apply {k : Type} [Field k] {n : ℕ} (L : Vec k n →ₗ[k] Vec k (m+2))
    (σ : Equiv.Perm (Fin (m+2))) (x : Vec k n) : binaryParameterMap L σ x = binaryBlockBase σ (L x) := rfl

def binarySquareMap {k : Type} [Field k] {n : ℕ} (L : Vec k n →ₗ[k] Vec k (m+2))
    (σ : Equiv.Perm (Fin (m+2))) (t : k) : Vec k n →ₗ[k] Vec k (m+1) :=
  LinearMap.pi (Fin.cons (((LinearMap.proj (σ (binaryFirstIndex m))).comp L) + t • (LinearMap.proj (σ (binarySecondIndex m))).comp L)
    (fun i : Fin m ↦ (LinearMap.proj (σ (i.castAdd 2))).comp L))

theorem binarySquareMap_coordinates {k : Type} [Field k] {n : ℕ} (L : Vec k n →ₗ[k] Vec k (m+2))
    (σ : Equiv.Perm (Fin (m+2))) (t : k) (x : Vec k n) :
    binarySquareMap L σ t x = Fin.cons (L x (σ (binaryFirstIndex m))+t*L x (σ (binarySecondIndex m))) (binaryParameterMap L σ x) := by
  funext i
  cases i using Fin.cases <;> simp [binarySquareMap,binaryParameterMap]

/-- The free binary coordinate and the retained coordinates can be
specified independently. No height bound is used in this linear assertion. -/
theorem binarySquareMap_lift {k : Type} [Field k] {n : ℕ} {L : Vec k n →ₗ[k] Vec k (m+2)}
    (sur : Function.Surjective L) (σ : Equiv.Perm (Fin (m+2))) (t y : k) (z : Vec k (m+1)) :
    ∃ x, L x (σ (binarySecondIndex m)) = y ∧ binarySquareMap L σ t x = z := by
  let pair : Vec k 2 := ![z 0-t*y,y]
  let v : Vec k (m+2) := (Fin.append (Fin.tail z) pair) ∘ σ.symm
  obtain ⟨x,hx⟩ := sur v
  have coord (i : Fin 2) : L x (σ (Fin.natAdd m i)) = pair i := by simp [hx,v]
  have first : L x (σ (binaryFirstIndex m)) = z 0-t*y := coord 0
  have second : L x (σ (binarySecondIndex m)) = y := coord 1
  refine ⟨x,second,?_⟩
  rw [binarySquareMap_coordinates,first,second,sub_add_cancel]
  have base : binaryParameterMap L σ x = Fin.tail z := by ext i; simp [binaryParameterMap,hx,v]
  rw [base,Fin.cons_self_tail]

private theorem binarySquareParameter_pderiv {k : Type} [Field k] {n m d : ℕ} (Z : Vec k n →ₗ[k] Vec k m)
    {q : Poly k m} (hom : q.IsHomogeneous (d+2)) {x : Vec k n} (zero : Z x = 0) (j : Fin n) :
    eval x (pderiv j (linearPullback Z q)) = 0 := by
  change gradientAt (linearPullback Z q) x j = 0
  rw [gradientAt_linearPullback,zero]
  apply Finset.sum_eq_zero
  intro i _
  have h : (pderiv i q).IsHomogeneous (d+1) := hom.pderiv
  have val : gradientAt q 0 i = 0 := by
    change eval 0 (pderiv i q) = 0
    rw [eval_zero]
    exact h.coeff_eq_zero (d := 0) (by simp)
  rw [val,zero_mul]

/-- On the parameter kernel, all original partials are the same square
multiplied by the entries of its nonzero transverse normal. -/
theorem binarySquare_originalGradient {k : Type} [Field k] [CharZero k] {n : ℕ} (F : Poly k n)
    (G : Poly k (m+2)) (L : Vec k n →ₗ[k] Vec k (m+2)) (sur : Function.Surjective L)
    (factor : ∀ x, eval x F = eval (L x) G) (σ : Equiv.Perm (Fin (m+2))) (q : Vec (Poly k m) 6) (t : k)
    (hom : ∀ i, (q i).IsHomogeneous (3-(conicExponent i).degree))
    (values : ∀ x, eval x G = affineBinaryValue (fun i ↦ eval (binaryBlockBase σ x) (q i)) (x (σ (binaryFirstIndex m))) (x (σ (binarySecondIndex m))))
    (na : q 0 ≠ 0) (ab : q 1 = C (2*t)*q 0) (ac : q 2 = C (t^2)*q 0) :
    ∃ b : Vec k n, b ≠ 0 ∧ (∀ x, binaryParameterMap L σ x = 0 → dot b x = 0) ∧
      ∀ x, binaryParameterMap L σ x = 0 → ∀ j, eval x (pderiv j F) = b j*(binarySquareMap L σ t x 0)^2 := by
  let Z := binaryParameterMap L σ
  let P (i : Fin 6) := linearPullback Z (q i)
  let Y := linearPullback L (X (σ (binarySecondIndex m)))
  let U := linearPullback L (X (σ (binaryFirstIndex m))) + C t*Y
  have valU (x) : eval x U = binarySquareMap L σ t x 0 := by
    rw [binarySquareMap_coordinates]; simp [U,Y,eval_linearPullback]
  have form : F = P 0*U^2 + P 3*U + P 5 + Y*(P 4-C t*P 3) := by
    apply MvPolynomial.funext
    intro x
    simpa only [P,U,Y,Z,binaryParameterMap_apply,map_add,map_mul,map_pow,map_sub,eval_C,eval_X,eval_linearPullback] using
      (factor x).trans (rankOneBinaryBlock_value values ab ac (L x))
  have lin : (q 0).IsHomogeneous 1 := by simpa [conicExponent] using hom 0
  have quad₁ : (q 3).IsHomogeneous 2 := by simpa [conicExponent] using hom 3
  have quad₂ : (q 4).IsHomogeneous 2 := by simpa [conicExponent] using hom 4
  have cubic : (q 5).IsHomogeneous 3 := by simpa [conicExponent] using hom 5
  have onto : Function.Surjective Z := by
    intro y
    obtain ⟨x,_,h⟩ := binarySquareMap_lift sur σ t 0 (Fin.cons 0 y)
    rw [binarySquareMap_coordinates] at h
    exact ⟨x,by simpa only [Fin.tail_cons] using congrArg Fin.tail h⟩
  have nP : P 0 ≠ 0 := by
    intro h
    apply na
    apply MvPolynomial.funext
    intro y
    obtain ⟨x,rfl⟩ := onto y
    exact (eval_linearPullback Z x (q 0)).symm.trans (by change eval x (P 0) = _; rw [h,map_zero,map_zero])
  obtain ⟨b,formA⟩ := homogeneous_one (homogeneous_linearPullback Z lin)
  refine ⟨b,fun zero ↦ nP (formA.trans (by simp [linForm,zero])),?_,?_⟩
  · intro x hx
    have zero : eval x (P 0) = 0 := by
      rw [show P 0 = linearPullback Z (q 0) from rfl,eval_linearPullback,show Z x = 0 from hx,eval_zero]
      exact lin.coeff_eq_zero (d := 0) (by simp)
    simpa only [P,formA,linForm,map_sum,map_mul,eval_C,eval_X,dot] using zero
  intro x hx j
  have val {a : ℕ} {f : Poly k m} (h : f.IsHomogeneous (a+1)) : eval x (linearPullback Z f) = 0 := by
    rw [eval_linearPullback,show Z x = 0 from hx,eval_zero]
    exact h.coeff_eq_zero (d := 0) (by simp)
  have q0 : eval x (P 0) = 0 := val lin
  have q3 : eval x (P 3) = 0 := val quad₁
  have q4 : eval x (P 4) = 0 := val quad₂
  have d0 : pderiv j (P 0) = C (b j) := (congrArg (pderiv j) formA).trans (pderiv_linForm b j)
  have d3 : eval x (pderiv j (P 3)) = 0 := binarySquareParameter_pderiv Z (d := 0) quad₁ hx j
  have d4 : eval x (pderiv j (P 4)) = 0 := binarySquareParameter_pderiv Z (d := 0) quad₂ hx j
  have d5 : eval x (pderiv j (P 5)) = 0 := binarySquareParameter_pderiv Z (d := 1) cubic hx j
  rw [form]
  simp [Derivation.leibniz,d0,d3,d4,d5,q0,q3,q4,valU,sq]
  ring

/-- Some original coordinate partial restricts to a nonzero scalar
multiple of the square on the common kernel of the parameter rows. -/
theorem binarySquare_originalPolar {k : Type} [Field k] [CharZero k] {n : ℕ} (F : Poly k n)
    (G : Poly k (m+2)) (L : Vec k n →ₗ[k] Vec k (m+2)) (sur : Function.Surjective L)
    (factor : ∀ x, eval x F = eval (L x) G) (σ : Equiv.Perm (Fin (m+2))) (q : Vec (Poly k m) 6) (t : k)
    (hom : ∀ i, (q i).IsHomogeneous (3-(conicExponent i).degree))
    (values : ∀ x, eval x G = affineBinaryValue (fun i ↦ eval (binaryBlockBase σ x) (q i)) (x (σ (binaryFirstIndex m))) (x (σ (binarySecondIndex m))))
    (na : q 0 ≠ 0) (ab : q 1 = C (2*t)*q 0) (ac : q 2 = C (t^2)*q 0) :
    ∃ j c, c ≠ 0 ∧ ∀ x, binaryParameterMap L σ x = 0 →
      eval x (pderiv j F) = c*(binarySquareMap L σ t x 0)^2 := by
  obtain ⟨b,nonzero,_,gradient⟩ := binarySquare_originalGradient F G L sur factor σ q t hom values na ab ac
  obtain ⟨j,nj⟩ := Function.ne_iff.mp nonzero
  exact ⟨j,b j,nj,fun x hx ↦ gradient x hx j⟩

/-- The five smallest weights have sum at most two in the all-light
case. Together with the original polar this gives a squared height cost
at most a fixed multiple of H(F)^5. -/
theorem fivefoldSquare_heightBudget (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1 < A) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K 9) (G : Poly K 7) (L : Vec K 9 →ₗ[K] Vec K 7)
      (w : Vec ℝ 7) (t : K) (B : ℝ), geoForm 3 F → effective F = 7 → Function.Surjective L →
      (∀ x, eval x F = eval (L x) G) → normalWeights G w → w (Tuple.sort w 6) ≤ 1/2 →
      (∀ R ≥ (1:ℝ), L '' integralBox K 9 R ⊆ rectBox (fun i ↦ A*R*(A*coeffHeight F)^(w i))) →
      1 ≤ B → coeffHeight F ≤ B^(19/25:ℝ) →
      (∃ j c, c ≠ 0 ∧ ∀ x, binaryParameterMap L (Tuple.sort w) x = 0 →
        eval x (pderiv j F) = c*(binarySquareMap L (Tuple.sort w) t x 0)^2) →
      planeHeight (LinearMap.ker (binarySquareMap L (Tuple.sort w) t)) ≤ C*B^2 := by
  obtain ⟨D,hD,height⟩ := polarSquare_kernelHeight K 9 6
  let C := D*A^14
  have hc : 1 ≤ C := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hA.le)
  refine ⟨C,hc,?_⟩
  rintro F G L w t B geo rank onto factor weights light frame hB low ⟨j,c,nc,polar⟩
  let σ := Tuple.sort w
  let H := A*coeffHeight F
  let u := w ∘ σ
  let Q := binarySquareMap L σ t
  let M := Q.toMatrix'
  let R : Vec ℝ 6 := Fin.cons 1 (fun i : Fin 5 ↦ A*H^(u (i.castAdd 2)))
  have ho : 1 ≤ H := one_le_mul_of_one_le_of_one_le hA.le (Height.one_le_mulHeight _)
  have unit (i) : 1 ≤ R i := Fin.cases le_rfl (fun h ↦ one_le_mul_of_one_le_of_one_le hA.le
    (Real.one_le_rpow ho (weights.1 _).1)) i
  have surM : Function.Surjective M.mulVec := by
    intro z
    obtain ⟨x,_,hx⟩ := binarySquareMap_lift onto σ t 0 z
    exact ⟨x,(Q.toMatrix'_mulVec x).trans hx⟩
  have ind : LinearIndependent K M.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,M.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp surM])
  have rows (i : Fin 6) (hi : i ≠ 0) : M.row i ∈ integralBox K 9 (R i) := by
    obtain ⟨h,rfl⟩ := Fin.exists_succ_eq.mpr hi
    have row (a : Fin 9) : M.row h.succ a = L (Pi.single a 1) (σ (h.castAdd 2)) := by
      simp [M,Q,LinearMap.toMatrix'_apply,Matrix.row,binarySquareMap]
    have entry (a : Fin 9) : integralWidth (M.row h.succ a) (R h.succ) := by
      have point : Pi.single a (1:K) ∈ integralBox K 9 1 := by
        constructor
        · intro b; by_cases eq : b = a <;> simp [eq,Pi.single_eq_of_ne,isIntegral_zero,isIntegral_one]
        · intro b v; by_cases eq : b = a <;> simp [eq,Pi.single_eq_of_ne,zero_pow finrank_pos.ne']
      rw [row]
      simpa only [R,H,u,Function.comp_apply,Fin.cons_succ,mul_one] using frame 1 le_rfl ⟨_,point,rfl⟩ (σ (h.castAdd 2))
    exact ⟨fun a ↦ (entry a).1,fun a ↦ (entry a).2⟩
  have detect (x) (zero : ∀ h, h ≠ 0 → M.mulVec x h = 0) :
      eval x (pderiv j F) = c*(M.mulVec x 0)^2 := by
    rw [show M.mulVec x = Q x from Q.toMatrix'_mulVec x] at zero ⊢
    apply polar
    funext h
    simpa only [Q,binarySquareMap_coordinates,Fin.cons_succ,Pi.zero_apply] using zero h.succ h.succ_ne_zero
  have restrict := height F M R 0 j c geo.1 ind unit rows nc detect
  change planeHeight (LinearMap.ker Q.toMatrix'.mulVecLin)^2 ≤ D*coeffHeight F*(cofactorWidth R 0)^2 at restrict
  rw [LinearMap.mulVecLin_toMatrix'] at restrict
  have sorted : Monotone u := Tuple.monotone_sort w
  have geoG := surjectiveQuotient_geoForm L onto geo factor
  have rankG := (surjectiveQuotient_effective L onto factor).symm.trans rank
  have triple : u 0 + u 1 + u 5 ≤ 1 := cubicPartial_weightTriple (m := 5) geoG.1 rankG weights
  have budget : (∑ i : Fin 5, u (i.castAdd 2)) ≤ 2 := by
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_four]
    change u 0+u 1+u 2+u 3+u 4 ≤ 2
    change u 6 ≤ 1/2 at light
    linarith [sorted (by decide : (2:Fin 7) ≤ 5),sorted (by decide : (3:Fin 7) ≤ 6),sorted (by decide : (4:Fin 7) ≤ 6)]
  have cof : cofactorWidth R 0 ≤ A^5*H^2 := calc
    _ = ∏ i, R i := by simpa only [R,Fin.cons_zero,mul_one] using cofactorWidth_mul R 0
    _ = A^5*H^(∑ i : Fin 5, u (i.castAdd 2)) := by
      rw [Fin.prod_univ_succ]
      simp only [R,Fin.cons_zero,Fin.cons_succ,one_mul,Finset.prod_mul_distrib,Fin.prod_const,
        Real.rpow_sum_of_pos (zero_lt_one.trans_le ho)]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le ho budget).trans_eq (Real.rpow_two H))
      (by positivity)
  have hf : 0 ≤ coeffHeight F := (Height.mulHeight_pos _).le
  have fifth : coeffHeight F^5 ≤ B^4 := calc
    _ ≤ (B^(19/25:ℝ))^5 := pow_le_pow_left₀ hf low _
    _ = B^((19/25:ℝ)*5) := by rw [Real.rpow_mul (zero_le_one.trans hB),Real.rpow_ofNat]
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hB (by norm_num : (19/25:ℝ)*5 ≤ 4)).trans_eq (Real.rpow_ofNat ..)
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (mul_nonneg (zero_le_one.trans hc) (sq_nonneg B))
  calc
    _ ≤ _ := restrict
    _ ≤ D*coeffHeight F*(A^5*H^2)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.prod_nonneg fun h _ ↦ zero_le_one.trans (unit h)) cof 2) (mul_nonneg (zero_le_one.trans hD) hf)
    _ = C*coeffHeight F^5 := by dsimp only [C,H]; ring
    _ ≤ C*B^4 := mul_le_mul_of_nonneg_left fifth (zero_le_one.trans hc)
    _ ≤ (C*B^2)^2 := by rw [mul_pow,← pow_mul]; exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hc (by decide : 1 ≤ 2)) (by positivity)

end DimensionGrowth
