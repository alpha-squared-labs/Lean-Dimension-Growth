/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffinePolynomialTests
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.WeightedAffineHeight
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid

/-! A bounded translation retains the weighted coefficients in the same
dilated projective model that contains the lifted points. At T = 0,
interpolation in a second variable recovers l^|e| f_e. At the affine
origin, the Kronecker exponents recover all the unscaled coefficients. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem weightedAffine_specialization (K : Type) [Field K] [NumberField K] (n : ℕ)
    {ξ : ℝ} (pos : 0 < ξ) (small : ξ ≤ 1) :
    ∃ (T : Finset ℤ) (V : ℝ), 1 ≤ V ∧ ∀ (f : Poly K n) (l : K), f.totalDegree = 3 →
      homogeneousComponent 3 f ≠ 0 → l ≠ 0 → ∃ t ∈ T,
      ∀ (ι : Type) [Fintype ι] (index : ι → Fin n →₀ ℕ), (∀ i, index i ∈ f.support) →
        Height.mulHeight (dilationCoefficientPair f l index)^(1-ξ) ≤
          V*coeffHeight (affineCubicClosure f l (powerCurve 4 (t:K))) := by
  classical
  let N := 3*4^n
  let E := (Finsupp.finite_of_degree_le (σ := Fin n) 3).toFinset
  let I := Option (Fin (N+1) ⊕ E)
  let m := Fintype.card I
  let _ : NeZero m := ⟨Fintype.card_ne_zero⟩
  let order := Fintype.equivFin I
  let node (j : Fin (N+1)) := (j.val:ℤ)
  obtain ⟨d,A,nd,interpolate⟩ := integerNodes_interpolate node (fun i j h ↦ Fin.ext (Int.ofNat_injective h))
  let w (j i : Fin (N+1)) : K := (A j i:K)/(d:K)
  have recover (p : Polynomial K) (deg : p.natDegree ≤ N) (j : Fin (N+1)) :
      ∑ i, w j i * p.eval (node i : K) = p.coeff j := by
    have dK : (d:K) ≠ 0 := Int.cast_ne_zero.mpr nd
    calc
      _ = (d:K)⁻¹ * ∑ i, (A j i:K)*p.eval (node i:K) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; dsimp only [w]; ring
      _ = _ := by rw [← interpolate K p deg j,← mul_assoc,inv_mul_cancel₀ dK,one_mul]
  let z (i : Fin (N+1)) : Vec K n := powerCurve 4 (node i : K)
  let chart (x : Vec K n) := (aeval (R := K) (Fin.snoc (α := fun _ ↦ K) x 1)).toLinearMap
  let boundary : Poly K (n+1) →ₐ[K] Poly K n := aeval (Fin.append X (fun _ : Fin 1 ↦ C 0))
  let test : I → Poly K (n+1) →ₗ[K] K
    | none => chart 0
    | some (.inl j) => ∑ i, w j i • chart (z i)
    | some (.inr e) => (lcoeff K e.val).comp boundary.toLinearMap
  obtain ⟨W,hW,tests⟩ := fixedPolynomialFunctionals_height test 3
  obtain ⟨T,U,hU,choose⟩ := polynomialTuple_specialization K m N 0 ξ pos
  refine ⟨T,U*W,one_le_mul_of_one_le_of_one_le hU hW,?_⟩
  intro f l degree nz nl
  let G := homogeneousComponent 3 f
  let h (i : Fin (N+1)) := translatedPowerTest 4 (l • z i) f
  let row : I → Polynomial K
    | none => powerSubstitution 4 f
    | some (.inl j) => ∑ i, Polynomial.C (w j i) * h i
    | some (.inr e) => Polynomial.C (l^3*G.coeff e.val)
  let g (j : Fin m) := row (order.symm j)
  have hdeg (i) : (h i).natDegree ≤ N := by
    simpa only [degree,N] using translatedPowerTest_degree 4 (by decide) (l • z i) f
  have bounds (j : Fin m) : (g j).natDegree ≤ N := by
    obtain ⟨i,rfl⟩ := order.surjective j
    simp only [g,Equiv.symm_apply_apply]
    rcases i with _ | (j | e)
    · simpa only [row,N,degree] using powerSubstitution_degree (by decide : 1 ≤ 4) f
    · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (Polynomial.natDegree_C_mul_le ..).trans (hdeg i)
    · simp only [row,Polynomial.natDegree_C,Nat.zero_le]
  obtain ⟨a,na⟩ := exists_coeff_ne_zero nz
  have memE : a ∈ E := by
    simpa only [E,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,Finsupp.degree_eq_sum,
      Finsupp.sum_fintype a (fun _ b ↦ b) (fun _ ↦ rfl)] using
      (le_totalDegree (mem_support_iff.mpr na)).trans (homogeneousComponent_mem 3 f).totalDegree_le
  have free (y : Alg K) : ∃ j, (g j).eval₂ (algebraMap K (Alg K)) y ≠ 0 :=
    ⟨order (some (.inr ⟨a,memE⟩)),by simpa [g,row,G] using mul_ne_zero (pow_ne_zero 3 nl) na⟩
  obtain ⟨t,ht,_,high⟩ := choose g bounds free ∅ (by simp)
  let v : Vec K n := powerCurve 4 (t:K)
  let Q := affineCubicClosure f l v
  have atNode (i) : (h i).eval (t:K) = eval (Fin.snoc (z i) 1) Q := by
    rw [show h i = _ from rfl,translatedPowerTest_eval,affineCubicClosure_chartValue f degree]
    exact congrArg (fun y : Vec K n ↦ eval y f) (add_comm v _)
  have values (j) : (g j).eval (t:K) = test (order.symm j) Q := by
    obtain ⟨i,rfl⟩ := order.surjective j
    simp only [g,Equiv.symm_apply_apply]
    rcases i with _ | (j | e)
    · change (powerSubstitution 4 f).eval (t:K) = eval (Fin.snoc 0 1) Q
      rw [powerSubstitution_eval,affineCubicClosure_chartValue f degree,smul_zero,zero_add]; rfl
    · simp only [row,test,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,atNode,
        LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,chart,AlgHom.toLinearMap_apply,MvPolynomial.aeval_eq_eval]
    · change (Polynomial.C _).eval _ = (freezeTrailing (0 : Vec K 1) Q).coeff e.val
      rw [Polynomial.eval_C,affineCubicClosure_boundary,coeff_C_mul]
  rw [funext values,show (fun j ↦ test (order.symm j) Q) = (fun i ↦ test i Q) ∘ order.symm from rfl,
    Height.mulHeight_comp_equiv] at high
  have source : Height.mulHeight (polynomialArray g N)^(1-ξ) ≤ (U*W)*coeffHeight Q :=
    high.trans ((mul_le_mul_of_nonneg_left (tests Q (affineCubicClosure_homogeneous f l v).totalDegree_le)
      (zero_le_one.trans hU)).trans_eq (mul_assoc ..).symm)
  refine ⟨t,ht,?_⟩
  intro ι _ index mem
  let num (i : ι) : Fin (N+1) := ⟨powerIndex 4 (index i),Nat.lt_succ_of_le
    (show powerIndex 4 (index i) ≤ N by simpa only [N,degree] using powerIndex_le_of_mem_support (by decide : 1 ≤ 4) f (mem i))⟩
  let coord (j : Fin 2 × ι) : Fin m × Fin (N+1) :=
    if j.1 = 0 then (order none,num j.2) else (order (some (.inl (num j.2))),0)
  have h0 (i) : (h i).eval 0 = (dilatedPowerTest 4 l f).eval (node i:K) := by
    have zero : (powerCurve 4 (0:K) : Vec K n) = 0 := funext fun j ↦ zero_pow (pow_ne_zero _ (by decide : (4:ℕ) ≠ 0))
    rw [show h i = _ from rfl,translatedPowerTest_eval,zero,zero_add,dilatedPowerTest_eval]
  have recoverTuple (j : Fin 2 × ι) : polynomialArray g N (coord j) = dilationCoefficientPair f l index j := by
    obtain ⟨j,i⟩ := j
    fin_cases j
    · simpa [coord,g,row,polynomialArray,dilationCoefficientPair,num] using
        powerSubstitution_coeff f (by omega : f.totalDegree < 4) (mem i)
    · change (row (order.symm (order (some (.inl (num i)))))).coeff 0 = l^(index i).degree * f.coeff (index i)
      rw [Equiv.symm_apply_apply,Polynomial.coeff_zero_eq_eval_zero]
      simp only [row,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,h0]
      rw [recover _ (by simpa only [degree,N] using dilatedPowerTest_degree 4 (by decide) l f)]
      exact dilatedPowerTest_coeff l f (by omega) (mem i)
  have le : Height.mulHeight (dilationCoefficientPair f l index) ≤ Height.mulHeight (polynomialArray g N) := by
    simpa only [Function.comp_def,recoverTuple] using Height.mulHeight_comp_le coord (polynomialArray g N)
  exact (Real.rpow_le_rpow (Height.mulHeight_pos _).le le (sub_nonneg.mpr small)).trans source

end DimensionGrowth
