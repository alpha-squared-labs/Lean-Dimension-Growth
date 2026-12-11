/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDegree
public import Mathlib.RingTheory.PowerSeries.Trunc

/-! Hilbert series for the ordinary total grading of an affine cone. The
numerator at one recovers the embedded degree, including at dimension zero. -/

public noncomputable section
open Polynomial
namespace DimensionGrowth

@[expose] def coneHilbertSeries {k : Type*} [Field k] {n : ℕ} (I : Ideal (Poly k n)) : PowerSeries ℚ :=
  PowerSeries.mk fun t ↦ (hilbertFunction I t : ℚ)

private theorem hilbertPoly_top (p : ℚ[X]) (d : ℕ) :
    (hilbertPoly p (d+1)).coeff d * d.factorial = p.eval 1 := by
  rw [hilbertPoly_succ,finsetSum_coeff,Finset.sum_mul]
  simp [Polynomial.eval_eq_sum,Polynomial.sum_def,coeff_preHilbertPoly_self,
    Nat.factorial_ne_zero]

private theorem hilbertPoly_surj (d : ℕ) (P : ℚ[X]) (h : P.degree < (d : WithBot ℕ)) :
    ∃ q : ℚ[X], hilbertPoly q d = P := by
  induction d generalizing P with
  | zero =>
    have he : P = 0 := by ext i; exact ((degree_lt_iff_coeff_zero _ _).mp h i (Nat.zero_le i)).trans (coeff_zero ..).symm
    exact ⟨0,he.symm⟩
  | succ d ih =>
    let c := P.coeff d * d.factorial
    let M := hilbertPoly (C c) (d+1)
    have form : M = c • preHilbertPoly ℚ d 0 := by
      by_cases hz : c = 0
      · simp [M,hz,hilbertPoly_zero_left]
      · simp [M,hilbertPoly_succ,support_C hz]
    have topCoeff : M.coeff d = P.coeff d := by
      rw [form,AddMonoidAlgebra.coeff_smul_apply,coeff_preHilbertPoly_self]
      simp [c,smul_eq_mul,Nat.factorial_ne_zero]
    have degM : M.natDegree ≤ d := by rw [form]; exact (natDegree_smul_le ..).trans_eq (natDegree_preHilbertPoly ..)
    have low : (P-M).degree < (d : WithBot ℕ) := by
      apply (degree_lt_iff_coeff_zero _ _).mpr
      intro i hi
      rw [coeff_sub]
      rcases hi.eq_or_lt with rfl | hlt
      · simp [topCoeff]
      · rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le h (by exact_mod_cast Nat.succ_le_of_lt hlt)),
          coeff_eq_zero_of_natDegree_lt (degM.trans_lt hlt),sub_self]
    obtain ⟨r,hr⟩ := ih _ low
    exact ⟨r*(1-X)+C c,by rw [hilbertPoly_add_left,hilbertPoly_mul_one_sub_succ,hr]; change P-M+M=P; abel⟩

/-- Finitely many initial values of the Hilbert function may differ from
its Hilbert polynomial. They only change the numerator by a multiple of
`(1-X)^(d+1)`. -/
theorem coneHilbertSeries_numerator {k : Type*} [Field k] {n d δ : ℕ} {I : Ideal (Poly k n)}
    (h : DimDegree I d δ) : ∃ q : ℚ[X], q.eval 1 = δ ∧
      coneHilbertSeries I = (q : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ (d+1)).val := by
  obtain ⟨P,hp,hd,lc,T,hT⟩ := h
  obtain ⟨r,hr⟩ := hilbertPoly_surj (d+1) P (by rw [degree_eq_natDegree hp,hd]; exact_mod_cast Nat.lt_succ_self d)
  let u := PowerSeries.invOneSubPow ℚ (d+1)
  let e := coneHilbertSeries I - (r : PowerSeries ℚ)*u.val
  let N := max T (r.natDegree+1)
  have tail (t : ℕ) (ht : N ≤ t) : e.coeff t = 0 := by
    rw [show e.coeff t = (hilbertFunction I t : ℚ) - ((r : PowerSeries ℚ)*u.val).coeff t by
      simp [e,coneHilbertSeries],show ((r : PowerSeries ℚ)*u.val).coeff t = P.eval (t:ℚ) from
      (coeff_mul_invOneSubPow_eq_hilbertPoly_eval (d+1) (by have := (le_max_right T (r.natDegree+1)).trans ht; omega)).trans
        (congrArg (Polynomial.eval (t:ℚ)) hr),hT t ((le_max_left ..).trans ht),sub_self]
  have fill : ((e.trunc N : ℚ[X]) : PowerSeries ℚ) = e := by
    ext t
    rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc]
    split_ifs with ht
    · rfl
    · exact (tail _ (Nat.le_of_not_gt ht)).symm
  refine ⟨r+e.trunc N*(1-X)^(d+1),?_,?_⟩
  · simp only [eval_add,eval_mul,eval_pow,eval_sub,eval_one,eval_X,sub_self,
      zero_pow (Nat.succ_ne_zero d),mul_zero,add_zero]
    rw [← hilbertPoly_top r d,hr,← hd,coeff_natDegree,hd,lc]
  · have inv : (((1-X)^(d+1) : ℚ[X]) : PowerSeries ℚ) = u.inv := by
      rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow]; simp
    rw [Polynomial.coe_add,Polynomial.coe_mul,fill,inv,add_mul,mul_assoc,Units.inv_val,mul_one]
    dsimp [e]; abel

/-- With a nonzero numerator value at one, the pole order and leading
coefficient give the dimension and degree of the original graded ideal. -/
theorem dimDegree_of_coneHilbertSeries {k : Type*} [Field k] {n d δ : ℕ} {I : Ideal (Poly k n)}
    {q : ℚ[X]} (size : q.eval 1 = δ) (positive : 0 < δ)
    (h : coneHilbertSeries I = (q : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ (d+1)).val) :
    DimDegree I d δ := by
  let P := hilbertPoly q (d+1)
  have coeff : P.coeff d * d.factorial = δ := (hilbertPoly_top q d).trans size
  have nz : P.coeff d ≠ 0 := fun hz ↦ (Nat.cast_ne_zero.mpr positive.ne' : (δ:ℚ) ≠ 0)
    (by rw [← coeff,hz,zero_mul])
  have deg : P.natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero (by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_smul_le ..).trans_eq (natDegree_preHilbertPoly ..)) nz
  refine ⟨P,fun he ↦ nz (by rw [he,coeff_zero]),deg,by rwa [Polynomial.leadingCoeff,deg],
    q.natDegree+1,fun t ht ↦ ?_⟩
  have eq := congrArg (PowerSeries.coeff t) h
  simpa only [coneHilbertSeries,PowerSeries.coeff_mk,
    coeff_mul_invOneSubPow_eq_hilbertPoly_eval (d+1) (by omega : q.natDegree < t)] using eq.symm

/-- A product of ordinary cone Hilbert series has the product of their
embedded degrees. For the join of disjoint blocks its dimension is `d+e+1`. -/
theorem dimDegree_of_productSeries {k : Type*} [Field k] {n m l d e a b : ℕ}
    {I : Ideal (Poly k n)} {J : Ideal (Poly k m)} {U : Ideal (Poly k l)}
    (hi : DimDegree I d a) (hj : DimDegree J e b) (ha : 0 < a) (hb : 0 < b)
    (h : coneHilbertSeries U = coneHilbertSeries I * coneHilbertSeries J) :
    DimDegree U (d+e+1) (a*b) := by
  obtain ⟨p,hp,hs⟩ := coneHilbertSeries_numerator hi
  obtain ⟨q,hq,hf⟩ := coneHilbertSeries_numerator hj
  apply dimDegree_of_coneHilbertSeries (q := p*q) (by simp [hp,hq]) (Nat.mul_pos ha hb)
  rw [h,hs,hf,show d+e+1+1 = (d+1)+(e+1) by omega,PowerSeries.invOneSubPow_add ℚ (d+1) (e+1),
    Units.val_mul,Polynomial.coe_mul]
  ring

end DimensionGrowth
