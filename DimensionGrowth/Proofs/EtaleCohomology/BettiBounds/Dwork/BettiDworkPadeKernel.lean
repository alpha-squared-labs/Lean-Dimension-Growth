/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkPadeMatrix
import Mathlib.Tactic

/-! A singular Padé determinant produces a numerator and a nonzero
denominator of degree < n with agreement modulo T^(2n). -/
@[expose] public noncomputable section
open Finset PowerSeries
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {K : Type} [Field K]

private theorem coeff_ofFn_mul (A : PowerSeries K) {n : ℕ} (v : Fin n → K) (i : ℕ) :
    (∑ j : Fin n,coeff i (A*PowerSeries.X^j.val)*v j)=coeff i (A*((Polynomial.ofFn n v : Polynomial K) : PowerSeries K)) := by
  classical
  rw [Polynomial.ofFn_eq_sum_monomial,←Polynomial.coeToPowerSeries.ringHom_apply,map_sum,mul_sum,map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply]
  apply sum_congr rfl
  intro j _
  rw [←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X,
    show A*(C (v j)*PowerSeries.X^j.val)=C (v j)*(A*PowerSeries.X^j.val) by ring,coeff_C_mul,mul_comm]

theorem dworkPadeApprox_of_det_zero (F : PowerSeries K) {n : ℕ} (pos : 0<n) (zero : dworkPadeDet F n=0) :
    ∃ P Q,DworkPadeApprox F n P Q := by
  classical
  obtain ⟨v,nz,kernel⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr zero
  let u (j : Fin n) := v (j.castAdd n)
  let w (j : Fin n) := v (j.natAdd n)
  let U := Polynomial.ofFn n u
  let Q := Polynomial.ofFn n w
  have vanish (i : ℕ) (hi : i<2*n) : coeff i ((U : PowerSeries K)+F*(Q : PowerSeries K))=0 := by
    let t : Fin (n+n) := ⟨i,by omega⟩
    have row := congrFun kernel t
    change (∑ j : Fin (n+n),coeff i (dworkPadeColumn 1 F n j)*v j)=0 at row
    rw [Fin.sum_univ_add] at row
    simp only [dworkPadeColumn,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd,Sum.elim_inl,Sum.elim_inr] at row
    change (∑ j : Fin n,coeff i (1*PowerSeries.X^j.val)*u j)+(∑ j : Fin n,coeff i (F*PowerSeries.X^j.val)*w j)=0 at row
    rw [coeff_ofFn_mul,coeff_ofFn_mul] at row
    simpa only [one_mul,map_add,U,Q] using row
  have non : Q≠0 := by
    intro hQ
    have hU : U=0 := by
      ext i
      by_cases low : i<2*n
      · simpa [hQ,Polynomial.coeff_coe] using vanish i low
      · simp [U,Polynomial.ofFn_coeff_eq_zero_of_ge u (show n ≤ i by omega)]
    have v0 : u=0 := Polynomial.injective_ofFn n (hU.trans (Polynomial.ofFn_zero n).symm)
    have v1 : w=0 := Polynomial.injective_ofFn n (hQ.trans (Polynomial.ofFn_zero n).symm)
    apply nz
    funext j
    obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective j
    cases z with
    | inl j => exact congrFun v0 j
    | inr j => exact congrFun v1 j
  refine ⟨-U,Q,non,?_,Polynomial.ofFn_natDegree_lt pos w,PowerSeries.X_pow_dvd_iff.mpr ?_⟩
  · simpa [U] using Polynomial.ofFn_natDegree_lt pos u
  · intro i hi
    simpa [add_comm] using vanish i hi

theorem dworkRational_of_padeDet (F : PowerSeries K) (h : ∀ᶠ n : ℕ in Filter.atTop,dworkPadeDet F n=0) :
    DworkRationalSeries F := by
  apply dworkRational_of_pade
  filter_upwards [h,Filter.eventually_ge_atTop 1] with n zero pos
  exact dworkPadeApprox_of_det_zero F pos zero

end DimensionGrowth.BettiPhaseGraph
