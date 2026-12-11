/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkPadeCriterion
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkRationalFactors
import Mathlib.Tactic

/-! Over an algebraically closed field, a rational power series normalized
at the origin is a quotient of products of nonzero reciprocal-root factors.
The Padé denominator is allowed to vanish at the origin. -/
@[expose] public noncomputable section
open PowerSeries Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {K : Type} [Field K] [CharZero K]

theorem dworkRootFactors_constant {I : Type} [Fintype I] (a : I → K) :
    constantCoeff (dworkRootFactors a)=1 := by simp [dworkRootFactors,map_prod]

theorem dworkRootFactors_map {E : Type} [Field E] [CharZero E] {I : Type} [Fintype I]
    (v : E →+* K) (a : I → E) :
    PowerSeries.map v (dworkRootFactors a)=dworkRootFactors (fun i ↦ v (a i)) := by
  simp [dworkRootFactors,map_prod]

private theorem rootProduct (s : Multiset K) :
    ∃ (m r : ℕ) (c : Kˣ) (a : Fin r → Kˣ),
      ((s.map (fun x ↦ Polynomial.X-Polynomial.C x)).prod : Polynomial K) =
        (X^m*C (c:K)*dworkRootFactors (fun i ↦ (a i:K)) : PowerSeries K) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,0,1,Fin.elim0,by simp [dworkRootFactors]⟩
  | cons z s ih =>
    obtain ⟨m,r,c,a,h⟩ := ih
    rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.coe_mul,h,Polynomial.coe_sub,Polynomial.coe_X,Polynomial.coe_C]
    by_cases zero : z=0
    · refine ⟨m+1,r,c,a,?_⟩; rw [zero,map_zero,sub_zero,pow_succ]; ring
    · let u := Units.mk0 z zero
      refine ⟨m,r+1,(-u)*c,Fin.cons u⁻¹ a,?_⟩
      simp only [dworkRootFactors,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,Units.val_mul,
        Units.val_neg,Units.val_inv_eq_inv_val,Units.val_mk0,map_mul,map_neg,u]
      have unit : (C z:PowerSeries K)*C z⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ zero,map_one]
      linear_combination -(X^(m+1)*C (c:K)*(∏ i : Fin r, (1-C (a i:K)*X)))*unit

private theorem factorPolynomial [IsAlgClosed K] (P : Polynomial K) (nz : P≠0) :
    ∃ (m r : ℕ) (c : Kˣ) (a : Fin r → Kˣ),
      (P : PowerSeries K)=X^m*C (c:K)*dworkRootFactors (fun i ↦ (a i:K)) := by
  obtain ⟨m,r,c,a,h⟩ := rootProduct P.roots
  let l := Units.mk0 P.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr nz)
  refine ⟨m,r,l*c,a,?_⟩
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots,Polynomial.coe_mul,Polynomial.coe_C,h]
  simp only [Units.val_mul,l,Units.val_mk0,map_mul]
  ring

theorem dworkRationalSeries_modes [IsAlgClosed K] {F : PowerSeries K}
    (rat : DworkRationalSeries F) (one : constantCoeff F=1) :
    ∃ (r t : ℕ) (a : Fin r → Kˣ) (b : Fin t → Kˣ),
      F*dworkRootFactors (fun i ↦ (b i:K))=dworkRootFactors (fun i ↦ (a i:K)) := by
  obtain ⟨P,Q,q,eq⟩ := rat
  have fnz : F≠0 := fun z ↦ (one_ne_zero : (1:K)≠0) (by simpa [z] using one.symm)
  have pnz : P≠0 := by
    intro z; rw [z,Polynomial.coe_zero] at eq
    exact (mul_ne_zero fnz (fun h ↦ q (Polynomial.coe_injective K (h.trans Polynomial.coe_zero.symm)))) eq
  obtain ⟨m,r,c,a,h⟩ := factorPolynomial P pnz
  obtain ⟨n,t,e,b,g⟩ := factorPolynomial Q q
  let A := dworkRootFactors (fun i ↦ (a i:K))
  let B := dworkRootFactors (fun i ↦ (b i:K))
  have cA : constantCoeff A=1 := dworkRootFactors_constant _
  have cB : constantCoeff B=1 := dworkRootFactors_constant _
  have eqn : X^n*(F*C (e:K)*B)=X^m*(C (c:K)*A) := by rw [g,h] at eq; linear_combination eq
  have o := congrArg PowerSeries.order eqn
  have ord {H : PowerSeries K} (u : constantCoeff H≠0) : H.order=0 :=
    order_zero_of_isUnit (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr u))
  have left := ord (H:=F*C (e:K)*B) (by simp [one,cB])
  have right := ord (H:=C (c:K)*A) (by simp [cA])
  simp only [order_mul (X^_) _,order_X_pow,left,right,add_zero] at o
  have same : n=m := by exact_mod_cast o
  rw [same] at eqn
  have cancel := mul_left_cancel₀ (pow_ne_zero m (X_ne_zero (R:=K))) eqn
  have scal := congrArg constantCoeff cancel
  simp only [map_mul,one,cA,cB,constantCoeff_C,one_mul,mul_one] at scal
  rw [scal] at cancel
  refine ⟨r,t,a,b,mul_left_cancel₀ (show C (c:K)≠0 by simp) ?_⟩
  linear_combination cancel

end DimensionGrowth.BettiPhaseGraph
