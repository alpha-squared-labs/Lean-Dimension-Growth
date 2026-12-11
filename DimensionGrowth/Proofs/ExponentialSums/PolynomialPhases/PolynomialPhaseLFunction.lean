/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseRootCycles
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.FinitePowerSumRadius
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! The one-variable phase L-polynomial and the passage from its
logarithmic derivative to the exact first-trace estimate. -/

@[expose] public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth

attribute [local instance] monicPhaseFintype
variable {k : Type} [Field k] [Fintype k]

/-- The finite polynomial obtained by summing the monic weights up
through degree d−1. -/
def polynomialPhaseL (ψ : AddChar k ℂ) (f : Polynomial k) : Polynomial ℂ :=
  ∑ i ∈ Finset.range f.natDegree, monomial i (polynomialPhaseLCoeff ψ f i)

theorem polynomialPhaseL_coeff (ψ : AddChar k ℂ) (nt : ψ≠1) (f : Polynomial k)
    (primeToChar : (f.natDegree:k)≠0) (n : ℕ) :
    (polynomialPhaseL ψ f).coeff n=polynomialPhaseLCoeff ψ f n := by
  by_cases lt : n<f.natDegree
  · simp [polynomialPhaseL,coeff_monomial,Finsupp.single_apply,lt]
  · simp [polynomialPhaseL,coeff_monomial,Finsupp.single_apply,lt,polynomialPhaseLCoeff_vanish ψ nt f primeToChar (le_of_not_gt lt)]

theorem polynomialPhaseL_degree (ψ : AddChar k ℂ) (f : Polynomial k) :
    (polynomialPhaseL ψ f).natDegree≤f.natDegree-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have large : ¬i<f.natDegree := by omega
  simp [polynomialPhaseL,coeff_monomial,Finsupp.single_apply,large]

private def monicLinearRootEquiv (k : Type) [Field k] : k ≃ MonicDegreeEq k 1 where
  toFun x := MonicDegreeEq.mk (X-C x) (monic_X_sub_C x) (natDegree_X_sub_C x)
  invFun P := -P.val.coeff 0
  left_inv x := by simp [MonicDegreeEq.mk]
  right_inv P := by
    apply Subtype.ext
    ext i
    rcases i with _ | _ | i
    · simp [MonicDegreeEq.mk]
    · simp [MonicDegreeEq.mk,P.property.1]
    · rw [P.property.2 (i+2) (by omega)]
      simp [MonicDegreeEq.mk,coeff_X]

theorem polynomialPhaseLCoeff_zero (ψ : AddChar k ℂ) (f : Polynomial k) :
    polynomialPhaseLCoeff ψ f 0=1 := by
  let U : MonicDegreeEq k 0 := MonicDegreeEq.mk 1 monic_one natDegree_one
  have unique (P : MonicDegreeEq k 0) : P=U := by
    apply Subtype.ext
    ext i
    cases i with
    | zero => simpa [U,MonicDegreeEq.mk] using P.property.1
    | succ i =>
      change P.val.coeff (i+1)=(1 : Polynomial k).coeff (i+1)
      rw [coeff_one,ite_eq_right (Nat.succ_ne_zero _)]
      exact P.property.2 (i+1) (Nat.succ_pos _)
  have val := polynomialMonicPhase_eq_rootSum (RingHom.id k) f U (fun i : Fin 0 ↦ Fin.elim0 i)
    (by simp [U,MonicDegreeEq.mk])
  simp only [RingHom.id_apply,Finset.univ_eq_empty,Finset.sum_empty] at val
  unfold polynomialPhaseLCoeff
  rw [Finset.sum_eq_single U (fun P _ ne ↦ (ne (unique P)).elim) (by simp),val,ψ.map_zero_eq_one]

theorem polynomialPhaseLCoeff_one (ψ : AddChar k ℂ) (f : Polynomial k) :
    polynomialPhaseLCoeff ψ f 1=∑ x : k, ψ (f.eval x) := by
  let e := monicLinearRootEquiv k
  unfold polynomialPhaseLCoeff
  rw [←e.sum_comp (fun P ↦ ψ (polynomialMonicPhase f P))]
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg ψ
  have val := polynomialMonicPhase_eq_rootSum (RingHom.id k) f (e x) (fun _ : Fin 1 ↦ x)
    (by simp [e,monicLinearRootEquiv,MonicDegreeEq.mk])
  simpa only [RingHom.id_apply,Fin.sum_univ_one,eval₂_id] using val

/-- For any extension trace sequence satisfying the Euler recurrence with
these monic coefficients, a field-dependent weak square-root bound in all
extensions implies the sharp coefficient d−1 in the base field. -/
theorem polynomialPhase_sharp_of_euler (ψ : AddChar k ℂ) (nt : ψ≠1)
    (f : Polynomial k) (primeToChar : (f.natDegree:k)≠0) (T : ℕ → ℂ) {C R : ℝ} (rp : 0<R)
    (bound : ∀ j : ℕ, 0<j → ‖T j‖≤C*R^j)
    (euler : ∀ r : ℕ, ((r+1:ℕ):ℂ)*polynomialPhaseLCoeff ψ f (r+1)=
      T (r+1)+∑ i : Fin r, polynomialPhaseLCoeff ψ f (r-i.val)*T (i.val+1)) :
    ‖∑ x : k, ψ (f.eval x)‖≤((f.natDegree-1:ℕ):ℝ)*R := by
  let D := f.natDegree-1
  let L := polynomialPhaseL ψ f
  have ldeg : L.natDegree≤D := polynomialPhaseL_degree ψ f
  have lc (j) : L.coeff j=polynomialPhaseLCoeff ψ f j := polynomialPhaseL_coeff ψ nt f primeToChar j
  let P : MonicDegreeEq ℂ D := ⟨reflect D L,by
    constructor
    · rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,lc,polynomialPhaseLCoeff_zero]
    · intro i hi
      rw [coeff_reflect,revAt_eq_self_of_lt hi,coeff_eq_zero_of_natDegree_lt (ldeg.trans_lt hi)]⟩
  have coef (j) : monicReverseCoeff P j=polynomialPhaseLCoeff ψ f j := by
    by_cases small : j≤D
    · change (if j≤D then (reflect D L).coeff (D-j) else 0)=_
      rw [ite_eq_left small,coeff_reflect,revAt_le (Nat.sub_le ..),Nat.sub_sub_self small,lc]
    · rw [monicReverseCoeff,ite_eq_right small,←lc,coeff_eq_zero_of_natDegree_lt (ldeg.trans_lt (lt_of_not_ge small))]
  have power (j : ℕ) (jp : 0<j) : phaseNewtonPower D (monicReverseCoeff P) j= -T j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      cases j with
      | zero => omega
      | succ r =>
        rw [phaseNewtonPower,coef]
        have rest : (∑ i : Fin r, monicReverseCoeff P (r-i.val)*phaseNewtonPower D (monicReverseCoeff P) (i.val+1)) =
            -(∑ i : Fin r, polynomialPhaseLCoeff ψ f (r-i.val)*T (i.val+1)) := by
          rw [←Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [coef,ih (i.val+1) (by have h := i.isLt; omega) (Nat.succ_pos _),mul_neg]
        rw [rest]
        linear_combination -(euler r)
  let roots := P.val.roots
  have split := IsAlgClosed.splits P.val
  have card : roots.card=D := split.natDegree_eq_card_roots.symm.trans P.natDegree
  let e := Fintype.equivFinOfCardEq (show Fintype.card roots=D by simpa using card)
  let z (i : Fin D) : ℂ := (e.symm i : roots)
  have factors : P.val.map (RingHom.id ℂ)=∏ i,(X-Polynomial.C (z i)) := calc
    _ = (roots.map (fun a ↦ X-Polynomial.C a)).prod := by rw [map_id]; exact split.eq_prod_roots_of_monic P.monic
    _ = ∏ a : roots,(X-Polynomial.C (a:ℂ)) := congrArg Multiset.prod
      (Multiset.map_univ roots (fun a ↦ (X-Polynomial.C a : Polynomial ℂ))).symm
    _ = _ := (e.symm.prod_comp (fun a : roots ↦ X-Polynomial.C (a:ℂ))).symm
  have traces (j : ℕ) (pos : 0<j) : (∑ i,z i^j)= -T j :=
    (phaseNewtonPower_eq_sum_roots (RingHom.id ℂ) P z factors j).symm.trans (power j pos)
  have sharp := finitePowerSum_sharpFirst z rp (fun j pos ↦ by rw [traces j pos,norm_neg]; exact bound j pos)
  have first := traces 1 Nat.one_pos
  simp only [pow_one] at first
  have init := euler 0
  simp only [zero_add,Nat.cast_one,one_mul,Finset.univ_eq_empty,Finset.sum_empty,add_zero,polynomialPhaseLCoeff_one] at init
  simpa only [first,norm_neg,←init,Fintype.card_fin] using sharp

end DimensionGrowth
