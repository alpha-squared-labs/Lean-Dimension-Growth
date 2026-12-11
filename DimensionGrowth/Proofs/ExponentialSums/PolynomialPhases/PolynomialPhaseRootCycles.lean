/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseNewtonSums
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic

/-! Identify the Newton-coordinate weight of an actual monic polynomial
with the sum of the phase on all its roots in a splitting field. All
roots occur with their multiplicities. -/

public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth

private theorem middleAntidiagonal {E : Type*} [AddCommMonoid E] (r : ℕ) (f : ℕ → ℕ → E) :
    (∑ a ∈ (Finset.antidiagonal (r+1)).filter (fun a : ℕ×ℕ ↦ a.1∈Set.Ioo 0 (r+1)), f a.1 a.2) =
      ∑ i : Fin r, f (r-i.val) (i.val+1) := by
  symm
  apply Finset.sum_bij (fun (i : Fin r) _ ↦ (r-i.val,i.val+1))
  · intro i _
    have hi := i.isLt
    exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega),by constructor <;> omega⟩
  · intro i _ j _ eq
    exact Fin.ext (by have h := congrArg Prod.snd eq; dsimp only at h; omega)
  · rintro ⟨a,b⟩ mem
    obtain ⟨add,lo,hi⟩ := Finset.mem_filter.mp mem
    have h : a+b=r+1 := Finset.mem_antidiagonal.mp add
    exact ⟨⟨b-1,by omega⟩,Finset.mem_univ _,Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
  · intro _ _
    rfl

variable {k E : Type} [Field k] [Field E]

/-- Newton power sums computed in k split into ordinary power sums
in any field in which the original monic test polynomial splits. -/
theorem phaseNewtonPower_eq_sum_roots (φ : k →+* E) {n : ℕ} (P : MonicDegreeEq k n)
    (x : Fin n → E) (splits : P.val.map φ=∏ i, (X-C (x i))) (j : ℕ) :
    φ (phaseNewtonPower n (monicReverseCoeff P) j)=∑ i, (x i)^j := by
  let roots := (Finset.univ : Finset (Fin n)).val.map x
  let ev := MvPolynomial.aeval (R:=E) x
  let e (a : ℕ) := ev (MvPolynomial.esymm (Fin n) E a)
  let s (a : ℕ) := ∑ i, x i^a
  have finiteRoots : roots.card=n := by simp [roots]
  have es (a) : e a=roots.esymm a := MvPolynomial.aeval_esymm_eq_multiset_esymm .. 
  have ps (a) : ev (MvPolynomial.psum (Fin n) E a)=s a := by simp [ev,MvPolynomial.psum,s]
  have vieta (a : ℕ) : φ (monicReverseCoeff P a)=(-1:E)^a*e a := by
    rw [es]
    by_cases small : a≤n
    · have h := roots.prod_X_sub_C_coeff (k:=n-a) (finiteRoots ▸ Nat.sub_le n a)
      have product : (roots.map fun z ↦ (X-C z : Polynomial E)).prod=P.val.map φ := by
        rw [splits]
        simp only [roots,Multiset.map_map,Function.comp_def,Finset.prod]
      rw [product,finiteRoots,Nat.sub_sub_self small] at h
      simpa only [monicReverseCoeff,ite_eq_left small,coeff_map] using h
    · rw [monicReverseCoeff,ite_eq_right small,map_zero,Multiset.esymm_of_card_lt (finiteRoots ▸ lt_of_not_ge small),mul_zero]
  change φ (phaseNewtonPower n (monicReverseCoeff P) j)=s j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simp [phaseNewtonPower,s]
    | succ r =>
      let k' := r+1
      let term (a b : ℕ) := (-1:E)^a*e a*s b
      have newton := congrArg ev (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) E k' (by dsimp only [k']; omega))
      simp only [map_sub,map_mul,map_pow,map_neg,map_one,map_natCast,map_sum,ps] at newton
      change s k'=(-1:E)^(k'+1)*(k':E)*e k'-
        ∑ a ∈ (Finset.antidiagonal k').filter (fun a : ℕ×ℕ ↦ a.1∈Set.Ioo 0 k'),term a.1 a.2 at newton
      rw [middleAntidiagonal r term] at newton
      have rest : (∑ i : Fin r, φ ((monicReverseCoeff P) (r-i.val)*phaseNewtonPower n (monicReverseCoeff P) (i.val+1))) =
          ∑ i : Fin r, term (r-i.val) (i.val+1) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_mul,vieta,ih (i.val+1) (by have h := i.isLt; omega)]
      rw [phaseNewtonPower,map_sub,map_mul,map_neg,map_natCast,vieta,map_sum,rest]
      change _=s k'
      rw [newton,pow_succ (-1:E) k']
      ring

/-- The L-coefficient uses the genuine sum over geometric roots; it
therefore also gives the usual additive trace on each closed point. -/
theorem polynomialMonicPhase_eq_rootSum (φ : k →+* E) (f : Polynomial k) {n : ℕ}
    (P : MonicDegreeEq k n) (x : Fin n → E) (splits : P.val.map φ=∏ i, (X-C (x i))) :
    φ (polynomialMonicPhase f P)=∑ i, f.eval₂ φ (x i) := by
  simp only [polynomialMonicPhase,map_sum,map_mul,phaseNewtonPower_eq_sum_roots φ P x splits,
    Finset.mul_sum,eval₂_eq_sum_range]
  exact Finset.sum_comm

/-- The intrinsic root multiset can be used without choosing a numbering
or a squarefree presentation. -/
theorem polynomialMonicPhase_eq_aroots [Algebra k E] [IsAlgClosed E] (f : Polynomial k) {n : ℕ}
    (P : MonicDegreeEq k n) : algebraMap k E (polynomialMonicPhase f P)=
      ((P.val.aroots E).map (fun x ↦ Polynomial.aeval x f)).sum := by
  let φ := algebraMap k E
  let roots := P.val.aroots E
  have split := IsAlgClosed.splits (P.val.map φ)
  have number : roots.card=n := split.natDegree_eq_card_roots.symm.trans
    ((natDegree_map φ).trans P.natDegree)
  let e := Fintype.equivFinOfCardEq (show Fintype.card roots=n by simpa using number)
  let x (i : Fin n) : E := (e.symm i : roots)
  have prod : P.val.map φ=∏ i,(X-C (x i)) := calc
    _ = (roots.map (fun z ↦ X-C z)).prod := split.eq_prod_roots_of_monic (P.monic.map φ)
    _ = ∏ z : roots,(X-C (z:E)) := congrArg Multiset.prod
      (Multiset.map_univ roots (fun z ↦ (X-C z : Polynomial E))).symm
    _ = _ := (e.symm.prod_comp (fun z : roots ↦ X-C (z:E))).symm
  rw [polynomialMonicPhase_eq_rootSum φ f P x prod]
  exact (e.symm.sum_comp (fun z : roots ↦ f.eval₂ φ (z:E))).trans
    (congrArg Multiset.sum (Multiset.map_univ roots (fun z ↦ f.eval₂ φ z)))

/-- Multiplication of monic polynomials adds their phases, including
arbitrary repeated common factors. -/
theorem polynomialMonicPhase_mul (f : Polynomial k) {n m : ℕ} (P : MonicDegreeEq k n) (Q : MonicDegreeEq k m) :
    polynomialMonicPhase f (MonicDegreeEq.mk (P.val*Q.val) (P.monic.mul Q.monic)
      ((natDegree_mul P.monic.ne_zero Q.monic.ne_zero).trans (congrArg₂ (·+·) P.natDegree Q.natDegree))) =
        polynomialMonicPhase f P+polynomialMonicPhase f Q := by
  apply (algebraMap k (AlgebraicClosure k)).injective
  simp only [map_add,polynomialMonicPhase_eq_aroots]
  change (((P.val*Q.val).aroots (AlgebraicClosure k)).map _).sum=_
  rw [aroots_mul (mul_ne_zero P.monic.ne_zero Q.monic.ne_zero),Multiset.map_add,Multiset.sum_add]

end DimensionGrowth
