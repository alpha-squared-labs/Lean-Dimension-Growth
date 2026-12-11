/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseClosedPoints
public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseLFunction
public import Mathlib.NumberTheory.MulChar.Basic
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseNewtonSums

/-! The mixed exponential L-polynomial on a punctured affine line. A
nontrivial multiplicative character of the coordinate kills every monic
coefficient of degree greater than the degree of the additive phase. -/
@[expose] public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {k : Type} [Field k]
attribute [local instance] monicPhaseFintype

/-- The product of the roots of a monic polynomial, including multiplicities. -/
def monicRootProduct (P : Polynomial k) : k := (-1)^P.natDegree * P.coeff 0

theorem monicRootProduct_mul (P Q : Polynomial k) (hp : P.Monic) (hq : Q.Monic) :
    monicRootProduct (P*Q) = monicRootProduct P * monicRootProduct Q := by
  simp only [monicRootProduct,natDegree_mul hp.ne_zero hq.ne_zero,pow_add,mul_coeff_zero]
  ring

def mixedLineWeight (ψ : AddChar k ℂ) (χ : MulChar k ℂ) (f P : Polynomial k) : ℂ :=
  polynomialPhaseWeight ψ f P * χ (monicRootProduct P)

theorem mixedLineWeight_mul (ψ : AddChar k ℂ) (χ : MulChar k ℂ) (f P Q : Polynomial k)
    (hp : P.Monic) (hq : Q.Monic) :
    mixedLineWeight ψ χ f (P*Q) = mixedLineWeight ψ χ f P * mixedLineWeight ψ χ f Q := by
  rw [mixedLineWeight, polynomialPhaseWeight_mul ψ f P Q hp hq, monicRootProduct_mul P Q hp hq, map_mul]
  unfold mixedLineWeight
  ring

private def scaleConstant {n : ℕ} (pos : 0 < n) (u : kˣ) (P : MonicDegreeEq k n) : MonicDegreeEq k n :=
  ⟨P.val + C (((u:k)-1)*P.val.coeff 0), by
    constructor
    · simp only [coeff_add,coeff_C_of_ne_zero pos.ne',add_zero,P.property.1]
    · intro i hi
      simp only [coeff_add,coeff_C_of_ne_zero (pos.trans hi).ne',add_zero,P.property.2 i hi]⟩

private theorem scaleConstant_coeff {n : ℕ} (pos : 0 < n) (u : kˣ) (P : MonicDegreeEq k n) (i : ℕ) :
    (scaleConstant pos u P).val.coeff i = if i = 0 then (u:k)*P.val.coeff 0 else P.val.coeff i := by
  by_cases h : i = 0
  · subst i
    simp [scaleConstant]
    ring
  · simp only [scaleConstant,coeff_add,coeff_C_of_ne_zero h,ite_eq_right h,add_zero]

private def scaleConstantEquiv {n : ℕ} (pos : 0 < n) (u : kˣ) : MonicDegreeEq k n ≃ MonicDegreeEq k n where
  toFun := scaleConstant pos u
  invFun := scaleConstant pos u⁻¹
  left_inv P := Subtype.ext (by ext i; by_cases h : i=0 <;> simp [scaleConstant_coeff,h])
  right_inv P := Subtype.ext (by ext i; by_cases h : i=0 <;> simp [scaleConstant_coeff,h])

private theorem scaleConstant_phase (f : Polynomial k) {n : ℕ} (high : f.natDegree < n)
    (u : kˣ) (P : MonicDegreeEq k n) :
    polynomialMonicPhase f (scaleConstant (Nat.zero_lt_of_lt high) u P) = polynomialMonicPhase f P := by
  unfold polynomialMonicPhase
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  apply newtonPower_congr
  intro i hi le
  have h : i < n := le.trans_lt ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans_lt high)
  simp [monicReverseCoeff,h.le,scaleConstant_coeff, Nat.sub_ne_zero_of_lt h]

variable [Fintype k]

/-- Coefficients of the Euler series of the mixed phase by total degree. -/
def mixedLineLCoeff (ψ : AddChar k ℂ) (χ : MulChar k ℂ) (f : Polynomial k) (n : ℕ) : ℂ :=
  ∑ P : MonicDegreeEq k n, mixedLineWeight ψ χ f P.val

theorem mixedLineLCoeff_zero (ψ : AddChar k ℂ) (χ : MulChar k ℂ) (f : Polynomial k) :
    mixedLineLCoeff ψ χ f 0 = 1 := by
  have eq (P : MonicDegreeEq k 0) : monicRootProduct P.val = 1 := by
    simp [monicRootProduct,P.natDegree,P.property.1]
  simpa only [mixedLineLCoeff,mixedLineWeight,eq,map_one,mul_one,polynomialPhaseWeight_monic,
    polynomialPhaseLCoeff] using (polynomialPhaseLCoeff_zero ψ f)

theorem mixedLineLCoeff_vanish (ψ : AddChar k ℂ) (χ : MulChar k ℂ) (nontrivial : χ ≠ 1)
    (f : Polynomial k) {n : ℕ} (high : f.natDegree < n) : mixedLineLCoeff ψ χ f n = 0 := by
  obtain ⟨u,hu⟩ := MulChar.ne_one_iff.mp nontrivial
  let pos := Nat.zero_lt_of_lt high
  let e := scaleConstantEquiv pos u
  have weight (P : MonicDegreeEq k n) :
      mixedLineWeight ψ χ f (e P).val = χ (u:k) * mixedLineWeight ψ χ f P.val := by
    simp only [mixedLineWeight,polynomialPhaseWeight_monic,monicRootProduct,(e P).natDegree,P.natDegree]
    change ψ (polynomialMonicPhase f (scaleConstant pos u P)) * χ (_ * (scaleConstant pos u P).val.coeff 0) = _
    rw [scaleConstant_phase f high,scaleConstant_coeff,ite_eq_left rfl]
    simp only [map_mul]
    ring
  have cancel : χ (u:k) * mixedLineLCoeff ψ χ f n = mixedLineLCoeff ψ χ f n := by
    simpa only [mixedLineLCoeff,weight,Finset.mul_sum] using e.sum_comp (fun P ↦ mixedLineWeight ψ χ f P.val)
  exact (mul_eq_zero.mp (show (χ (u:k)-1) * mixedLineLCoeff ψ χ f n = 0 by
    rw [sub_mul,one_mul,cancel,sub_self])).resolve_left (sub_ne_zero.mpr hu)

def mixedLineL (ψ : AddChar k ℂ) (χ : MulChar k ℂ) (f : Polynomial k) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (f.natDegree+1), monomial i (mixedLineLCoeff ψ χ f i)

theorem mixedLineL_coeff (ψ : AddChar k ℂ) (χ : MulChar k ℂ) (nontrivial : χ ≠ 1) (f : Polynomial k) (n : ℕ) :
    (mixedLineL ψ χ f).coeff n = mixedLineLCoeff ψ χ f n := by
  by_cases h : n < f.natDegree+1
  · simp [mixedLineL,coeff_monomial,Finsupp.single_apply,h]
  · simp [mixedLineL,coeff_monomial,Finsupp.single_apply,h,mixedLineLCoeff_vanish ψ χ nontrivial f (by omega : f.natDegree<n)]

theorem mixedLineL_degree (ψ : AddChar k ℂ) (χ : MulChar k ℂ) (f : Polynomial k) :
    (mixedLineL ψ χ f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [mixedLineL,coeff_monomial,Finsupp.single_apply,show ¬ i < f.natDegree+1 by omega]

end DimensionGrowth.BettiPhaseGraph
