/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.AffineCubicClosure
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Two univariate tests for the coefficients of an affine cubic. The
Kronecker exponents separate its monomials before and after dilation. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def powerCurve (b : ℕ) (t : k) : Vec k n := fun i ↦ t^(b^i.val)

def translatedPowerTest (b : ℕ) (a : Vec k n) (f : Poly k n) : Polynomial k :=
  powerSubstitution b (aeval (fun i ↦ X i + C (a i)) f)

theorem translatedPowerTest_degree (b : ℕ) (hb : 1 ≤ b) (a : Vec k n) (f : Poly k n) :
    (translatedPowerTest b a f).natDegree ≤ f.totalDegree*b^n := by
  have h := totalDegree_aeval_le (D := 1) f (f := fun i ↦ X i + C (a i))
    (fun i _ ↦ (totalDegree_add ..).trans (max_le (TauCeti.totalDegree_X_le _) (by simp)))
  exact (powerSubstitution_degree hb _).trans (Nat.mul_le_mul_right _ (h.trans_eq (mul_one _)))

theorem translatedPowerTest_eval (b : ℕ) (a : Vec k n) (f : Poly k n) (t : k) :
    (translatedPowerTest b a f).eval t = eval (powerCurve b t + a) f := by
  rw [translatedPowerTest,powerSubstitution_eval]
  change aeval (R := k) (powerCurve b t) (aeval _ f) = _
  rw [comp_aeval_apply]
  simp only [map_add,aeval_X,aeval_C,Algebra.algebraMap_self_apply,Pi.add_def]
  rfl

/-- The Z-polynomial f(l Z,l Z^b,...). Multiplication by the factor
l^|e| preserves the support when l is nonzero. -/
def dilatedPowerTest (b : ℕ) (l : k) (f : Poly k n) : Polynomial k :=
  ∑ e ∈ f.support, Polynomial.C (l^e.degree * f.coeff e) * Polynomial.X ^ powerIndex b e

theorem dilatedPowerTest_degree (b : ℕ) (hb : 1 ≤ b) (l : k) (f : Poly k n) :
    (dilatedPowerTest b l f).natDegree ≤ f.totalDegree*b^n :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ he ↦ (Polynomial.natDegree_C_mul_le ..).trans
    ((Polynomial.natDegree_X_pow_le _).trans (powerIndex_le_of_mem_support hb f he))

theorem dilatedPowerTest_coeff {b : ℕ} (l : k) (f : Poly k n) (hb : f.totalDegree < b)
    {e : Fin n →₀ ℕ} (he : e ∈ f.support) :
    (dilatedPowerTest b l f).coeff (powerIndex b e) = l^e.degree * f.coeff e := by
  classical
  rw [dilatedPowerTest,Polynomial.finsetSum_coeff,Finset.sum_eq_single e]
  · simp only [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_true,mul_one]
  · intro s hs ne
    have bound (d : Fin n →₀ ℕ) (mem : d ∈ f.support) (i : Fin n) : d i < b := calc
      d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j)) (Finset.mem_univ i)
      _ = d.degree := d.degree_eq_sum.symm
      _ ≤ f.totalDegree := le_totalDegree mem
      _ < _ := hb
    have different : powerIndex b s ≠ powerIndex b e := fun eq ↦ ne
      (DFunLike.coe_injective (powerIndex_inj (Nat.zero_lt_of_lt hb) _ _ (bound s hs) (bound e he) eq))
    simp only [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_right (Ne.symm different),mul_zero]
  · exact fun h ↦ (h he).elim

theorem dilatedPowerTest_eval (b : ℕ) (l : k) (f : Poly k n) (t : k) :
    (dilatedPowerTest b l f).eval t = eval (l • powerCurve b t) f := by
  conv_rhs => rw [f.as_sum]
  simp only [dilatedPowerTest,map_sum,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,eval_monomial]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finsupp.prod_fintype e (fun i j ↦ ((l • powerCurve b t) i)^j) (fun _ ↦ pow_zero _)]
  simp only [Pi.smul_apply,smul_eq_mul,powerCurve,mul_pow,Finset.prod_mul_distrib,← pow_mul,
    Finset.prod_pow_eq_pow_sum,Finsupp.degree_eq_sum,powerIndex,mul_comm (b ^ _)]
  ring

/-- Evaluation on the affine chart with homogenizing coordinate one. -/
theorem affineCubicClosure_chartValue (f : Poly k n) (deg : f.totalDegree = 3) (l : k) (a z : Vec k n) :
    eval (Fin.snoc z 1) (affineCubicClosure f l a) = eval (l • z+a) f := by
  have sum := sum_homogeneousComponent f
  rw [deg] at sum
  simpa only [Fin.append_right_eq_snoc,one_pow,one_mul,one_smul,← map_sum,sum] using
    affineCubicClosure_value f l a z 1

end DimensionGrowth
