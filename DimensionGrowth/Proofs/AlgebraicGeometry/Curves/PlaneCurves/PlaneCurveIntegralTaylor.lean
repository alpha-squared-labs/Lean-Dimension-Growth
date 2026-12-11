/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveIntegralTaylorTerms
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic

/-! A universal formal motion along any affine plane curve. All its
coefficients are polynomials in the original affine coordinates; no
factorial or partial derivative is inverted in their construction. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical Polynomial PowerSeries
namespace DimensionGrowth.PlaneSeries

variable {k : Type*} [Field k]

theorem implicitPolynomial_root (F : Poly k 2) :
    ∃ z : (Poly k 2)⟦X⟧, (implicitPolynomial F).IsRoot z := by
  obtain ⟨z,root,_⟩ := lift_simple_root (implicitPolynomial F) (a := -(pderiv 0 F))
    (by rw [implicitPolynomial_reduction]; simp [Polynomial.IsRoot])
    (by rw [implicitPolynomial_reduction]; simp)
  exact ⟨z,root⟩

private theorem scaledTerm (a D : Poly k 2) (z : (Poly k 2)⟦X⟧) (i j : ℕ) (high : 2 ≤ i + j) :
    PowerSeries.C a * (PowerSeries.C D^2 * PowerSeries.X)^i * (PowerSeries.C D*PowerSeries.X*z)^j =
      (PowerSeries.C D^2*PowerSeries.X) *
        (PowerSeries.X^(i+j-1)*(PowerSeries.C (a*D^(2*i+j-2)) *z^j)) := by
  let b := PowerSeries.C D
  let T := (PowerSeries.X : (Poly k 2)⟦X⟧)
  have de : b^(2*i)*b^j = b^2*b^(2*i+j-2) := by
    rw [←pow_add,←pow_add]
    congr 1
    omega
  have te : T^i*T^j = T*T^(i+j-1) := by
    rw [←pow_add,←pow_succ']
    congr 1
    omega
  calc
    _ = PowerSeries.C a*(b^(2*i)*b^j)*(T^i*T^j)*z^j := by
      dsimp only [b,T]
      rw [mul_pow,mul_pow,mul_pow,←pow_mul]
      ring
    _ = _ := by
      rw [de,te,map_mul,map_pow]
      dsimp only [b,T]
      ring

def flow (F : Poly k 2) (z : (Poly k 2)⟦X⟧) : Poly k 2 →ₐ[k] (Poly k 2)⟦X⟧ :=
  aeval ![PowerSeries.C (X 0)+PowerSeries.C (pderiv 1 F)^2*PowerSeries.X,
        PowerSeries.C (X 1)+PowerSeries.C (pderiv 1 F)*PowerSeries.X*z]

theorem flow_equation (F : Poly k 2) (z : (Poly k 2)⟦X⟧) (root : (implicitPolynomial F).IsRoot z) :
    flow F z F = PowerSeries.C F := by
  let D := pderiv 1 F
  let b := PowerSeries.C D
  let T := (PowerSeries.X : (Poly k 2)⟦X⟧)
  let φ := IsScalarTower.toAlgHom k (Poly k 2) (Poly k 2)⟦X⟧
  have eq := taylor_separate F φ (b^2*T) (b*T*z)
  change flow F z F = PowerSeries.C F + PowerSeries.C (pderiv 0 F)*(b^2*T)+b*(b*T*z)+
      ∑ e ∈ highTerms F,PowerSeries.C ((planeTaylorPolynomial F).coeff e)*(b^2*T)^(e 0)*(b*T*z)^(e 1) at eq
  have sum : (∑ e ∈ highTerms F,
      PowerSeries.C ((planeTaylorPolynomial F).coeff e)*(b^2*T)^(e 0)*(b*T*z)^(e 1)) =
      (b^2*T)*(∑ e ∈ highTerms F,T^(e 0+e 1-1)*(PowerSeries.C (weightedCoeff F e)*z^(e 1))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he ↦ scaledTerm _ D z (e 0) (e 1) (Finset.mem_filter.mp he).2
  rw [eq,sum]
  calc
    _ = PowerSeries.C F+(b^2*T)*((implicitPolynomial F).eval z) := by
      rw [implicitPolynomial_eval]
      dsimp only [T]
      ring
    _ = _ := by rw [root.eq_zero,mul_zero,add_zero]

theorem implicitPolynomial_root_degree (F : Poly k 2) (z : (Poly k 2)⟦X⟧)
    (root : (implicitPolynomial F).IsRoot z) (n : ℕ) :
    (PowerSeries.coeff n z).totalDegree ≤ 2*F.totalDegree*n+F.totalDegree := by
  let d := F.totalDegree
  have eq := root.eq_zero
  rw [implicitPolynomial_eval,add_assoc] at eq
  have fixed := eq_neg_of_add_eq_zero_left eq
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [congrArg (PowerSeries.coeff n) fixed,map_neg,totalDegree_neg,map_add,map_sum]
    apply (totalDegree_add ..).trans (max_le ?_ ?_)
    · exact (bounded_C (2*d) n (pderiv 0 F) n le_rfl).trans (Nat.add_le_add_left
        ((totalDegree_pderiv_le ..).trans (Nat.sub_le ..)) _)
    apply totalDegree_finsetSum_le
    intro e he
    let h := e 0+e 1-1
    have high := (Finset.mem_filter.mp he).2
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with used
    · rw [PowerSeries.coeff_C_mul]
      have bz : Bounded (2*d) d (n-h) z := fun m hm ↦ ih m (by dsimp only [h] at hm; omega)
      have pw := bounded_pow bz (e 1) (n-h) le_rfl
      have term := (totalDegree_mul ..).trans (Nat.add_le_add (weightedCoeff_degree F he) pw)
      apply term.trans
      change d*(2*e 0+e 1-1)+(2*d*(n-h)+e 1*d) ≤ 2*d*n+d
      have scalar := congrArg (fun j : ℕ ↦ d*j) (show (2*e 0+e 1-1)+2*(n-h)+e 1=2*n+1 by
        dsimp only [h]
        omega)
      nlinarith only [scalar]
    · simp

theorem flow_degree (F P : Poly k 2) (z : (Poly k 2)⟦X⟧) (root : (implicitPolynomial F).IsRoot z)
    (n : ℕ) : (PowerSeries.coeff n (flow F z P)).totalDegree ≤ P.totalDegree+2*F.totalDegree*n := by
  let d := F.totalDegree
  let D := pderiv 1 F
  have dD : D.totalDegree ≤ d := (totalDegree_pderiv_le ..).trans (Nat.sub_le ..)
  rw [Nat.add_comm]
  apply bounded_aeval (2*d) n _ _ P n le_rfl
  intro i m hm
  fin_cases i
  · change (PowerSeries.coeff m (PowerSeries.C (X 0)+PowerSeries.C D^2*PowerSeries.X)).totalDegree ≤ _
    rw [map_add]
    apply (totalDegree_add ..).trans (max_le ?_ ?_)
    · simpa only [totalDegree_X] using bounded_C (2*d) n (X (0:Fin 2) : Poly k 2) m hm
    · rw [←map_pow,PowerSeries.coeff_C_mul,PowerSeries.coeff_X]
      split_ifs with h
      · rw [mul_one]
        apply (totalDegree_pow ..).trans
        have := Nat.mul_le_mul_left 2 dD
        subst m
        omega
      · simp
  · change (PowerSeries.coeff m (PowerSeries.C (X 1)+PowerSeries.C D*PowerSeries.X*z)).totalDegree ≤ _
    rw [map_add]
    apply (totalDegree_add ..).trans (max_le ?_ ?_)
    · simpa only [totalDegree_X] using bounded_C (2*d) n (X (1:Fin 2) : Poly k 2) m hm
    · rw [show PowerSeries.C D*PowerSeries.X*z = PowerSeries.X^1*(PowerSeries.C D*z) by ring,
        PowerSeries.coeff_X_pow_mul']
      split_ifs with hm'
      · rw [PowerSeries.coeff_C_mul]
        apply (totalDegree_mul ..).trans
        have b := implicitPolynomial_root_degree F z root (m-1)
        change _ ≤ 2*d*m+1
        change _ ≤ 2*d*(m-1)+d at b
        have e := congrArg (fun l : ℕ ↦ 2*d*l) (show m-1+1=m by omega)
        nlinarith only [b,dD,e]
      · simp

theorem flow_constant (F P : Poly k 2) (z : (Poly k 2)⟦X⟧) :
    PowerSeries.constantCoeff (flow F z P)=P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [flow,PowerSeries.algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add P Q hp hq => simp [hp,hq]
  | mul_X P i ih =>
    rw [map_mul,map_mul,ih]
    fin_cases i <;> simp [flow]

end DimensionGrowth.PlaneSeries
