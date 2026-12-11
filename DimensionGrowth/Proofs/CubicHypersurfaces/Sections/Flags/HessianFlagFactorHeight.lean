/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.Polynomials.PowerSubstitution
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid
import TauCeti.NumberTheory.Height.Polynomial.Factor
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The projective height of a repeated linear factor of a multivariate
polynomial. A fixed Kronecker substitution retains its normal vector, and
the one-variable Gelfond bound retains the whole multiplicity. -/

public noncomputable section
open MvPolynomial NumberField
namespace DimensionGrowth

private theorem substitution_linear_coeff {K : Type} [Field K] {n b : ℕ} (hb : 1 < b)
    (a : Vec K n) (i : Fin n) :
    (powerSubstitution b (linForm a)).coeff (b^i.val) = a i := by
  classical
  have eq (j : Fin n) : b^i.val = b^j.val ↔ i = j :=
    (Nat.pow_right_injective hb).eq_iff.trans Fin.val_inj
  simp only [powerSubstitution,linForm,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X',
    Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,eq,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- Gelfond's bound retains both the repeated normal and the height of
the residual polynomial after dividing by this normal. -/
theorem hyperplaneFactor_quotient_height (K : Type) [Field K] [NumberField K] (n d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : Vec K n) (h : Poly K n) (q : ℕ), a ≠ 0 → h ≠ 0 →
      ((linForm a)^q*h).totalDegree ≤ d →
      (Height.mulHeight a)^q * coeffHeight h ≤ C * coeffHeight ((linForm a)^q*h) := by
  classical
  let b := d+2
  have hb : 1 < b := by dsimp only [b]; omega
  let N := d*b^n
  let substitute : Poly K n →ₐ[K] Polynomial K := aeval (fun i : Fin n ↦ Polynomial.X ^ b^i.val)
  let test (i : Fin (N+1)) := (Polynomial.lcoeff K i.val).comp substitute.toLinearMap
  obtain ⟨c,hc,upper⟩ := fixedPolynomialFunctionals_height test d
  let D := (2 : ℝ)^(Module.finrank ℚ K*N)
  refine ⟨D*c,one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))) hc,?_⟩
  intro a h q na nh degree
  let g := (linForm a)^q*h
  have lin : linForm a ≠ 0 := by
    intro zero
    apply na
    funext i
    have eq := congrArg (eval (Pi.single i (1:K))) zero
    simpa [linForm,Pi.single_apply] using eq
  change g.totalDegree≤d at degree
  have ng : g ≠ 0 := mul_ne_zero (pow_ne_zero _ lin) nh
  let G := powerSubstitution b g
  let L := powerSubstitution b (linForm a)
  have nzG : G ≠ 0 := powerSubstitution_ne_zero g (by dsimp only [b]; omega) ng
  have degreeG : G.natDegree ≤ N := (powerSubstitution_degree hb.le g).trans (Nat.mul_le_mul_right _ degree)
  have zeroL : L ≠ 0 := by
    intro hz
    apply na
    funext i
    exact (substitution_linear_coeff hb a i).symm.trans (show L.coeff _ = 0 by simp [hz])
  let t := max L.natDegree (b^n)
  let index (i : Fin n) : Fin (t+1) := ⟨b^i.val, Nat.lt_succ_of_le
    ((Nat.pow_le_pow_right hb.le i.isLt.le).trans (le_max_right ..))⟩
  have normal : Height.mulHeight a ≤ L.mulHeight := by
    rw [Polynomial.mulHeight_eq_coeff (n := t+1) _ (fun j hj ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp j hj).trans (le_max_left ..))))]
    have recover (i) : L.coeff (index i).val = a i := substitution_linear_coeff hb a i
    simpa only [Function.comp_def,recover] using
      Height.mulHeight_comp_le index (fun j : Fin (t+1) ↦ L.coeff j.val)
  let R := powerSubstitution b h
  have degR : h.totalDegree≤d := (totalDegree_le_of_dvd_of_isDomain (dvd_mul_left h _) ng).trans degree
  have smallR : h.totalDegree<b := by dsimp [b];omega
  have nonzero : R≠0 := powerSubstitution_ne_zero h smallR nh
  have factor : G=L^q*R := by simp only [G,L,R,g,map_mul,map_pow]
  let f : Fin (q+1) → Polynomial K := Fin.lastCases R (fun _ ↦ L)
  have gelfond := Polynomial.prod_mulHeight_le_two_pow_mul_mulHeight_prod Finset.univ f
    (fun j _ ↦ Fin.lastCases (motive := fun i ↦ f i ≠ 0) (by simpa [f] using nonzero)
      (fun i ↦ by simpa [f] using zeroL) j)
  simp only [Fin.prod_univ_castSucc,f,Fin.lastCases_last,Fin.lastCases_castSucc,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,← factor] at gelfond
  have hG : G.mulHeight ≤ c * coeffHeight g := by
    rw [Polynomial.mulHeight_eq_coeff (n := N+1) _ (fun j hj ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp j hj).trans degreeG)))]
    exact upper g degree
  have residual : coeffHeight h≤R.mulHeight := by
    rw [Polynomial.mulHeight_eq_coeff (n := N+1) _ (fun j hj ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp j hj).trans
        ((powerSubstitution_degree hb.le h).trans (Nat.mul_le_mul_right _ degR)))))]
    let select (e : h.support) : Fin (N+1) := ⟨powerIndex b e.val,Nat.lt_succ_of_le
      ((powerIndex_le_of_mem_support hb.le h e.property).trans (Nat.mul_le_mul_right _ degR))⟩
    change Height.mulHeight (fun e : h.support ↦ h.coeff e.val)≤_
    have recover (e : h.support) : R.coeff (select e).val=h.coeff e.val := powerSubstitution_coeff h smallR e.property
    simpa only [Function.comp_def,recover] using Height.mulHeight_comp_le select (fun i : Fin (N+1) ↦ R.coeff i.val)
  calc
    (Height.mulHeight a)^q*coeffHeight h ≤ L.mulHeight^q*R.mulHeight := mul_le_mul
      (pow_le_pow_left₀ (Height.mulHeight_pos _).le normal _) residual (Height.mulHeight_pos _).le (pow_nonneg L.mulHeight_pos.le _)
    _ ≤ _ := gelfond
    _ ≤ D * (c * coeffHeight g) := mul_le_mul
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (Nat.mul_le_mul_left _ degreeG)) hG
      G.mulHeight_pos.le (pow_nonneg (by norm_num) _)
    _ = _ := (mul_assoc ..).symm

/-- Uniformly in g and its nonzero linear divisor, including the
multiplicity q, the normal height to the power q is bounded by the
relative projective coefficient height of g. -/
theorem hyperplaneFactor_height (K : Type) [Field K] [NumberField K] (n d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : Vec K n) (g : Poly K n) (q : ℕ), a ≠ 0 → g ≠ 0 →
      g.totalDegree ≤ d → (linForm a)^q ∣ g →
      (Height.mulHeight a)^q ≤ C * coeffHeight g := by
  obtain ⟨C,one,bound⟩ := hyperplaneFactor_quotient_height K n d
  refine ⟨C,one,?_⟩
  rintro a g q na ng deg ⟨h,rfl⟩
  have nh : h≠0 := fun zero ↦ ng (by simp [zero])
  exact (le_mul_of_one_le_right (pow_nonneg (Height.mulHeight_pos _).le _) (Height.one_le_mulHeight _)).trans
    (bound a h q na nh deg)

end DimensionGrowth
