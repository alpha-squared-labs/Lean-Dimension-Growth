/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.HighMultiplicityPlanePoints
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic

/-! All points singular at every selected prime ideal, without
any bound on the characteristic-zero equation coefficients. -/

public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- In residue characteristic prime to the degree, one original
partial derivative cuts out all points of multiplicity at least two. -/
theorem doublePoint_derivativeCover {k : Type} [Field k] {n δ : ℕ}
    (F : Poly k n) (hom : F.IsHomogeneous δ) (nf : F≠0) (unit : (δ:k)≠0) :
    ∃ H : Poly k n, H≠0 ∧ H.IsHomogeneous (δ-1) ∧
      ∀ x : Vec k n, pointOrderAtLeast F x 2 → eval x H=0 := by
  obtain ⟨j,nh⟩ : ∃ i, pderiv i F≠0 := by
    by_contra! none
    have e : C (δ:k)*F=0 := by
      simpa only [none,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,map_natCast] using hom.sum_X_mul_pderiv.symm
    exact (mul_ne_zero (C_ne_zero.mpr unit) nf) e
  exact ⟨pderiv j F,nh,hom.pderiv,fun x hx ↦ ((pointOrder_two_iff_singular F x).mp hx).2 j⟩

/-- A single degree-(δ−1) equation contains the original points whose
reductions are singular at every selected prime. The sole arithmetic
requirement is the norm product needed for the indicated interpolation. -/
theorem singularPlane_globalEquation {K : Type} [Field K] [NumberField K] {δ : ℕ} {F : Poly K 3} {A B : ℝ}
    (model : PlaneCurveIntegralFrame F δ A) (aOne : 1≤A) (bOne : 1≤B) (S : Finset (Ideal (𝓞 K)))
    (maximal : ∀ P∈S, P.IsMaximal) (content : ∀ P∈S, A<P.absNorm) (degreeUnit : ∀ P∈S, (δ:𝓞 K)∉P)
    (budget : let t := δ-1; let s := (t+2).choose 2
      (s.factorial:ℝ)^finrank ℚ K*(A*B)^(t*s)<∏ P∈S, (P.absNorm:ℝ)) :
    ∃ H : Poly K 3, H≠0 ∧ H.IsHomogeneous (δ-1) ∧
      ∀ p∈atHeight (hypersurface F) B, (∀ P (hP : P∈S),
        residueOrderAtLeast P (maximal P hP) model.equation (model.x p) 2) → p∈hypersurface H := by
  let Y := {p∈atHeight (hypersurface F) B | ∀ P (hP : P∈S),
    residueOrderAtLeast P (maximal P hP) model.equation (model.x p) 2}
  have finite : Y.Finite := (atHeight_finite _ _).subset (fun _ h ↦ h.1)
  let _ : Finite Y := finite.to_subtype
  let y (p : Y) := model.x p.val
  have width (p : Y) (j) : integralWidth (y p j:K) (A*B) := by
    have w := model.width p.val j
    exact ⟨w.1,fun v ↦ (w.2 v).trans (mul_le_mul_of_nonneg_left p.property.1.2 (zero_le_one.trans aOne))⟩
  have localForm (P) (hP : P∈S) : ∃ H : Poly (𝓞 K ⧸ P) 3, H≠0 ∧ H.IsHomogeneous (δ-1) ∧
      ∀ p : Y, eval (Ideal.Quotient.mk P ∘ y p) H=0 := by
    let _ := maximal P hP
    let _ := Ideal.Quotient.field P
    let red := Ideal.Quotient.mk P
    have d : (δ:𝓞 K ⧸ P)≠0 := by
      rw [←map_natCast red δ]
      exact fun z ↦ degreeUnit P hP (Ideal.Quotient.eq_zero_iff_mem.mp z)
    obtain ⟨G,nG,hG,on⟩ := doublePoint_derivativeCover (MvPolynomial.map red model.equation)
      (model.homogeneous.map red) (model.equationReduction P (content P hP)) d
    exact ⟨G,nG,hG,fun p ↦ on _ (p.property.2 P hP)⟩
  obtain ⟨H,nH,hH,van⟩ := residueForms_globalInterpolation y (A*B)
    (mul_nonneg (zero_le_one.trans aOne) (zero_le_one.trans bOne)) width S maximal localForm budget
  refine ⟨H,nH,hH,?_⟩
  intro p hp sing
  have on := van ⟨p,hp,sing⟩
  obtain ⟨a,na,lift⟩ := model.lifts p
  change eval ((algebraMap (𝓞 K) K) ∘ model.x p) H=0 at on
  rw [lift,hH.eval_smul] at on
  exact (mul_eq_zero.mp on).resolve_left (pow_ne_zero _ na)

end DimensionGrowth
