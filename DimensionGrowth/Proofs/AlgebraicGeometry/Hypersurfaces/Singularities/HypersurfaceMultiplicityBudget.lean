/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectivePlaneMultiplicityDeterminant
public import DimensionGrowth.Proofs.Arithmetic.Interpolation.HighMultiplicityInterpolation
import DimensionGrowth.Proofs.Arithmetic.Divisibility.MinorProductUpper
import Mathlib.Tactic

/-! The small-multiplicity part of Binyamini–Cluckers–Kato, Proposition
13, on an individual projective residue class. The threshold and the
prime norm do not involve the coefficients or the varying degree. -/

public noncomputable section
open MvPolynomial NumberField Matrix Module
open scoped Classical
namespace DimensionGrowth

/-- A free multiplicity scale trades the local prime norm for the number of residue classes.
The archimedean logarithm retains its coefficient one, uniformly in the number field. -/
theorem hypersurface_lowMultiplicityBudgetAtScale (K : Type) [Field K] [NumberField K]
    {n δ μ v : ℕ} {A B q L : ℝ} (dim : 0<n) (degree : 4*(n+1)≤δ) (pos : 0<μ)
    (aOne : 1≤A) (bTwo : 2≤B) (qp : 0<q)
    (lOne : 1≤L)
    (large : 4*(((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+Real.log B)<L*Real.log q)
    (small : ((n:ℝ)+1)*μ*L^n≤δ)
    (valuation : hypersurfaceMultiplicityGain n ((δ-1+(n+1)).choose (n+1)) μ≤v) :
    let t := δ-1; let s := (t+(n+1)).choose (n+1)
    (s.factorial:ℝ)^finrank ℚ K*(A*B)^(t*s)<q^v := by
  intro t s
  let a := (n.factorial:ℝ)*s/μ
  have np : (0:ℝ)<n := Nat.cast_pos.mpr dim
  have nOne : (1:ℝ)≤n := by exact_mod_cast dim
  have np₁ : (0:ℝ)<n+1 := by positivity
  have dp : (0:ℝ)<δ := by exact_mod_cast (show 0<δ by omega)
  have mp : (0:ℝ)<μ := Nat.cast_pos.mpr pos
  have dpn : 4*((n:ℝ)+1)≤δ := by exact_mod_cast degree
  have sp : (0:ℝ)<s := by exact_mod_cast Nat.choose_pos (Nat.le_add_left (n+1) t)
  have lp := zero_lt_one.trans_le lOne
  let c := ((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+Real.log B
  have cp : 0≤c := by dsimp only [c]; positivity [Real.log_nonneg (show (1:ℝ)≤2 by norm_num),Real.log_nonneg aOne, Real.log_nonneg (show 1≤B by linarith)]
  have qs : 0≤Real.log q := by
    by_contra! neg
    have h := mul_nonpos_of_nonneg_of_nonpos lp.le neg.le
    change 4*c<L*Real.log q at large
    linarith only [large,h,cp]
  have tOne : 1≤t := by dsimp [t]; omega
  have power : (δ:ℝ)^(n+1)≤((n:ℝ)+1)*n.factorial*s := by
    have h := Nat.pow_succ_le_ascFactorial δ (n+1)
    rw [Nat.ascFactorial_eq_factorial_mul_choose',Nat.factorial_succ,
      show δ+(n+1)-1=t+(n+1) by dsimp only [t]; omega] at h
    exact_mod_cast h
  have root : (δ:ℝ)*L≤a^((n:ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (mul_nonneg dp.le lp.le) (by dsimp only [a]; positivity) np).mpr
    rw [Real.rpow_natCast,mul_pow]
    apply (le_div_iff₀ mp).mpr
    apply le_of_mul_le_mul_left (a:=(n:ℝ)+1) _ np₁
    change ((n:ℝ)+1)*((δ:ℝ)^n*L^n*μ)≤((n:ℝ)+1)*((n.factorial:ℝ)*s)
    have scaled := mul_le_mul_of_nonneg_left small (pow_nonneg dp.le n)
    change (δ:ℝ)^n*(((n:ℝ)+1)*μ*L^n)≤_ at scaled
    rw [pow_succ] at power
    linarith only [scaled,power]
  have ratio : (1:ℝ)/2≤(n:ℝ)/(n+1) := (le_div_iff₀ np₁).mpr (by linarith only [nOne])
  have main := mul_le_mul ratio (mul_le_mul_of_nonneg_left root sp.le)
    (mul_nonneg sp.le (mul_nonneg dp.le lp.le)) (div_nonneg np.le np₁.le)
  have loss := mul_le_mul_of_nonneg_right (dpn.trans (le_mul_of_one_le_right dp.le lOne)) sp.le
  change (n:ℝ)/(n+1)*(s*a^((n:ℝ)⁻¹))-(n+1)*s≤v at valuation
  have vLow : (s:ℝ)*δ*L/4≤v := by linarith only [main,loss,valuation]
  have ap := zero_lt_one.trans_le aOne
  have bp : 0<B := by linarith
  have fac := mul_le_mul_of_nonneg_left (evaluationMinor_logFactorial (n:=n+1) (m:=s) tOne le_rfl)
    (Nat.cast_nonneg (finrank ℚ K) (α:=ℝ))
  have tδ : (t:ℝ)≤δ := Nat.cast_le.mpr (Nat.sub_le δ 1)
  have ts := mul_nonneg (Nat.cast_nonneg t (α:=ℝ)) sp.le
  apply (Real.log_lt_log_iff (mul_pos (pow_pos (by exact_mod_cast s.factorial_pos) _) (pow_pos (mul_pos ap bp) _))
    (pow_pos qp _)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_mul ap.ne' bp.ne',Nat.cast_mul]
  push_cast at fac
  calc
    _ ≤ ((t:ℝ)*s)*(((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+Real.log B) := by linarith only [fac]
    _ ≤ ((δ:ℝ)*s)*c := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right tδ sp.le) cp
    _ = ((s:ℝ)*δ/4)*(4*c) := by ring
    _ < ((s:ℝ)*δ/4)*(L*Real.log q) := mul_lt_mul_of_pos_left large (by positivity)
    _ = ((s:ℝ)*δ*L/4)*Real.log q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right vLow qs

/-- Below (n+1) μ (1+log B)^n ≤ δ a prime of sufficiently large
logarithmic norm forces the degree-(δ−1) interpolation determinant to
vanish. The allowed lower bound for the norm depends only on n, K, and
the fixed coordinate balancing factor. -/
theorem hypersurface_lowMultiplicityBudget (K : Type) [Field K] [NumberField K]
    {n δ μ v : ℕ} {A B q : ℝ} (dim : 0<n) (degree : 4*(n+1)≤δ) (pos : 0<μ)
    (aOne : 1≤A) (bTwo : 2≤B) (qp : 0<q)
    (large : 4*(((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+1)<Real.log q)
    (small : ((n:ℝ)+1)*μ*(1+Real.log B)^n≤δ)
    (valuation : hypersurfaceMultiplicityGain n ((δ-1+(n+1)).choose (n+1)) μ≤v) :
    let t := δ-1; let s := (t+(n+1)).choose (n+1)
    (s.factorial:ℝ)^finrank ℚ K*(A*B)^(t*s)<q^v := by
  let L := 1+Real.log B
  let c := ((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A
  have bp : 0≤Real.log B := Real.log_nonneg (by linarith)
  have cp : 0≤c := by dsimp only [c]; positivity [Real.log_nonneg (show (1:ℝ)≤2 by norm_num),Real.log_nonneg aOne]
  have one : 1≤L := le_add_of_nonneg_right bp
  apply hypersurface_lowMultiplicityBudgetAtScale K dim degree pos aOne bTwo qp one _ small valuation
  calc
    4*(c+Real.log B) ≤ L*(4*(c+1)) := by dsimp only [L]; nlinarith only [mul_nonneg cp bp]
    _ < L*Real.log q := mul_lt_mul_of_pos_left large (zero_lt_one.trans_le one)

/-- Each low-multiplicity residue class contributes one original nonzero
degree-(δ−1) equation, uniformly over all number fields at their own
relative integral widths. -/
theorem hypersurface_lowMultiplicityClassEquationAtScale {K k ι : Type}
    [Field K] [NumberField K] [Field k] [Finite ι] {n δ μ : ℕ} {A B L : ℝ}
    (dim : 0<n) (degree : 4*(n+1)≤δ) (pos : 0<μ) (aOne : 1≤A) (bTwo : 2≤B)
    (red : 𝓞 K →+* k) (surj : Function.Surjective red) (np : RingHom.ker red≠⊥)
    (lOne : 1≤L)
    (large : 4*(((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+Real.log B)<L*Real.log (RingHom.ker red).absNorm)
    (small : ((n:ℝ)+1)*μ*L^n≤δ)
    (F : Poly (𝓞 K) (n+2)) (hom : F.IsHomogeneous δ) (x : ι → Vec (𝓞 K) (n+2))
    (on : ∀ i, eval (x i) F=0) (width : ∀ i j, integralWidth (x i j:K) (A*B))
    (b : Vec k (n+2)) (nb : b≠0) (repr : ∀ i, ∃ a : k, a≠0 ∧ red ∘ x i=a • b)
    (order : pointOrderAtLeast (MvPolynomial.map red F) b μ)
    (exactOrder : ¬pointOrderAtLeast (MvPolynomial.map red F) b (μ+1)) :
    ∃ G : Poly K (n+2), G≠0 ∧ G.IsHomogeneous (δ-1) ∧ ∀ i, eval (algebraMap (𝓞 K) K ∘ x i) G=0 := by
  let t := δ-1
  let s := (t+(n+1)).choose (n+1)
  let P := RingHom.ker red
  have U := mul_nonneg (zero_le_one.trans aOne) (show 0≤B by linarith)
  apply homogeneousInterpolation_of_vanishingMinors (n:=n+1) t x (A*B) width
  intro _ rows p deg entries
  let D : Matrix (Fin s) (Fin s) (𝓞 K) := of fun i j ↦ eval (x (rows i)) (p j)
  obtain ⟨v,dv,num⟩ := projectiveHypersurface_multiplicityDet dim red surj np F hom (x ∘ rows)
    (fun i ↦ on (rows i)) b nb (fun i ↦ repr (rows i)) pos order exactOrder p deg
  by_contra nonzero
  change D.det≠0 at nonzero
  have pq : 0<P.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp np)
  have budget := hypersurface_lowMultiplicityBudgetAtScale K dim degree pos aOne bTwo (Nat.cast_pos.mpr pq) lOne large small num
  have lo := Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp nonzero)))
    (Ideal.absNorm_dvd_absNorm_of_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr dv)))
  rw [map_pow] at lo
  let φ := algebraMap (𝓞 K) K
  have up := integralDet_width (D.map φ) ((A*B)^t) (pow_nonneg U _) entries
  rw [show (D.map φ).det=φ D.det from (φ.map_det D).symm,Fintype.card_fin,←pow_mul] at up
  have cap := norm_le_relativeWidth (mul_nonneg (by positivity) (pow_nonneg U _)) D.det up
  exact budget.not_ge (((by exact_mod_cast lo) : (P.absNorm:ℝ)^v ≤ (Ideal.span {D.det}).absNorm).trans cap)

/-- The polylogarithmic prime window as a specialization of the free-scale estimate. -/
theorem hypersurface_lowMultiplicityClassEquation {K k ι : Type}
    [Field K] [NumberField K] [Field k] [Finite ι] {n δ μ : ℕ} {A B : ℝ}
    (dim : 0<n) (degree : 4*(n+1)≤δ) (pos : 0<μ) (aOne : 1≤A) (bTwo : 2≤B)
    (red : 𝓞 K →+* k) (surj : Function.Surjective red) (np : RingHom.ker red≠⊥)
    (large : 4*(((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A+1)<Real.log (RingHom.ker red).absNorm)
    (small : ((n:ℝ)+1)*μ*(1+Real.log B)^n≤δ)
    (F : Poly (𝓞 K) (n+2)) (hom : F.IsHomogeneous δ) (x : ι → Vec (𝓞 K) (n+2))
    (on : ∀ i, eval (x i) F=0) (width : ∀ i j, integralWidth (x i j:K) (A*B))
    (b : Vec k (n+2)) (nb : b≠0) (repr : ∀ i, ∃ a : k, a≠0 ∧ red ∘ x i=a • b)
    (order : pointOrderAtLeast (MvPolynomial.map red F) b μ)
    (exactOrder : ¬pointOrderAtLeast (MvPolynomial.map red F) b (μ+1)) :
    ∃ G : Poly K (n+2), G≠0 ∧ G.IsHomogeneous (δ-1) ∧ ∀ i, eval (algebraMap (𝓞 K) K ∘ x i) G=0 := by
  let c := ((n:ℝ)+2)*Real.log 2*(finrank ℚ K:ℝ)+Real.log A
  have bp : 0≤Real.log B := Real.log_nonneg (by linarith)
  have cp : 0≤c := by dsimp only [c]; positivity [Real.log_nonneg (show (1:ℝ)≤2 by norm_num),Real.log_nonneg aOne]
  apply hypersurface_lowMultiplicityClassEquationAtScale dim degree pos aOne bTwo red surj np
    (le_add_of_nonneg_right bp) _ small F hom x on width b nb repr order exactOrder
  calc
    4*(c+Real.log B) ≤ (1+Real.log B)*(4*(c+1)) := by nlinarith only [mul_nonneg cp bp]
    _ < _ := mul_lt_mul_of_pos_left large (by linarith only [bp])

end DimensionGrowth
