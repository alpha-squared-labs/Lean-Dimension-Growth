/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverMinorNorm
public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.TranslatedEvaluationMinors
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Integral shears of the first projective chart preserve the original
maximal-minor ideal. Shifting the centre in the coefficient polynomial
and shifting the numerator coordinates in the opposite direction selects
the value of the polynomial at that centre in the norm inequality. -/

@[expose] public noncomputable section
open MvPolynomial Module Matrix NumberField
open scoped Classical BigOperators
namespace DimensionGrowth

def projectiveChartShear {R : Type} [CommRing R] {n : ℕ} (y : Vec R n)
    (x : Vec R (n+1)) : Vec R (n+1) := Fin.cons (x 0) (fun i ↦ x i.succ+x 0*y i)

theorem projectiveChartShear_neg {R : Type} [CommRing R] {n : ℕ} (y : Vec R n)
    (x : Vec R (n+1)) : projectiveChartShear (-y) (projectiveChartShear y x) = x := by
  funext i
  cases i using Fin.cases <;> simp [projectiveChartShear]

theorem projectiveChartShear_coords {K : Type} [Field K] [NumberField K] {n : ℕ}
    (y : Vec (𝓞 K) n) (x : Vec (𝓞 K) (n+1)) (nz : x 0 ≠ 0) :
    let φ := algebraMap (𝓞 K) K
    firstChartCoordinates (φ ∘ projectiveChartShear y x) = firstChartCoordinates (φ ∘ x) + φ ∘ y := by
  intro φ
  ext i
  change (φ (x 0))⁻¹ * φ (x i.succ+x 0*y i) = (φ (x 0))⁻¹*φ (x i.succ)+φ (y i)
  rw [map_add,map_mul,mul_add,← mul_assoc,inv_mul_cancel₀ ((map_ne_zero_iff φ
    RingOfIntegers.coe_injective).mpr nz),one_mul]

private theorem affineChart_expansion {K : Type} [Field K] {n t : ℕ}
    (f : Poly K n) (deg : f.totalDegree ≤ t) (u : Vec K n) :
    eval u f = ∑ b : AffineTerms n t, eval u (monomial b.val 1)*f.coeff b.val := by
  conv_lhs => rw [← affineFromCoefficients_recover f deg]
  simp [affineFromCoefficients,eval_monomial,mul_comm]

private theorem chartShear_minorIdeal_le {K : Type} [Field K] [NumberField K] {n m t : ℕ}
    (x : Fin m → Vec (𝓞 K) (n+1)) (first : ∀ i, x i 0 ≠ 0) (y : Vec (𝓞 K) n) :
    rowMinorIdeal (projectiveChartEvaluation (projectiveChartShear y ∘ x) t) ≤
      rowMinorIdeal (projectiveChartEvaluation x t) := by
  let φ := algebraMap (𝓞 K) K
  let X := projectiveChartEvaluation x t
  let P (d : AffineTerms n t) : Poly (𝓞 K) n := affineTranslate y (monomial d.val 1)
  let B : Matrix (AffineTerms n t) (AffineTerms n t) (𝓞 K) := of fun b d ↦ (P d).coeff b.val
  have fac : projectiveChartEvaluation (projectiveChartShear y ∘ x) t = X*B := by
    apply Matrix.ext
    intro i d
    apply RingOfIntegers.coe_injective (K := K)
    let u := firstChartCoordinates (φ ∘ x i)
    let f := MvPolynomial.map φ (P d)
    have shifted : f = affineTranslate (φ ∘ y) (monomial d.val 1) := by
      simp only [f,P,affineTranslate_map,map_monomial,map_one]
    have degree : f.totalDegree ≤ t := by
      rw [shifted,affineTranslate_degree]
      exact (totalDegree_monomial_le ..).trans (Nat.le_of_lt_succ (mem_jetExponents.mp d.property))
    have first' : (φ ∘ projectiveChartShear y (x i)) 0 ≠ 0 :=
      (map_ne_zero_iff φ RingOfIntegers.coe_injective).mpr (first i)
    have original : (φ ∘ x i) 0 ≠ 0 := (map_ne_zero_iff φ RingOfIntegers.coe_injective).mpr (first i)
    change φ (projectiveChartEntry (projectiveChartShear y (x i)) d) =
      φ (∑ b : AffineTerms n t, projectiveChartEntry (x i) b * (P d).coeff b.val)
    rw [map_projectiveChartEntry,projectiveChartEntry_scale _ first',projectiveChartShear_coords _ _ (first i)]
    change φ (x i 0)^t * eval (u+φ ∘ y) (monomial d.val 1) = _
    rw [← affineTranslate_eval,← shifted,affineChart_expansion f degree,Finset.mul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [map_mul,map_projectiveChartEntry,projectiveChartEntry_scale _ original,
      show f.coeff b.val = φ ((P d).coeff b.val) from coeff_map ..,← mul_assoc]
    rfl
  rw [fac]
  apply Ideal.span_le.mpr
  rintro _ ⟨c,rfl⟩
  rw [rowMinor_mul_right]
  exact (rowMinorIdeal X).sum_mem (fun b _ ↦ (rowMinorIdeal X).mul_mem_left _ (Ideal.subset_span (Set.mem_range_self b)))

theorem projectiveChartShear_minorIdeal {K : Type} [Field K] [NumberField K] {n m : ℕ}
    (x : Fin m → Vec (𝓞 K) (n+1)) (first : ∀ i, x i 0 ≠ 0) (y : Vec (𝓞 K) n) (t : ℕ) :
    rowMinorIdeal (projectiveChartEvaluation (projectiveChartShear y ∘ x) t) =
      rowMinorIdeal (projectiveChartEvaluation x t) := by
  apply le_antisymm (chartShear_minorIdeal_le x first y)
  have back := chartShear_minorIdeal_le (t := t) (projectiveChartShear y ∘ x) first (-y)
  have eq : projectiveChartShear (-y) ∘ (projectiveChartShear y ∘ x) = x :=
    funext fun i ↦ projectiveChartShear_neg y (x i)
  rw [eq] at back
  exact back

theorem projectiveChartShear_width {K : Type} [Field K] [NumberField K] {n : ℕ}
    (y : Vec (𝓞 K) n) (x : Vec (𝓞 K) (n+1)) {U H : ℝ} (hU : 0 ≤ U) (one : 1 ≤ H)
    (width : ∀ i, integralWidth (x i : K) U) (size : ∀ i, integralWidth (y i : K) H)
    (j : Fin (n+1)) : integralWidth ((projectiveChartShear y x j : 𝓞 K) : K)
      ((2:ℝ)^finrank ℚ K*(U*H)) := by
  have upper : U ≤ U*H := le_mul_of_one_le_right hU one
  have pos : 0 ≤ U*H := hU.trans upper
  have two : 1 ≤ (2:ℝ)^finrank ℚ K := one_le_pow₀ (by norm_num)
  cases j using Fin.cases with
  | zero =>
    refine ⟨(x 0).property,fun v ↦ ((width 0).2 v).trans
      (upper.trans (le_mul_of_one_le_left pos two))⟩
  | succ j =>
    have p : integralWidth ((x 0:K)*(y j:K)) (U*H) :=
      ⟨(width 0).1.mul (size j).1,fun v ↦ by
        rw [map_mul,mul_pow]
        exact mul_le_mul ((width 0).2 v) ((size j).2 v) (by positivity) hU⟩
    exact integralWidth_add_same pos ⟨(width j.succ).1,fun v ↦ ((width j.succ).2 v).trans upper⟩ p

/-- A single integral chart centre detects the original minor ideal. All
widths are relative widths, so the finite-place content and the exponent
t*m of the coordinate width are explicit over each fixed number field. -/
theorem projectiveChart_centreNormBound {K : Type} [Field K] [NumberField K] {n m h δ : ℕ}
    (dim : m + Fintype.card (AffineTerms n h) = Fintype.card (AffineTerms n (h+δ)))
    (g : Poly (𝓞 K) n) (deg : g.totalDegree ≤ δ)
    (x : Fin m → Vec (𝓞 K) (n+1)) (first : ∀ i, x i 0 ≠ 0)
    (on : ∀ i, eval (firstChartCoordinates ((algebraMap (𝓞 K) K) ∘ x i))
      (MvPolynomial.map (algebraMap (𝓞 K) K) g) = 0)
    (nz : rowMinorIdeal (projectiveChartEvaluation x (h+δ)) ≠ ⊥) (y : Vec (𝓞 K) n) (ny : eval y g ≠ 0)
    {U H : ℝ} (hU : 0 ≤ U) (hH : 1 ≤ H) (width : ∀ i j, integralWidth (x i j : K) U)
    (size : ∀ i, integralWidth (y i : K) H) :
    let s := Fintype.card (AffineTerms n h)
    let E := projectiveChartEvaluation x (h+δ)
    ((Ideal.span {eval y g}).absNorm:ℝ)^s * (rowMinorIdeal E).absNorm ≤
      (m.factorial:ℝ)^finrank ℚ K * ((2:ℝ)^finrank ℚ K*(U*H))^((h+δ)*m) *
        (affineCoefficientIdeal g).absNorm^s := by
  let φ := algebraMap (𝓞 K) K
  let p := affineTranslate y g
  let z := projectiveChartShear (-y) ∘ x
  have val : p.coeff 0 = eval y g := by
    simpa only [eval_zero,constantCoeff_eq,zero_add] using affineTranslate_eval y 0 g
  have non : p ≠ 0 := fun d ↦ ny (by rw [← val,d]; rfl)
  have degree : p.totalDegree ≤ δ := (totalDegree_aeval_le (D := 1) g (fun i _ ↦ (totalDegree_add ..).trans
    (max_le (TauCeti.totalDegree_X_le _) (by simp)))).trans ((mul_one _).le.trans deg)
  have same := projectiveChartShear_minorIdeal x first (-y) (h+δ)
  have vanish (i) : eval (firstChartCoordinates (φ ∘ z i)) (MvPolynomial.map φ p) = 0 := by
    have neg : φ ∘ (-y) = -(φ ∘ y) := funext fun j ↦ map_neg _ _
    rw [show z i = projectiveChartShear (-y) (x i) from rfl,projectiveChartShear_coords _ _ (first i),
      show MvPolynomial.map φ p = _ from affineTranslate_map φ y g,affineTranslate_eval,neg,neg_add_cancel_right]
    exact on i
  have hpos : 0 ≤ (2:ℝ)^finrank ℚ K*(U*H) := by positivity
  have upper := projectiveChart_constantNormBound h δ dim p degree non z first vanish (same ▸ nz) hpos
    (fun i j ↦ projectiveChartShear_width (-y) (x i) hU hH (width i) (fun l ↦
      ⟨(size l).1.neg,fun v ↦ by
        change v (-(y l:K))^finrank ℚ K ≤ H
        rw [show v (-(y l:K)) = v (y l:K) from v.val.map_neg _]
        exact (size l).2 v⟩) j)
  simpa only [val,z,same,p,translated_coefficientIdeal] using upper

end DimensionGrowth
