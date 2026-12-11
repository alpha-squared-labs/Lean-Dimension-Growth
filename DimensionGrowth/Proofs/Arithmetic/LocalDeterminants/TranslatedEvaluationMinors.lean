/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.EvaluationMinorNorm
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.AbsoluteValue.Int
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Evaluate in integral coordinates translated by one centre. The
column degrees control the individual determinant. Both of the ideals
in the estimate belong to the original equation and original rows. -/

public noncomputable section
open MvPolynomial NumberField Matrix
open scoped BigOperators Classical
namespace DimensionGrowth

private theorem translated_content_le {R : Type} [CommRing R] {n : ℕ} (y : Vec R n) (g : Poly R n) :
    affineCoefficientIdeal (affineTranslate y g) ≤ affineCoefficientIdeal g := by
  let J := affineCoefficientIdeal g
  let φ := Ideal.Quotient.mk J
  have zero : MvPolynomial.map φ g = 0 := by
    ext d
    rw [coeff_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self _))
  have z : MvPolynomial.map φ (affineTranslate y g) = 0 := by
    rw [affineTranslate_map,zero]
    exact map_zero _
  apply Ideal.span_le.mpr
  rintro _ ⟨d,rfl⟩
  exact Ideal.Quotient.eq_zero_iff_mem.mp (show φ ((affineTranslate y g).coeff d) = 0 by
    rw [← coeff_map,z]; rfl)

theorem translated_coefficientIdeal {R : Type} [CommRing R] [IsDomain R] [Infinite R] {n : ℕ}
    (y : Vec R n) (g : Poly R n) : affineCoefficientIdeal (affineTranslate y g) = affineCoefficientIdeal g := by
  have back : affineTranslate (-y) (affineTranslate y g) = g := MvPolynomial.funext fun x ↦ by
    simp only [affineTranslate_eval,neg_add_cancel_right]
  apply le_antisymm (translated_content_le y g)
  simpa only [back] using translated_content_le (-y) (affineTranslate y g)

private theorem evaluationMinor_absNorm_le {K : Type} [Field K] [NumberField K] {n m t : ℕ}
    (x : Fin m → Vec (Integers K) n) (c : Fin m → AffineTerms n t) (U : ℝ)
    (box : ∀ i j (v : InfinitePlace K), v (x i j:K) ≤ U) :
    ((Ideal.span {rowMinor (affineEvaluationMatrix x t) c}).absNorm:ℝ) ≤
      ((m.factorial:ℝ) * U^(∑ i, (c i).val.degree)) ^ Module.finrank ℚ K := by
  let A := (affineEvaluationMatrix x t).submatrix id c
  let φ := algebraMap (Integers K) K
  have entry (v : InfinitePlace K) (i j) : v ((A.map φ) i j) ≤ U^(c j).val.degree := by
    change v (φ (eval (x i) (monomial (c j).val 1))) ≤ _
    rw [eval_monomial,one_mul,Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    simp only [map_prod,map_pow,Finsupp.degree_eq_sum]
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun l _ ↦ pow_nonneg (apply_nonneg ..) _)
      (fun l _ ↦ pow_le_pow_left₀ (apply_nonneg ..) (box i l v) _)
  have size (v : InfinitePlace K) : v (φ A.det) ≤ (m.factorial:ℝ)*U^(∑ j, (c j).val.degree) := by
    rw [RingHom.map_det,Matrix.det_apply]
    apply (v.val.sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin m), ∏ j, U^(c j).val.degree := by
        apply Finset.sum_le_sum
        intro σ _
        rw [v.val.map_units_int_smul,map_prod]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ apply_nonneg ..) (fun j _ ↦ entry v (σ j) j)
      _ = _ := by simp [Fintype.card_perm,Finset.prod_pow_eq_pow_sum]
  rw [absNorm_span_eq_abs_fieldNorm,← InfinitePlace.prod_eq_abs_norm]
  change (∏ v : InfinitePlace K, v (φ A.det)^v.mult) ≤ _
  rw [← InfinitePlace.sum_mult_eq,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (apply_nonneg ..) _)
    (fun v _ ↦ pow_le_pow_left₀ (apply_nonneg ..) (size v) _)

/-- The norm estimate at one nonvanishing integral centre. The exact
degree sum D and the elementary bound D ≤ mt hold for the same minor. -/
theorem translatedEvaluation_minorBound {K : Type} [Field K] [NumberField K] {n m h e : ℕ}
    (dim : m + Fintype.card (AffineTerms n h) = Fintype.card (AffineTerms n (h+e)))
    (g : Poly (Integers K) n) (deg : g.totalDegree ≤ e) (x : Fin m → Vec (Integers K) n)
    (on : ∀ i, eval (x i) g = 0) (nz : monomialIdeal x (h+e) ≠ ⊥)
    (y : Vec (Integers K) n) (ny : eval y g ≠ 0) (U : ℝ)
    (box : ∀ i j (v : InfinitePlace K), v ((x i j-y j : Integers K):K) ≤ U) :
    ∃ D : ℕ, D + n*(h+n).choose (n+1) = n*(h+e+n).choose (n+1) ∧ D ≤ m*(h+e) ∧
      let s := Fintype.card (AffineTerms n h)
      ((Ideal.span {eval y g}).absNorm:ℝ)^s * (monomialIdeal x (h+e)).absNorm ≤
        ((m.factorial:ℝ)*U^D)^Module.finrank ℚ K * (affineCoefficientIdeal g).absNorm^s := by
  let p := affineTranslate y g
  let z (i) := x i + -y
  have unit : p.coeff 0 = eval y g := by
    simpa only [eval_zero,constantCoeff_eq,zero_add] using affineTranslate_eval y 0 g
  have non : p ≠ 0 := by intro eq; simp [eq] at unit; exact ny unit.symm
  have degree : p.totalDegree ≤ e :=
    (totalDegree_aeval_le (D := 1) g (fun i _ ↦ (totalDegree_add ..).trans
      (max_le (TauCeti.totalDegree_X_le _) (by simp)))).trans ((mul_one _).le.trans deg)
  have same := translated_minorIdeal x (-y) (h+e)
  obtain ⟨c,degrees,identity⟩ := affineEvaluation_normIdentity h e dim p degree non z
    (fun i ↦ by simpa [p,z,affineTranslate_eval] using on i) (same ▸ nz)
  let D := ∑ i, (c i).val.degree
  refine ⟨D,degrees,?_,?_⟩
  · exact (Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (mem_jetExponents.mp (c i).property)).trans_eq (by simp)
  · let s := Fintype.card (AffineTerms n h)
    let a := rowMinor (affineEvaluationMatrix z (h+e)) c
    have eq : ((Ideal.span {eval y g}).absNorm:ℝ)^s * (monomialIdeal x (h+e)).absNorm =
        (Ideal.span {a}).absNorm * ((affineCoefficientIdeal g).absNorm:ℝ)^s := by
      dsimp only at identity
      rw [unit,show monomialIdeal z (h+e) = _ from same,translated_coefficientIdeal y g] at identity
      exact_mod_cast identity
    dsimp only
    rw [eq]
    exact mul_le_mul_of_nonneg_right (evaluationMinor_absNorm_le z c U (by
      simpa only [z,Pi.add_apply,Pi.neg_apply,sub_eq_add_neg] using box)) (by positivity)

end DimensionGrowth
