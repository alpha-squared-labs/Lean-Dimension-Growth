/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.CurveCountingInput
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SurfaceCurveCover
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Analysis.MeanInequalities

/-! BCK's integral-point estimate on the nonlinear components of a proper
cut in the original affine chart. The total degree suffices even for conics. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- Interpolation in the reciprocal degree for the variable-degree
affine and projective curve estimates. -/
theorem curve_degreeFactor {B d r : ℝ} (bp : 0 < B) (hr : 0 < r) (hd : r ≤ d) (a : ℝ) :
    d*B^(a/d) ≤ d+r*B^(a/r) := by
  have dp := hr.trans_le hd
  let t := r/d
  have ht : 0 ≤ t := div_nonneg hr.le dp.le
  have top : t ≤ 1 := (div_le_one dp).mpr hd
  have am := Real.geom_mean_le_arith_mean2_weighted ht (sub_nonneg.mpr top)
    (Real.rpow_nonneg bp.le (a/r)) (zero_le_one : (0:ℝ) ≤ 1) (by ring)
  rw [Real.one_rpow,mul_one,mul_one,← Real.rpow_mul bp.le,show (a/r)*t = a/d by dsimp [t]; field_simp] at am
  calc
    _ ≤ d*(t*B^(a/r)+(1-t)) := mul_le_mul_of_nonneg_left am dp.le
    _ ≤ _ := by dsimp [t]; field_simp; nlinarith

/-- The degree-two endpoint for the affine integral-point bound. -/
theorem affineCurve_degreeFactor {B d : ℝ} (bp : 0 < B) (hd : 2 ≤ d) :
    d*B^(1/d) ≤ d+2*B^(1/2:ℝ) :=
  curve_degreeFactor bp (by norm_num) hd 1

/-- Points on all integral K-components of degree at least two, including
components which split geometrically. A is fixed before the box and the
family of curves. The sum costs the square of the degree budget and a
separately chosen loss for the logarithm. -/
theorem affineNonlinearCurveBudget_exponents (curvesIn : CurveCountingInput) (K : Type) [Field K] [NumberField K]
    (A τ η : ℝ) (hA : 0 < A) (hτ : 0 ≤ τ) (hη : 0 < η) : ∃ C > (0:ℝ), ∀ B ≥ (2:ℝ),
    ∀ (r : ℕ) (I : Fin r → Ideal (Poly K 4)) (δ : Fin r → ℕ),
      (∀ i, IsProjectiveIdeal (I i)) → (∀ i, DimDegree (I i) 1 (δ i)) →
      (∑ i, (δ i:ℝ)) ≤ A*B^(1/2+τ:ℝ) →
      CardBound {x ∈ integralBox K 3 B | ∃ i, 2 ≤ δ i ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)}
        (C*B^(1+2*τ+η)) := by
  classical
  obtain ⟨a,κ,ha,curves⟩ := curvesIn.affine K 3 (by decide)
  obtain ⟨L,hL,logs⟩ := logPower_height_bound κ hη
  let D := a*L*(A+2)
  have pos : 0 < D := by dsimp [D]; positivity
  refine ⟨D*A,mul_pos pos hA,?_⟩
  intro B hB r I δ prime deg budget
  have u : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le u
  let U := B^(1/2+τ:ℝ)
  have pu : 0 < U := Real.rpow_pos_of_pos bp _
  have sqrt_le : B^(1/2:ℝ) ≤ U := Real.rpow_le_rpow_of_exponent_le u (by linarith)
  let S (i : Fin r) := {x ∈ integralBox K 3 B | 2 ≤ δ i ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)}
  have each (i) : CardBound (S i) ((D*U*B^η)*(δ i)) := by
    let d : ℝ := δ i
    have nn : 0 ≤ d := Nat.cast_nonneg _
    by_cases hd : 2 ≤ δ i
    · have hd' : (2:ℝ) ≤ d := by dsimp [d]; exact_mod_cast hd
      have term := affineCurve_degreeFactor bp hd'
      have eachDeg : d ≤ A*U := (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (δ j)) (Finset.mem_univ i)).trans budget
      have factor : d*B^(1/d) ≤ (A+2)*U := by linarith
      let base := {x : Vec K 3 | x ∈ integralBox K 3 B ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)}
      have perCurve : CardBound base (a*d^2*B^(1/d)*(Real.log (3*B))^κ) :=
        curves (I i) (δ i) B (prime i) (deg i) hB hd
      have inside : S i ⊆ base := fun x hx ↦ ⟨hx.1,hx.2.2⟩
      have estimate := CardBound.subset perCurve inside
      refine estimate.weaken (calc
        _ = (a*d)*(d*B^(1/d))*(Real.log (3*B))^κ := by ring
        _ ≤ (a*d)*((A+2)*U)*(L*B^η) := mul_le_mul (mul_le_mul_of_nonneg_left factor (mul_nonneg ha.le nn))
          (logs B hB) (pow_nonneg (Real.log_nonneg (by linarith)) _) (by positivity)
        _ = _ := by dsimp [D,d]; ring)
    · have empty : S i = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ hx ↦ hd hx.2.1)
      rw [empty]; exact ⟨Set.finite_empty,by simp; positivity⟩
  let Z := {x ∈ integralBox K 3 B | ∃ i, 2 ≤ δ i ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)}
  have sub : Z ⊆ ⋃ i, S i := by rintro x ⟨hx,i,hd,mem⟩; exact Set.mem_iUnion.mpr ⟨i,hx,hd,mem⟩
  have finite := Set.finite_iUnion fun i ↦ (each i).1
  refine ⟨finite.subset sub,?_⟩
  calc
    (Z.ncard:ℝ) ≤ ∑ i, ((S i).ncard:ℝ) := by
      exact_mod_cast (Set.ncard_le_ncard sub finite).trans (Set.ncard_iUnion_le_of_fintype S)
    _ ≤ ∑ i, (D*U*B^η)*(δ i) := Finset.sum_le_sum fun i _ ↦ (each i).2
    _ ≤ (D*U*B^η)*(A*U) := by rw [← Finset.mul_sum]; gcongr
    _ = _ := by
      dsimp only [U]
      rw [show 1+2*τ+η = (1/2+τ)+η+(1/2+τ) by ring,Real.rpow_add bp ((1/2+τ)+η),
        Real.rpow_add bp (1/2+τ) η]
      ring

theorem affineNonlinearCurveBudget_of_curves (curvesIn : CurveCountingInput) (K : Type) [Field K] [NumberField K]
    (A η : ℝ) (hA : 0 < A) (hη : 0 < η) : ∃ C > (0:ℝ), ∀ B ≥ (2:ℝ),
    ∀ (r : ℕ) (I : Fin r → Ideal (Poly K 4)) (δ : Fin r → ℕ),
      (∀ i, IsProjectiveIdeal (I i)) → (∀ i, DimDegree (I i) 1 (δ i)) →
      (∑ i, (δ i:ℝ)) ≤ A*B^(1/2+η:ℝ) →
      CardBound {x ∈ integralBox K 3 B | ∃ i, 2 ≤ δ i ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)}
        (C*B^(1+3*η)) := by
  simpa only [show 1+2*η+η = 1+3*η by ring] using
    affineNonlinearCurveBudget_exponents curvesIn K A η η hA hη.le hη

theorem affineNonlinearCurveBudget (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (A η : ℝ) (hA : 0 < A) (hη : 0 < η) : ∃ C > (0:ℝ), ∀ B ≥ (2:ℝ),
    ∀ (r : ℕ) (I : Fin r → Ideal (Poly K 4)) (δ : Fin r → ℕ),
      (∀ i, IsProjectiveIdeal (I i)) → (∀ i, DimDegree (I i) 1 (δ i)) →
      (∑ i, (δ i:ℝ)) ≤ A*B^(1/2+η:ℝ) →
      CardBound {x ∈ integralBox K 3 B | ∃ i, 2 ≤ δ i ∧ Fin.snoc x 1 ∈ zeroLocus K (I i)}
        (C*B^(1+3*η)) :=
  affineNonlinearCurveBudget_of_curves (curveCountingInput_of_published pub) K A η hA hη

end DimensionGrowth
