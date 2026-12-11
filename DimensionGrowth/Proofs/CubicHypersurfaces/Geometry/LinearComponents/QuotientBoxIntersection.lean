/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.MvPolynomial.Degrees

/-! A second equation in a linear quotient gives a proper intersection
in the original box, with a constant independent of the quotient map. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem linearPullback_totalDegree_le {k : Type*} [Field k] {n m : ℕ}
    (L : Vec k n →ₗ[k] Vec k m) (P : Poly k m) :
    (linearPullback L P).totalDegree ≤ P.totalDegree := by
  apply (totalDegree_aeval_le (D := 1) P ?_).trans_eq (mul_one _)
  intro i _
  exact (IsHomogeneous.sum _ _ 1 (fun j _ ↦ isHomogeneous_C_mul_X (L.toMatrix' i j) j)).totalDegree_le

/-- Pulling a divisibility back through a linear section recovers the
original divisibility over the algebraic closure, including on special fibres. -/
theorem quotientPullback_not_dvd {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (L : Vec K n →ₗ[K] Vec K m) (onto : Function.Surjective L) {G E : Poly K m}
    (proper : ¬ geometric G ∣ geometric E) :
    ¬ geometric (linearPullback L G) ∣ geometric (linearPullback L E) := by
  obtain ⟨J, sectionEq⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let ι := algebraMap K (Alg K)
  let φ := linearPullback (J.toMatrix'.map ι).mulVecLin
  have retract (P : Poly K m) : φ (geometric (linearPullback L P)) = geometric P := by
    have eq : linearPullback J (linearPullback L P) = P := MvPolynomial.funext fun x ↦ by
      rw [eval_linearPullback,eval_linearPullback,show L (J x) = x from DFunLike.congr_fun sectionEq x]
    exact (linearPullback_baseChange ι J (linearPullback L P)).symm.trans (congrArg geometric eq)
  intro h
  exact proper (by simpa only [retract] using map_dvd φ h)

/-- Both the auxiliary equation from coefficient reconstruction and the
zero-denominator equation can be counted before taking the quotient. -/
theorem quotientIntersectionBox_degree (boxes : Claim.boxesAndGrid) (K : Type) [Field K] [NumberField K] (n d : ℕ) (hd : 3 ≤ d) :
    ∃ C > (0:ℝ), ∀ (m : ℕ) (L : Vec K n →ₗ[K] Vec K m) (F : Poly K n) (G E : Poly K m),
      Function.Surjective L → (∀ x, eval x F = eval (L x) G) → geoForm 3 F →
      E.totalDegree ≤ d → ¬geometric G ∣ geometric E → ∀ R ≥ (1:ℝ),
      CardBound {x ∈ zeroBox F R | eval (L x) E = 0} (C*R^((n:ℝ)-2)) := by
  obtain ⟨C,hC,cut⟩ := intersectionBox_degree_of_grid K n d (by omega) (boxes.2 _ _)
  refine ⟨C,hC,?_⟩
  intro m L F G E onto values geo degree proper R hR
  have eq : F = linearPullback L G := MvPolynomial.funext fun x ↦
    (values x).trans (eval_linearPullback L x G).symm
  have count := cut R hR F (linearPullback L E) geo.2 (geo.1.totalDegree_le.trans hd)
    ((linearPullback_totalDegree_le L E).trans degree) (eq ▸ quotientPullback_not_dvd L onto proper)
  simpa only [eval_linearPullback] using count

theorem quotientIntersectionBox (boxes : Claim.boxesAndGrid) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C > (0:ℝ), ∀ (m : ℕ) (L : Vec K n →ₗ[K] Vec K m) (F : Poly K n) (G E : Poly K m),
      Function.Surjective L → (∀ x, eval x F = eval (L x) G) → geoForm 3 F →
      E.totalDegree ≤ 3 → ¬geometric G ∣ geometric E → ∀ R ≥ (1:ℝ),
      CardBound {x ∈ zeroBox F R | eval (L x) E = 0} (C*R^((n:ℝ)-2)) :=
  quotientIntersectionBox_degree boxes K n 3 le_rfl

end DimensionGrowth
