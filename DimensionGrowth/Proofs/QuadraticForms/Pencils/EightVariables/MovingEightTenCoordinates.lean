/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightHeightRange
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightHessianBlock
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.FullHessianWidthCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import Mathlib.Algebra.MvPolynomial.Funext

/-! Number-field reduction for the moving eight-variable pencil with its
rank-eight Hessian, including the coefficient endpoints in the original height. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- The geometric rank-eight witness lifts through the original number-field quotient. -/
theorem movingEight_originalHessian {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (geo : geoForm 3 F) (eff : effective F = 8) (model : movingEight (geometric F)) :
    ∃ x, 8 ≤ (hessian (geometric F) x).rank := by
  obtain ⟨G,⟨_,moving⟩,L,onto,values⟩ := (movingEight_effectivePresentation F).mp ⟨eff,model⟩
  have hom : (geometric G).IsHomogeneous 3 := (surjectiveQuotient_geoForm L onto geo values).1.map _
  obtain ⟨v,hv⟩ := movingEight_fullHessian hom moving
  let Q := (L.toMatrix'.map (algebraMap K (Alg K))).mulVecLin
  have sur : Function.Surjective Q := geometricQuotient_surjective L onto
  obtain ⟨x,rfl⟩ := sur v
  have eq : F = linearPullback L G := MvPolynomial.funext fun y ↦ (values y).trans (eval_linearPullback ..).symm
  refine ⟨x,?_⟩
  rw [show geometric F = linearPullback Q (geometric G) from eq ▸ linearPullback_baseChange _ L G,
    cubicHessian_rank_surjectivePullback Q sur hom]
  exact hv

theorem movingEight_shortFree_rankRange (K : Type) [Field K] [NumberField K] (n : ℕ)
    (lo : 10 ≤ n) (hi : n ≤ 11) :
    ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ effective F = 8 ∧ movingEight (geometric F) ∧
      coeffHeight F ≤ B^(((n-8:ℕ):ℝ)/(7/2)) ∧ shortFree F (M*B)) := by
  obtain ⟨M,one,count⟩ := eightEffective_fullHessian_shortFree_atHeight K n lo hi
  refine ⟨M,one,count.monoFamily ?_⟩
  rintro F B geo ⟨eff,moving,low,free⟩
  exact ⟨eff,movingEight_originalHessian geo eff moving,low,free⟩

/-- In eleven original coordinates the moving pencil satisfies the projective
estimate at every height with no short vertex. The constant of the estimate
is uniform in the cubic. -/
theorem movingEight_elevenShortFree (K : Type) [Field K] [NumberField K] :
    ∃ M ≥ (1:ℝ), withEpsilon K 11 (fun F B ↦ effective F = 8 ∧
      movingEight (geometric F) ∧ shortFree F (M*B)) := by
  obtain ⟨M,one,small⟩ := movingEight_shortFree_rankRange K 11 (by decide) (by decide)
  refine ⟨M,one,?_⟩
  intro ε pos
  obtain ⟨C,hC,count⟩ := (small.union (strongCoefficientCutoff_proved K 11)) ε pos
  refine ⟨C,hC,?_⟩
  rintro F geo B big ⟨eff,moving,free⟩
  apply count F geo B big
  by_cases high : B^(19/25:ℝ) ≤ coeffHeight F
  · exact Or.inr ⟨by decide,high⟩
  · exact Or.inl ⟨eff,moving,(le_of_not_ge high).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)),free⟩

/-- The listed premises reduce the moving-pencil count to ten original coordinates with no short
vertex directions and `B^(4/7) < H(F) < B^(19/25)`. -/
theorem movingEight_of_tenIntermediate (six : Claim.cubicSixfolds) (seven : Claim.cubicSevenfolds)
    (strong : Claim.strongCoefficientCutoff) (ind : Claim.fixedFamilyInduction)
    (ten : ∀ (K : Type) [Field K] [NumberField K],
      ∃ M ≥ (1:ℝ), withEpsilon K 10 (fun F B ↦ effective F = 8 ∧ movingEight (geometric F) ∧
        B^(4/7:ℝ) < coeffHeight F ∧ coeffHeight F < B^(19/25:ℝ) ∧ shortFree F (M*B))) :
    Claim.movingEightModel := by
  apply movingEight_of_intermediateHeights six seven strong ind
  intro K _ _ n lo hi
  obtain ⟨D,hD,bound⟩ := movingEight_shortFree_rankRange K n lo hi
  rcases (show n = 10 ∨ n = 11 by omega) with rfl | rfl
  · obtain ⟨M,hM,mid⟩ := ten K
    refine ⟨max D M,hD.trans (le_max_left ..),?_⟩
    intro ε pos
    obtain ⟨C,hC,estimate⟩ := (bound.union mid) ε pos
    refine ⟨C,hC,?_⟩
    rintro F geo B big ⟨eff,moving,_,low,free⟩
    apply estimate F geo B big
    by_cases small : coeffHeight F ≤ B^(4/7:ℝ)
    · exact Or.inl ⟨eff,moving,by convert small using 2; norm_num,fun x hx ↦ free x
        ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right (le_max_left D M) (by linarith))⟩⟩
    · exact Or.inr ⟨eff,moving,lt_of_not_ge small,low,fun x hx ↦ free x
        ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right (le_max_right D M) (by linarith))⟩⟩
  · obtain ⟨M,one,eleven⟩ := movingEight_elevenShortFree K
    exact ⟨M,one,eleven.monoFamily fun _ _ _ h ↦ ⟨h.1,h.2.1,h.2.2.2.2⟩⟩

end DimensionGrowth
