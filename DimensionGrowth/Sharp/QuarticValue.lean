/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.SectionLargeContent
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.IncidenceHeights

public import DimensionGrowth.Sharp.QuarticGrid
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionValueHeight

/-! Quartic version of SectionValueHeight.  -/

@[expose] public noncomputable section
open NumberField MvPolynomial
namespace DimensionGrowth
/-- Four fixed axis tests on the restricted equation. The model is scaled
only once, so projective height cancels the scalar at every frame. -/
theorem quarticValueIdeal_height (K : Type) [Field K] [NumberField K] :
    ∃ A ≥ (1:ℝ), ∀ {n : ℕ} (F : Poly K n), F.IsHomogeneous 4 → ∀ (s : Kˣ)
      (Q : Poly (𝓞 K) n), MvPolynomial.map (algebraMap (𝓞 K) K) Q = (s:K) • F →
      ∀ z : Fin 4 → Vec (𝓞 K) n, eval (z 0) Q ≠ 0 →
        ((Ideal.span {eval (z 0) Q}).absNorm:ℝ) ≤ A *
          coeffHeight (restricted F (fun i j ↦ (z i j:K))) * (sectionValueIdeal Q z).absNorm := by
  classical
  let axis (i : Fin 4) : Vec K 4 := Pi.single i 1
  obtain ⟨A, hA, tests⟩ := fixedPolynomialTests_height axis 4
  refine ⟨A, hA, ?_⟩
  intro n F hom s Q model z first
  let r := algebraMap (𝓞 K) K
  let a (i) := eval (z i) Q
  let f (j : Fin n) := linForm (fun i ↦ r (z i j))
  let G := restricted F (fun i j ↦ r (z i j))
  have ghom : G.IsHomogeneous 4 := by
    have linear (j) : (f j).IsHomogeneous 1 :=
      (homogeneousSubmodule _ K 1).sum_mem fun i _ ↦ (isHomogeneous_X K i).C_mul _
    change (aeval f F).IsHomogeneous 4
    simpa only [one_mul, mul_one] using hom.aeval f linear
  have value (i) : eval (axis i) G = eval (r ∘ z i) F := by
    change aeval (R := K) (axis i) (aeval f F) = _
    rw [comp_aeval_apply]
    have coord : (fun j ↦ aeval (R := K) (axis i) (f j)) = r ∘ z i := by
      funext j
      simp [f, linForm, axis, Pi.single_apply, mul_ite]
    rw [coord, aeval_eq_eval]
  have tuple : (fun i ↦ (a i:K)) = (s:K) • (fun i ↦ eval (axis i) G) := by
    funext i
    change r (eval (z i) Q) = (s:K)*eval (axis i) G
    rw [MvPolynomial.map_eval, model, smul_eq_C_mul, map_mul, eval_C, value]
  have upper : Height.mulHeight (fun i ↦ (a i:K)) ≤ A*coeffHeight G := by
    rw [tuple, Height.mulHeight_smul_eq_mulHeight _ s.ne_zero]
    exact tests G ghom.totalDegree_le
  have na : a ≠ 0 := fun h ↦ first (congrFun h 0)
  calc
    _ = ∏ v : InfinitePlace K, (v (a 0:K))^v.mult := by
      rw [InfinitePlace.prod_eq_abs_norm, absNorm_span_eq_abs_fieldNorm]
    _ ≤ ∏ v : InfinitePlace K, (⨆ i, v (a i:K))^v.mult := Finset.prod_le_prod₀
      (fun v _ ↦ pow_nonneg (apply_nonneg ..) _)
      (fun v _ ↦ pow_le_pow_left₀ (apply_nonneg ..) (Finite.le_ciSup (fun i ↦ v (a i:K)) 0) _)
    _ = Height.mulHeight (fun i ↦ (a i:K))*(sectionValueIdeal Q z).absNorm := (integralTupleHeight a na).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right upper (Nat.cast_nonneg _)

end DimensionGrowth
