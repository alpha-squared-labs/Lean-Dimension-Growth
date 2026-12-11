/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryOppositeRayCharts
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The exceptional ternary differential rays carry fixed kernel
directions, independently of the scalar and binary displacement. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] (M : SixPolarBinaryModel k)

omit [Fintype k] in
theorem criticalKernel_on_ray (r : Vec k 3) (nr : r≠0) :
    ∃ u : Vec k 3,u≠0 ∧ ∀ (c : k) (h : Vec k 2),c≠0 → ¬Function.Injective (M.criticalMap (c • r) h) →
      (M.criticalMap (c • r) h).ker=k ∙ u := by
  classical
  let J := (jacobian M.ternary.outputs r).mulVecLin
  have balance := J.finrank_range_add_finrank_ker
  change finrank k (jacobian M.ternary.outputs r).mulVecLin.range+finrank k J.ker=_ at balance
  rw [finrank_fin_fun,Matrix.finrank_range_mulVecLin] at balance
  have low := fiveTernary_jacobianRank_lower M.ternary r nr
  have arith (x y : ℕ) (sum : x+y=3) (lo : 2≤x) : y≤1 := by omega
  have dim := arith _ _ balance low
  have sub (c : k) (h : Vec k 2) (nc : c≠0) : (M.criticalMap (c • r) h).ker≤J.ker := by
    have scale : jacobian M.ternary.outputs (c • r)=c • jacobian M.ternary.outputs r := by
      ext i j
      change eval (c • r) (pderiv j (M.ternary.outputs i))=c*eval r (pderiv j (M.ternary.outputs i))
      simpa only [pow_one,smul_eq_mul] using
        (show (pderiv j (M.ternary.outputs i)).IsHomogeneous 1 from (M.ternary.quadratic i).pderiv).eval_smul c r
    intro x hx
    have eq := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
    change jacobian M.ternary.outputs (c • r) *ᵥ x=0 at eq
    rw [scale,Matrix.smul_mulVec,smul_eq_zero] at eq
    exact LinearMap.mem_ker.mpr (eq.resolve_left nc)
  by_cases bot : J.ker=⊥
  · refine ⟨Pi.single 0 1,by simp,fun c h nc bad ↦ ?_⟩
    exact (bad (LinearMap.ker_eq_bot.mp (le_bot_iff.mp (bot ▸ sub c h nc)))).elim
  obtain ⟨u,mem,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
  have span : k ∙ u=J.ker := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
    (by rw [finrank_span_singleton nu];exact dim)
  refine ⟨u,nu,fun c h nc bad ↦ ?_⟩
  rw [span]
  apply Submodule.eq_of_le_of_finrank_le (sub c h nc)
  have pos := Submodule.one_le_finrank_iff.mpr (show (M.criticalMap (c • r) h).ker≠⊥ from
    fun hbot ↦ bad (LinearMap.ker_eq_bot.mp hbot))
  exact dim.trans pos

end DimensionGrowth.SixPolarBinaryModel
