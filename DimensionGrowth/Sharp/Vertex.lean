/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.Cone
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexBoxes
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic

/-! A short kernel can be removed with no loss in either height or exponent.
Adapted from ShortVertexQuotient. The constants now precede the choice of
quotient and there is no upper bound on the individual quotient widths. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem sharpIntegralVertex (K : Type) [Field K] [NumberField K]
    (a m δ : ℕ) (hm : 3 ≤ m) (hd : 3 ≤ δ)
    (base : 4 ≤ m → sharpHypersurfaceAt K (m-2) δ) (A : ℝ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (a+m)) (G : Poly K m) (L : Vec K (a+m) →ₗ[K] Vec K m),
      geoForm δ F → Function.Surjective L → (∀ x, eval x F = eval (L x) G) →
      ∀ B : ℝ, 1 ≤ B → relMinimum (LinearMap.ker L) a ≤ A*B →
        CardBound (zeroBox F B) (C * B^(a+m-2)) := by
  classical
  obtain ⟨D, hD, frames⟩ := shortVertexImageWidths K (a+m) m
  obtain ⟨H, hH, fibres⟩ := shortVertexFibreBounds K (a+m) a A
  obtain ⟨q,hq,common⟩ := sharpConeSquares K m δ hm hd base
  obtain ⟨c,cp,points⟩ := sharpRectangleFactors K m hm q hq
  have dp := zero_lt_one.trans_le hD
  have hp := zero_lt_one.trans_le hH
  refine ⟨c*D*H, by positivity, ?_⟩
  intro F G L geo onto values B unit short
  have bp := zero_lt_one.trans_le unit
  let U := LinearMap.ker L
  have rank := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_fin_fun, finrank_fin_fun] at rank
  have ur : finrank K U = a := by dsimp [U]; omega
  have nr : finrank K (coordinateAnnihilator U) = m := by
    have := coordinateAnnihilator_rank U
    omega
  obtain ⟨P, w, surj, kernel, units, product, maps⟩ := frames U nr
  obtain ⟨_, fibre⟩ := fibres U ur B unit short
  let e := (L.quotKerEquivOfSurjective onto).symm.trans
    ((Submodule.quotEquivOfEq (LinearMap.ker L) (LinearMap.ker P) kernel.symm).trans
      (P.quotKerEquivOfSurjective surj))
  have changeCoord (x) : e (L x) = P x := by simp [e, Submodule.quotEquivOfEq_mk]
  let S := {y : Vec K m | eval y G = 0}
  let T (i : Fin m) := w i * B
  let I := e '' S ∩ rectBox T
  have pts := points S (common G (surjectiveQuotient_geoForm L onto geo values)) e w B unit units
  have candidates : CardBound I (c * B^(m-2) * (D*planeHeight U)) :=
    pts.weaken (mul_le_mul_of_nonneg_left product (by positivity))
  let lift (y : Vec K m) := (surj y).choose
  have preimage (y : Vec K m) : P (lift y) = y := (surj y).choose_spec
  let sectionPts (y : I) := translateSet U (lift y.val) ∩ integralBox K (a+m) B
  have cover (x : Vec K (a+m)) (hx : x ∈ zeroBox F B) : ∃ y : I, x ∈ sectionPts y := by
    have inside : P x ∈ I := ⟨⟨L x, (values x).symm.trans hx.2, changeCoord x⟩, maps B unit hx.1⟩
    refine ⟨⟨P x,inside⟩, ?_, hx.1⟩
    change x-lift (P x) ∈ U
    rw [← kernel, LinearMap.mem_ker, map_sub, preimage, sub_self]
  have jp : 0 < planeHeight U := Height.mulHeight_pos _
  have bound := cardBound_of_set_cover candidates (zeroBox F B) sectionPts cover
    (by positivity : 0 ≤ H*B^a/planeHeight U) (fun y ↦ fibre (lift y.val))
  refine bound.weaken (le_of_eq ?_)
  rw [show a+m-2 = a+(m-2) by omega, pow_add]
  field_simp

def Claim.sharpVertex : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (a m δ : ℕ), 3 ≤ m → 3 ≤ δ →
    (4 ≤ m → sharpHypersurfaceAt K (m-2) δ) → ∀ A > (0:ℝ),
    ∃ C > (0:ℝ), ∀ (F : Poly K (a+m)) (G : Poly K m) (L : Vec K (a+m) →ₗ[K] Vec K m),
      geoForm δ F → Function.Surjective L → (∀ x, eval x F = eval (L x) G) →
      ∀ B : ℝ, 2 ≤ B → relMinimum (LinearMap.ker L) a ≤ A*B →
        CardBound (atHeight (hypersurface F) B) (C * B^(a+m-2))

theorem Result.sharpVertex : Claim.sharpVertex := by
  intro K _ _ a m δ hm hd base A hA
  have : NeZero (a+m) := ⟨by omega⟩
  let idCoord := LinearEquiv.refl K (Vec K (a+m))
  obtain ⟨M, hM, transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨c, hc, count⟩ := sharpIntegralVertex K a m δ hm hd base A
  let d := a+m-2
  have mp := zero_lt_one.trans_le hM
  refine ⟨c*M^d, by positivity, ?_⟩
  intro F G L geo onto values B hB short
  have bp : 0 < B := by linarith
  have enlarge : B ≤ M*B := le_mul_of_one_le_left bp.le hM
  have raw := count F G L geo onto values (M*B) (by linarith)
    (short.trans (mul_le_mul_of_nonneg_left enlarge hA.le))
  have idForm : linearPullback idCoord.toLinearMap F = F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  have pointCount := transfer F geo.1 B (by linarith)
  rw [idForm] at pointCount
  refine ⟨atHeight_finite _ _, (Nat.cast_le.mpr pointCount).trans (raw.2.trans_eq ?_)⟩
  change c*(M*B)^d = c*M^d*B^d
  rw [mul_pow, mul_assoc]

end DimensionGrowth
