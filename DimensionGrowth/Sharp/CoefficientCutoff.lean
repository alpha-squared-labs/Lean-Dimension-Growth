/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.HigherDegrees
public import DimensionGrowth.Sharp.RetainedFrames
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeTernarySlices
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernarySliceFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfacePlaneCatalogue
import Mathlib.Tactic

/-! A single height-dependent argument for arbitrary geometric cubics and quartics.
The finite list of frames and all archimedean constants precede the equation. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def Claim.sharpRetainedFrames : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (s δ : ℕ), 2 ≤ δ → ∀ ξ : ℝ, 0 < ξ →
    ∃ (maps : Finset (Fin 3 → Vec ℤ (3+s))) (c : ℝ), 0 < c ∧
      ∀ F : Poly K (3+s), geoForm δ F → ∃ A ∈ maps,
        let G := restricted F (fun j i ↦ (A j i : K))
        geoForm δ G ∧ c*coeffHeight F^(1-ξ) ≤ coeffHeight G

theorem Result.sharpRetainedFrames : Claim.sharpRetainedFrames := SharpFrame.retainedIntegralFrames

def sharpCoefficientBound (δ : ℕ) (t : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 1 ≤ d →
    ∃ C > (0:ℝ), ∀ F : Poly K (d+2), geoForm δ F → ∀ B : ℝ, 2 ≤ B →
      B^t ≤ coeffHeight F → CardBound (atHeight (hypersurface F) B) (C*B^d)

def Claim.cubicGeneralCut : Prop := sharpCoefficientBound 3 (81/100)
def Claim.quarticLargeHeight : Prop := ∀ ξ : ℝ, 0 < ξ → sharpCoefficientBound 4 ξ

theorem sharpCoefficientBound_of_margin (δ : ℕ) (hδ : 3 ≤ δ) (t ξ : ℝ)
    (ht : 0 < t) (hx : 0 < ξ) (hx' : ξ ≤ 1)
    (margin : 2*(δ:ℝ)-t*(1-ξ) < δ*((δ:ℝ)^(1/2:ℝ))) : sharpCoefficientBound δ t := by
  intro K _ _ d hd
  obtain ⟨s,rfl⟩ : ∃ s, d = s+1 := ⟨d-1, by omega⟩
  rw [show s+1+2=3+s by omega]
  have degree : 2 ≤ δ := by omega
  obtain ⟨frames,b,hb,select⟩  := Result.sharpRetainedFrames K s δ degree ξ hx
  let lift (A : Fin 3 → Vec ℤ (3+s)) := fun j i ↦ (A j i : K)
  let S := frames.filter (fun A ↦ Function.Injective (ternaryFrameMap (lift A)))
  choose e complete using fun A : S ↦ completeTernaryFrame (lift A.val) (Finset.mem_filter.mp A.property).2
  let _ : Nonempty (Fin (3+s)) := ⟨⟨0,by omega⟩⟩
  choose c one transfer using fun A : S ↦ projectiveBoxInCoordinates (e A)
  let M := 1+∑ A : S,c A
  have nonneg (A : S) : 0≤c A := zero_le_one.trans (one A)
  have mOne : 1≤M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ nonneg i)
  have mPos := zero_lt_one.trans_le mOne
  have cLe (A : S) : c A≤M := (Finset.single_le_sum (f:=c) (fun i _ ↦ nonneg i) (Finset.mem_univ A)).trans
    (le_add_of_nonneg_left zero_le_one)
  let D := (3:ℝ)^finrank ℚ K
  let σ := t*(1-ξ)
  have sn : 0 ≤ σ := mul_nonneg ht.le (sub_nonneg.mpr hx')
  obtain ⟨H,hH,count⟩ := sharpAffineHeight K δ hδ σ (b/M^σ) sn (by positivity) margin
  refine ⟨(D*M)^s*(H*M),by dsimp [D]; positivity,?_⟩
  intro F geo B big large
  have bOne : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bOne
  let T := M*B
  have tBig : 2≤T := big.trans (le_mul_of_one_le_left bp.le mOne)
  have tp := mul_pos mPos bp
  obtain ⟨A,mem,good,high⟩ := select F geo
  let J : S := ⟨A,Finset.mem_filter.mpr ⟨mem,SharpFrame.injectiveOfIntegral F (lift A) good degree⟩⟩
  let L := ternaryFrameMap (lift J.val)
  have sec : geoForm δ (linearPullback L F) := by
    rw [← restricted_eq_linearPullback]; exact good
  have largeTop : b/M^σ * T^σ ≤ coeffHeight (linearPullback L F) := by
    rw [← restricted_eq_linearPullback, Real.mul_rpow mPos.le bp.le, ← mul_assoc,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos mPos σ).ne']
    apply le_trans _ high
    apply mul_le_mul_of_nonneg_left _ hb.le
    dsimp only [σ]
    rw [Real.rpow_mul bp.le]
    exact Real.rpow_le_rpow (by positivity) large (sub_nonneg.mpr hx')
  let P := linearPullback (e J).toLinearMap F
  have cZero : (zeroBox P (c J*B)).ncard ≤ (zeroBox P T).ncard := by
    apply Set.ncard_le_ncard _ (zeroBox_finite _ _ (by linarith))
    intro x hx
    exact ⟨⟨hx.1.1,fun i v ↦ (hx.1.2 i v).trans (mul_le_mul_of_nonneg_right (cLe J) bp.le)⟩,hx.2⟩
  have each (z : Vec K s) (_ : z ∈ integralBox K s T) :
      CardBound (zeroBox (freezeTrailing z P) T) (H*T) := by
    obtain ⟨deg,top⟩ := fixedDegree_parallelSliceTop F geo.1 L sec (e J) (complete J) z
    exact count _ T deg (top ▸ sec) tBig (by rw [show homogeneousComponent δ (freezeTrailing z P) = _ from top]; exact largeTop)
  have cnt := parallelSliceBox_count P (by linarith : 1≤T) (mul_nonneg hH.le tp.le) each
  refine ⟨atHeight_finite _ _, (Nat.cast_le.mpr ((transfer J F geo.1 B bOne).trans cZero)).trans (cnt.2.trans_eq ?_)⟩
  change (D*T)^s*(H*T) = _
  dsimp only [T]
  rw [← mul_assoc D, mul_pow, pow_succ]; ring

theorem Result.cubicGeneralCut : Claim.cubicGeneralCut := by
  apply sharpCoefficientBound_of_margin 3 (by decide) (81/100) (1/1000)
    (by norm_num) (by norm_num) (by norm_num)
  have root : (1732/1000:ℝ) < (3:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.lt_sqrt (show (0:ℝ) ≤ 1732/1000 by norm_num)).mpr (by norm_num)
  push_cast
  linarith

theorem Result.quarticLargeHeight : Claim.quarticLargeHeight := by
  intro ξ pos
  apply sharpCoefficientBound_of_margin 4 (by decide) ξ (1/2) pos (by norm_num) (by norm_num)
  have root : (4:ℝ)^(1/2:ℝ) = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
  push_cast
  rw [root]
  linarith

end DimensionGrowth
