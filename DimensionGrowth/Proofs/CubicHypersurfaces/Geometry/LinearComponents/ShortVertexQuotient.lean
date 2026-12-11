/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexBoxes
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.RectangularCone
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! Summing the original fibres of a short vertex quotient (the short vertex quotient bound). -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem quotientWidth_le_power {m a k : ℕ} {B D H J : ℝ} (w : Vec ℝ m)
    (hB : 2 ≤ B) (hD : 0 ≤ D) (units : ∀ i, 1 ≤ w i) (product : (∏ i, w i) ≤ D * J)
    (height : J ≤ H * B^a) (power : D*H ≤ (2:ℝ)^k) (i : Fin m) :
    w i * B ≤ B^(k+a+1) := by
  classical
  have bp : 0 ≤ B := by linarith
  have other : 1 ≤ ∏ j ∈ Finset.univ.erase i, w j := Finset.one_le_prod₀ fun j _ ↦ units j
  have small : w i ≤ ∏ j, w j := (le_mul_of_one_le_left (zero_le_one.trans (units i)) other).trans_eq
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i))
  have constant : D*H ≤ B^k := power.trans (pow_le_pow_left₀ (by norm_num) hB _)
  calc
    _ ≤ (D*(H*B^a))*B := mul_le_mul_of_nonneg_right
      ((small.trans product).trans (mul_le_mul_of_nonneg_left height hD)) bp
    _ ≤ (B^k*B^a)*B := by rw [← mul_assoc D H]; gcongr
    _ = _ := by rw [pow_succ, pow_add]

/-- The uniform integral estimate on the original box. The product of the
width factors and the inverse fibre height cancel before F is counted. -/
theorem shortVertexIntegralQuotient (rect : Claim.rectangularCone)
    (K : Type) [Field K] [NumberField K] (a m : ℕ) (hm : 3 ≤ m) (Q : Poly K m → Prop)
    (base : withEpsilon K m (fun G _ ↦ ∃ G' : Poly K m, Q G' ∧
      ∃ e : Vec K m ≃ₗ[K] Vec K m, ∀ x, eval x G = eval (e x) G'))
    (A η : ℝ) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (a+m)) (G : Poly K m) (L : Vec K (a+m) →ₗ[K] Vec K m),
      geoForm 3 F → Q G → Function.Surjective L → (∀ x, eval x F = eval (L x) G) →
      ∀ B : ℝ, 2 ≤ B → relMinimum (LinearMap.ker L) a ≤ A*B →
        CardBound (zeroBox F B) (C * B^(((a+m:ℕ):ℝ)-2+η)) := by
  classical
  obtain ⟨D, hD, frames⟩ := shortVertexImageWidths K (a+m) m
  obtain ⟨H, hH, fibres⟩ := shortVertexFibreBounds K (a+m) a A
  obtain ⟨k, choice⟩ := pow_unbounded_of_one_lt (D*H) (by norm_num : (1:ℝ) < 2)
  obtain ⟨c, hc, points⟩ := quotientCone_rectangularCount rect K m hm Q base
    ((k+a+1:ℕ):ℝ) η (by positivity) hη
  have dp := zero_lt_one.trans_le hD
  have hp := zero_lt_one.trans_le hH
  have cp := zero_lt_one.trans_le hc
  refine ⟨c*D*H, by positivity, ?_⟩
  intro F G L geo good onto values B hB short
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  let U := LinearMap.ker L
  have rank := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_fin_fun, finrank_fin_fun] at rank
  have ur : finrank K U = a := by dsimp [U]; omega
  have nr : finrank K (coordinateAnnihilator U) = m := by
    have := coordinateAnnihilator_rank U
    omega
  obtain ⟨P, w, surj, kernel, units, product, maps⟩ := frames U nr
  obtain ⟨height, fibre⟩ := fibres U ur B unit short
  let e := (L.quotKerEquivOfSurjective onto).symm.trans
    ((Submodule.quotEquivOfEq (LinearMap.ker L) (LinearMap.ker P) kernel.symm).trans
      (P.quotKerEquivOfSurjective surj))
  have changeCoord (x) : e (L x) = P x := by simp [e, Submodule.quotEquivOfEq_mk]
  let S := {y : Vec K m | eval y G = 0}
  let T (i : Fin m) := w i * B
  let I := e '' S ∩ rectBox T
  have widths (i) : B ≤ T i ∧ T i ≤ B^((k+a+1:ℕ):ℝ) := by
    refine ⟨le_mul_of_one_le_left bp.le (units i), ?_⟩
    rw [Real.rpow_natCast]
    exact quotientWidth_le_power w hB dp.le units product height choice.le i
  have pts := points G (surjectiveQuotient_geoForm L onto geo values) good e T B hB widths
  have candidates : CardBound I (c * B^η * B^((m:ℝ)-2) * (D*planeHeight U)) := by
    apply pts.weaken
    simp only [T, mul_div_cancel_right₀ _ bp.ne']
    exact mul_le_mul_of_nonneg_left product (by positivity)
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
  have exp : ((a+m:ℕ):ℝ)-2+η = η+((m:ℝ)-2)+(a:ℝ) := by push_cast; ring
  rw [exp, Real.rpow_add bp (η+((m:ℝ)-2)) (a:ℝ), Real.rpow_add bp η ((m:ℝ)-2), Real.rpow_natCast]
  field_simp [jp.ne']

/-- The short-vertex quotient bound for arbitrary vertex rank, including the identity quotient.
Balanced representatives are chosen in the original coordinates. -/
theorem shortVertexQuotient_of_rectangular (rect : Claim.rectangularCone) : Claim.shortVertexQuotient := by
  intro K _ _ a m hm Q A hA base η hη
  have : NeZero (a+m) := ⟨by omega⟩
  let idCoord := LinearEquiv.refl K (Vec K (a+m))
  obtain ⟨M, hM, transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨c, hc, count⟩ := shortVertexIntegralQuotient rect K a m hm Q base A η hη
  let d := ((a+m:ℕ):ℝ)-2+η
  have mp := zero_lt_one.trans_le hM
  refine ⟨c*M^d, mul_pos hc (Real.rpow_pos_of_pos mp _), ?_⟩
  rintro F geo B hB ⟨G,L,good,onto,values,short⟩
  have bp : 0 < B := by linarith
  have enlarge : B ≤ M*B := le_mul_of_one_le_left bp.le hM
  have raw := count F G L geo good onto values (M*B) (hB.trans enlarge)
    (short.trans (mul_le_mul_of_nonneg_left enlarge hA.le))
  have idForm : linearPullback idCoord.toLinearMap F = F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  have pointCount := transfer F geo.1 B (by linarith)
  rw [idForm] at pointCount
  refine ⟨atHeight_finite _ _, (Nat.cast_le.mpr pointCount).trans (raw.2.trans_eq ?_)⟩
  change c*(M*B)^d = c*M^d*B^d
  rw [Real.mul_rpow mp.le bp.le, mul_assoc]

theorem shortVertexQuotient : Claim.shortVertexQuotient :=
  shortVertexQuotient_of_rectangular rectangularCone_of_commonWidths

end DimensionGrowth
