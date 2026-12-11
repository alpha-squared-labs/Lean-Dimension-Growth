/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.ResidualSystems.SingleLineResidualNormFibre
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroExceptions
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Algebra.MvPolynomial.Funext

/-! Original-coordinate sums of the active anisotropic binary fibres.
Only the number of occupied cosets incurs the Plücker height of the
rational binary direction, including after lifting through a cone quotient. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem RationalAnisotropicBinaryPlane.zeroBox_bound (K : Type) [Field K] [NumberField K]
    (n : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C > (0 : ℝ), ∀ (F : Poly K n) (B : RationalAnisotropicBinaryPlane F) (R : ℝ),
      geoForm 3 F → 2 ≤ R →
      CardBound (zeroBox F R) (C*planeHeight B.direction.range*R^((n:ℝ)-2+η)) := by
  classical
  obtain ⟨P,pos,cut⟩ := cubicHyperplane_zeroBox K n
  obtain ⟨Q,pq,classes⟩ := smallRadical_quotientClasses K n (n-2)
  obtain ⟨A,one,fibres⟩ := RationalAnisotropicBinaryPlane.activeFibre_boxCount K η hη
  have pa : 0 < A := zero_lt_one.trans_le one
  refine ⟨P+Q*A,by positivity,?_⟩
  intro F B R geo two
  have unit : 1 ≤ R := by linarith
  have pr := zero_lt_one.trans_le unit
  let W := B.direction.range
  let H := B.coefficient.ker
  have hd : finrank K H+1 = n := by
    simpa only [finrank_fin_fun] using B.coefficient.finrank_ker_add_one_of_ne_zero B.active
  have dimW : finrank K W=2 := (B.direction.finrank_range_of_inj B.injective).trans (finrank_fin_fun K)
  have cap : 2 ≤ n := by simpa only [dimW,finrank_fin_fun] using (Submodule.finrank_le W)
  let central := {x ∈ zeroBox F R | x ∈ H}
  let outside := {x ∈ zeroBox F R | x ∉ H}
  have centralBound : CardBound central (P*R^((n:ℝ)-2)) := cut F H R geo hd unit
  have indices := (classes W R (by omega) unit).subset
    (Set.image_mono (show outside ⊆ integralBox K n R from fun _ h ↦ h.1.1))
  let fibre (b : W.mkQ '' outside) := {x ∈ outside | W.mkQ x = b.val}
  have each (b : W.mkQ '' outside) : CardBound (fibre b) (A*R^η) := by
    obtain ⟨y,hy,over⟩ := b.property
    apply (fibres B y R two hy.2).subset
    intro x hx
    refine ⟨hx.1.1,?_⟩
    apply (Submodule.Quotient.mk_eq_zero W).mp
    change W.mkQ (x-y) = 0
    rw [map_sub,hx.2,over,sub_self]
  have rest := cardBound_of_set_cover indices outside fibre
    (fun x hx ↦ ⟨⟨W.mkQ x,x,hx,rfl⟩,hx,rfl⟩) (by positivity) each
  have total := (centralBound.union rest).subset (show zeroBox F R ⊆ central ∪ outside from
    fun x hx ↦ by by_cases h : x∈H; exact Or.inl ⟨hx,h⟩; exact Or.inr ⟨hx,h⟩)
  apply total.weaken
  have power : R^(n-2)*R^η = R^((n:ℝ)-2+η) := by
    rw [←Real.rpow_natCast,←Real.rpow_add pr,Nat.cast_sub cap,Nat.cast_ofNat]
  have wh : 1 ≤ planeHeight W := Height.one_le_mulHeight _
  have fixed : P*R^((n:ℝ)-2) ≤ P*planeHeight W*R^((n:ℝ)-2+η) := by
    apply mul_le_mul
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left wh pos.le
    · exact Real.rpow_le_rpow_of_exponent_le unit (by linarith)
    · positivity
    exact mul_nonneg pos.le (Height.mulHeight_pos _).le
  calc
    _ ≤ P*planeHeight W*R^((n:ℝ)-2+η) + Q*planeHeight W*R^(n-2)*(A*R^η) := add_le_add_left fixed _
    _ = _ := by dsimp only [W] at *; linear_combination (Q*planeHeight B.direction.range*A)*power

/-- The projective bound is uniform in the rational plane and cubic,
with just one factor of the Plücker height in the original number field. -/
theorem RationalAnisotropicBinaryPlane.height_bound (K : Type) [Field K] [NumberField K]
    (n : ℕ) [Nonempty (Fin n)] (η : ℝ) (hη : 0 < η) :
    ∃ C > (0 : ℝ), ∀ (F : Poly K n) (B : RationalAnisotropicBinaryPlane F) (R : ℝ),
      geoForm 3 F → 2 ≤ R →
      CardBound (atHeight (hypersurface F) R) (C*planeHeight B.direction.range*R^((n:ℝ)-2+η)) := by
  obtain ⟨c,pc,box⟩ := RationalAnisotropicBinaryPlane.zeroBox_bound K n η hη
  let I := LinearEquiv.refl K (Vec K n)
  obtain ⟨M,unit,project⟩ := projectiveBoxInCoordinates I
  have mp := zero_lt_one.trans_le unit
  refine ⟨c*M^((n:ℝ)-2+η),by positivity,?_⟩
  intro F B R geo big
  have pr : 0 < R := by linarith
  have proj := project F geo.1 R (by linarith)
  rw [show linearPullback I.toLinearMap F = F from MvPolynomial.funext (fun x ↦ eval_linearPullback _ x F)] at proj
  have result := box F B (M*R) geo (big.trans (le_mul_of_one_le_left pr.le unit))
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans (result.2.trans_eq ?_)⟩
  rw [Real.mul_rpow mp.le pr.le]; ring

/-- Dimension growth on the subfamily having an original rational
anisotropic binary direction of subpower height at the counted scale. -/
theorem rationalAnisotropicBinaryPlane_smallHeight (K : Type) [Field K] [NumberField K]
    (n : ℕ) [Nonempty (Fin n)] (ε : ℝ) (pos : 0 < ε) :
    cubicEstimate K n (fun F R ↦ ∃ B : RationalAnisotropicBinaryPlane F, planeHeight B.direction.range ≤ R^(ε/2)) ε := by
  obtain ⟨C,pc,count⟩ := RationalAnisotropicBinaryPlane.height_bound K n (ε/2) (by linarith)
  refine ⟨C,pc,?_⟩
  rintro F geo R two ⟨B,small⟩
  have pr : 0 < R := by linarith
  apply (count F B R geo two).weaken
  calc
    _ ≤ C*R^(ε/2)*R^((n:ℝ)-2+ε/2) := by gcongr
    _ = _ := by rw [mul_assoc,←Real.rpow_add pr]; ring_nf

end DimensionGrowth
