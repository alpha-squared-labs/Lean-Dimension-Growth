/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveDifferenceClasses
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.DimensionGrowthOfShortFreeCubics
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroExceptions
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelCount
public import DimensionGrowth.Sharp.CubicLowerCut
public import DimensionGrowth.Sharp.RadicalHeight
public import DimensionGrowth.Sharp.ShortRange
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Tactic

/-! Exact endpoint. Adapted from PlaneConicFiveKernelCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpKernel


theorem notOne {K : Type} [Field K] {n : ℕ} {F : Poly K n} (cod : singularCodim F 3) : ¬singularCodim F 1 := by
  obtain ⟨i,di,hi⟩ := cod
  rintro ⟨j,dj,hj⟩
  have eq : i=j := by exact_mod_cast di.symm.trans dj
  omega

theorem project (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 10 ≤ n) (A : ℝ) (unit : 1 ≤ A) :
    ∃ M ≥ (1:ℝ), sharp K n (fun F B ↦ singularCodim F 3 ∧ coeffHeight F ≤ B ∧
      shortFree F (M*B) ∧ ∃ D H, SingularKernelFibres F D H 4 ∧ planeHeight D ≤ A*B^(((n:ℝ)-6)/2-2*slack)) := by
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let I := LinearEquiv.refl K (Vec K n)
  obtain ⟨R,hr,transfer⟩ := projectiveBoxInCoordinates I
  obtain ⟨M,hm,c,cp,count⟩ := Result.sharpKernelFibres K n hn A unit
  have rp := zero_lt_one.trans_le hr
  refine ⟨M*R,one_le_mul_of_one_le_of_one_le hm hr,c*R^((n:ℝ)-2),by positivity,?_⟩
  rintro F geo B two ⟨cod,coeff,free,D,H,shape,height⟩
  have bp : 0 < B := by linarith
  have grow : B≤R*B := le_mul_of_one_le_left bp.le hr
  have ten : (10:ℝ) ≤ n := by exact_mod_cast hn
  have cap := height.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow bp.le grow
    (show 0 ≤ ((n:ℝ)-6)/2-2*slack by unfold slack; linarith)) (zero_le_one.trans unit))
  rw [mul_assoc] at free
  have box := count F D H (R*B) geo (notOne cod) (two.trans grow) (coeff.trans grow) free shape cap
  have pts := transfer F geo.1 B (by linarith)
  rw [show linearPullback I.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at pts
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr pts).trans (box.2.trans_eq ?_)⟩
  rw [Real.mul_rpow rp.le bp.le,mul_assoc,add_zero]

end DimensionGrowth.SharpKernel
namespace DimensionGrowth
open SharpKernel SharpHeavy

def Claim.cubicFiveRadical : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n →
    shortRange K n (fun F ↦ singularCodim F 3 ∧ fiveSingleLineRadicalModel (geometric F))

theorem Result.cubicFiveRadical : Claim.cubicFiveRadical := by
  intro K _ _ n hn
  obtain ⟨A,ha,price⟩ := radicalPrice K n hn
  obtain ⟨M,hm,small⟩ := project K n hn A ha
  have high : sharp K n (fun F B ↦ B^(15199/20000:ℝ) ≤ coeffHeight F) := by
    obtain ⟨c,cp,count⟩ := cubicLowerCut K n (by omega)
    refine ⟨c,cp,?_⟩
    intro F geo B hb eq
    rw [add_zero,←Nat.cast_ofNat (n:=2),←Nat.cast_sub (by omega : 2 ≤ n),Real.rpow_natCast]
    exact count F geo B hb eq
  obtain ⟨c,cp,count⟩ := join high small
  refine ⟨M,hm,c,cp,?_⟩
  rintro F geo B two ⟨⟨cod,shape⟩,low,free⟩
  apply count F geo B two
  rcases le_total (B^(15199/20000:ℝ)) (coeffHeight F) with large|ht
  · exact Or.inl large
  have grow := le_mul_of_one_le_left (by linarith : 0 ≤ B) hm
  exact Or.inr ⟨cod,low.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ B)
    (by norm_num : (19/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)),free,
    price F B geo cod shape (by linarith) ht (fun x hx ↦ free x ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans grow⟩)⟩

end DimensionGrowth
