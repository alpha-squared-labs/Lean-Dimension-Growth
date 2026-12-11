/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCoordinateFibreCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.TransverseFlagWidths
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.HyperplaneMinima
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! Clearing the entries of a rational section and the scalar 1
simultaneously measures its cost in relative height, including the
finite places. No integrality of the original projection is needed. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
namespace SegreFibreSection
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {F : Poly K n}

@[expose] def sectionHeight (D : SegreFibreSection F) : ℝ :=
  Height.mulHeight (Sum.elim (fun _ : Unit ↦ (1:K)) (fun p : Fin n × Fin n ↦ D.sectionMap.toMatrix' p.1 p.2))

theorem integralWidth_of_sectionHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C≥(1:ℝ),∀ {F : Poly K n} (D : SegreFibreSection F),∃ a : Kˣ,∀ B≥(1:ℝ),
      ∀ x∈integralBox K n B,∀ y∈integralBox K n B,
      (a:K) • (x-y+D.sectionMap x)∈integralBox K n (C*D.sectionHeight*B) := by
  obtain ⟨c,one,balance⟩ := balancedIntegralEntries K
  let R := (2:ℝ)^finrank ℚ K
  let E := max R ((n:ℝ)^finrank ℚ K)
  have ro : 1≤R := one_le_pow₀ (by norm_num)
  have eo : 1≤E := ro.trans (le_max_left ..)
  refine ⟨R*(E*c),one_le_mul_of_one_le_of_one_le ro (one_le_mul_of_one_le_of_one_le eo one),?_⟩
  intro F D
  let z := Sum.elim (fun _ : Unit ↦ (1:K)) (fun p : Fin n × Fin n ↦ D.sectionMap.toMatrix' p.1 p.2)
  obtain ⟨a,fit⟩ := balance _ z
  let H := c*D.sectionHeight
  have hp : 0≤H := mul_nonneg (zero_le_one.trans one) (Height.mulHeight_pos _).le
  have scalar : integralWidth (a:K) H := by
    simpa only [H,sectionHeight,z,Sum.elim_inl,mul_one] using fit (.inl ())
  have row (i j) : integralWidth ((a:K)*D.sectionMap.toMatrix' i j) H := fit (.inr (i,j))
  refine ⟨a,?_⟩
  intro B big x hx y hy
  have bp := zero_le_one.trans big
  have diff := integralDifference_mem bp hx hy
  let W := E*H*B
  have wp : 0≤W := mul_nonneg (mul_nonneg (zero_le_one.trans eo) hp) bp
  have lhs (i) : integralWidth ((a:K)*(x-y) i) W := by
    refine ⟨scalar.1.mul (diff.1 i),fun v ↦ ?_⟩
    rw [map_mul,mul_pow]
    calc
      _ ≤ H*(R*B) := mul_le_mul (scalar.2 v) (diff.2 i v) (by positivity) hp
      _ ≤ W := by dsimp [W]; rw [←mul_assoc,mul_comm H R]; gcongr; exact le_max_left .. 
  have rhs (i) : integralWidth ((a:K)*D.sectionMap x i) W := by
    let m (j) := (a:K)*D.sectionMap.toMatrix' i j
    have estimate := integralDot_width hp bp (show m∈integralBox K n H from
      ⟨fun j ↦ (row i j).1,fun j ↦ (row i j).2⟩) hx
    have eq : m ⬝ᵥ x=(a:K)*D.sectionMap x i := by
      rw [←D.sectionMap.toMatrix'_mulVec x]
      simp [m,mulVec,dotProduct,Finset.mul_sum,mul_assoc]
    rw [eq] at estimate
    exact ⟨estimate.1,fun v ↦ (estimate.2 v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) hp) bp)⟩
  have coord (i) := integralWidth_add_same wp (lhs i) (rhs i)
  have eq (i) : ((a:K) • (x-y+D.sectionMap x)) i=(a:K)*(x-y) i+(a:K)*D.sectionMap x i := mul_add ..
  have inside : (a:K) • (x-y+D.sectionMap x)∈integralBox K n (R*W) :=
    ⟨fun i ↦ eq i ▸ (coord i).1,fun i ↦ eq i ▸ (coord i).2⟩
  simpa only [W,H,mul_assoc] using inside

end SegreFibreSection

/-- The original projective count for a ground-field section of height H
is at most a uniform constant times (HB)^(n-2), at every original
coefficient height and for every four-variable residual. -/
theorem segreFibreSection_heightCount (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 4≤n)
    (det : sharp K n (fun F _ ↦ determinantSection (geometric F) 1)) :
    ∃ C>(0:ℝ),∀ (F : Poly K n) (D : SegreFibreSection F) (B : ℝ),geoForm 3 F → 2≤B →
      CardBound (atHeight (hypersurface F) B) (C*(D.sectionHeight*B)^((n:ℝ)-2)) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨c,cp,count⟩ := det
  let u := (n:ℝ)-2
  have hu : 2≤u := by
    have four : (4:ℝ)≤n := by exact_mod_cast hn
    dsimp [u]; linarith
  obtain ⟨d,dp,cone⟩ := sharpConeBox_of_projectiveCount K n u c hu cp
  obtain ⟨t,oneT,dilate⟩ := SegreFibreSection.integralWidth_of_sectionHeight K n
  let idCoord := LinearEquiv.refl K (Vec K n)
  obtain ⟨m,mo,transfer⟩ := projectiveBoxInCoordinates idCoord
  have tm := one_le_mul_of_one_le_of_one_le oneT mo
  refine ⟨d*(t*m)^u,mul_pos dp (Real.rpow_pos_of_pos (zero_lt_one.trans_le tm) _),?_⟩
  intro F D B geo two
  have big : 1≤B := by linarith
  have h := one_le_mul_of_one_le_of_one_le mo big
  have height : 1≤D.sectionHeight := Height.one_le_mulHeight _
  let W := t*D.sectionHeight*(m*B)
  have wOne : 1≤W := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le oneT height) h
  obtain ⟨a,fit⟩ := dilate D
  have cube := D.pure_geoForm geo.1
  have compare := D.zeroBox_le_pure_of_scaledTranslations wOne a (fun z hz ↦ by rw [cube.1.eval_smul,hz,mul_zero]) (fit (m*B) h)
  have original := transfer F geo.1 B big
  rw [show linearPullback idCoord.toLinearMap F=F from MvPolynomial.funext (fun x ↦ eval_linearPullback _ x F)] at original
  have each (T : ℝ) (twoT : 2≤T) : CardBound (atHeight (hypersurface D.pure) T) (c*T^u) := by
    simpa only [u,add_zero] using count D.pure cube T twoT (trilinearFour_determinantSection D.pure_model)
  have lim := cone D.pure 3 cube.1 each W wOne
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr (original.trans compare)).trans (lim.2.trans_eq ?_)⟩
  rw [show W=(t*m)*(D.sectionHeight*B) by dsimp [W]; ring,Real.mul_rpow (zero_le_one.trans tm)
    (mul_nonneg (zero_le_one.trans height) (zero_le_one.trans big)),mul_assoc]

end DimensionGrowth
