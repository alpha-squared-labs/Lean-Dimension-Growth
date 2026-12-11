/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionHigherCurves
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import Mathlib.Algebra.MvPolynomial.Funext

/-! The evaluation-minors reduction at the beginning of the short-section counts for cubic
fivefolds and sixfolds applies to the original projective height ball, including nonprincipal
coordinate ideals. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

/-- Before choosing a geometrically integral cubic in n = m+1 variables,
fix an exponent E. Either its projective coefficient height is at most B^E
or the whole original projective point set already costs O(B^(n-2)). -/
theorem projectiveCubic_coefficientCases (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ E C : ℝ, 1 ≤ E ∧ 0 < C ∧ ∀ (F : Poly K (m+1)) (B : ℝ), geoForm 3 F → 2 ≤ B →
      coeffHeight F ≤ B^E ∨ CardBound (atHeight (hypersurface F) B) (C*B^((m+1-2):ℝ)) := by
  let idCoord := LinearEquiv.refl K (Vec K (m+1))
  obtain ⟨M,hM,transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨c,model⟩ := cubicCoefficient_reconstruction K (m+1)
  let t := 3*((m+1+2).choose 3-1)
  let c₀ := max 1 c
  let d := (m+1-2:ℝ)
  have hc : 1 ≤ c₀ := le_max_left ..
  obtain ⟨E,hE,absorb⟩ := constant_times_power_bound (c₀*M^t) t
  refine ⟨E,c₀*M^d,hE,by positivity,?_⟩
  intro F B hf hB
  have unit : 1 ≤ B := by linarith
  have pb := zero_lt_one.trans_le unit
  have hMB := one_le_mul_of_one_le_of_one_le hM unit
  rcases model (M*B) hMB F hf with box | ⟨a,na,coeff⟩
  · right
    have idF : linearPullback idCoord.toLinearMap F = F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
    have count := transfer F hf.1 B unit
    rw [idF] at count
    refine ⟨atHeight_finite _ _, (Nat.cast_le.mpr count).trans (box.2.trans ?_)⟩
    change c*(M*B)^(((m+1:ℕ):ℝ)-2) ≤ c₀*M^d*B^d
    rw [Nat.cast_add,Nat.cast_one,Real.mul_rpow (zero_le_one.trans hM) pb.le]
    exact (mul_le_mul_of_nonneg_right (le_max_right 1 c) (by positivity)).trans_eq (mul_assoc ..).symm
  · left
    have bound : c*(M*B)^t ≤ B^E := calc
      _ ≤ c₀*(M*B)^t := mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (zero_le_one.trans hMB) _)
      _ = (c₀*M^t)*B^(t:ℝ) := by rw [mul_pow,Real.rpow_natCast]; ring
      _ ≤ _ := absorb B hB
    have size := height_of_integralWidth (fun p : (a • F).support ↦ (a • F).coeff p.val)
      (Real.one_le_rpow unit (zero_le_one.trans hE)) (fun p ↦
        ⟨(coeff p.val p.property).1, fun v ↦ ((coeff p.val p.property).2 v).trans bound⟩)
    have eq : coeffHeight (a • F) = coeffHeight F := Finsupp.mulHeight_smul F.coeff na
    exact eq.symm.le.trans size

/-- A uniform estimate on any specified subset of a cubic passes from the
polynomial coefficient range to arbitrary projective coefficient height.
The requested bound on the section height is kept at its original cutoff. -/
theorem projectiveCubic_count_of_boundedCoefficients (K : Type) [Field K] [NumberField K] (m : ℕ)
    {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε)
    (S : Poly K (m+1) → ℝ → Set (Point K (m+1))) (subset : ∀ F R, S F R ⊆ hypersurface F)
    (bounded : ∀ A' : ℝ, 1 ≤ A' → ∃ c > (0:ℝ), ∀ (F : Poly K (m+1)) (B R : ℝ),
      geoForm 3 F → 2 ≤ B → coeffHeight F ≤ B^A' → 1 ≤ R → R ≤ A'*B^((m+1-4:ℝ)/m) →
      CardBound (atHeight (S F R) B) (c*B^((m+1-2:ℝ)+ε))) :
    ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)) (B R : ℝ), geoForm 3 F → 2 ≤ B → 1 ≤ R →
      R ≤ A*B^((m+1-4:ℝ)/m) → CardBound (atHeight (S F R) B) (C*B^((m+1-2:ℝ)+ε)) := by
  obtain ⟨E,c,_,hc,cases⟩ := projectiveCubic_coefficientCases K m
  let A' := max E A
  obtain ⟨g,_,low⟩ := bounded A' (hA.trans (le_max_right ..))
  refine ⟨max c g,hc.trans_le (le_max_left ..),?_⟩
  intro F B R hf hB hR bound
  have unit : 1 ≤ B := by linarith
  have pb := zero_lt_one.trans_le unit
  rcases cases F B hf hB with height | all
  · exact (low F B R hf hB (height.trans (Real.rpow_le_rpow_of_exponent_le unit (le_max_left ..)))
      hR (bound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg pb.le _)))).weaken
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg pb.le _))
  · apply CardBound.weaken (b := max c g * B^((m+1-2:ℝ)+ε)) (a := c*B^((m+1-2):ℝ))
    · exact all.subset (fun _ hx ↦ ⟨subset F R hx.1,hx.2⟩)
    exact
      (mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_le unit (by linarith))
        (Real.rpow_nonneg pb.le _) (hc.trans_le (le_max_left ..)).le)

/-- In the off-line and off-conic count, the cutoff constant A is fixed
independently of the equation, even at arbitrarily large coefficient height. -/
theorem shortSection_offLowCurves_allCoefficients (pub : Claim.publishedCounting) (aux : Claim.surfaceAndConicCovers)
    (K : Type) [Field K] [NumberField K] (m : ℕ) (dims : m+1 = 7 ∨ m+1 = 8 ∨ m+1 = 9)
    {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) : ∃ C > (0:ℝ), ∀ (F : Poly K (m+1)) (B R : ℝ),
      geoForm 3 F → 2 ≤ B → 1 ≤ R → R ≤ A*B^((m+1-4:ℝ)/m) →
      CardBound (atHeight {x ∈ hypersurface F | ∃ U ∈ properSectionsAtMost F R,
        x ∈ linearPoints U ∧ ¬onSectionLineOrConic F U x} B) (C*B^((m+1-2:ℝ)+ε)) := by
  apply projectiveCubic_count_of_boundedCoefficients K m hA hε
    (fun F R ↦ {x ∈ hypersurface F | ∃ U ∈ properSectionsAtMost F R,
      x ∈ linearPoints U ∧ ¬onSectionLineOrConic F U x}) (fun _ _ _ h ↦ h.1)
  intro A' hA'
  obtain ⟨C,hC,count⟩ := shortSection_pointsOffLinesAndConics pub aux K m dims hA' hε
  exact ⟨C,hC,fun F B R hf ↦ count F B R hf.1 hf.irreducible.ne_zero⟩

end DimensionGrowth
