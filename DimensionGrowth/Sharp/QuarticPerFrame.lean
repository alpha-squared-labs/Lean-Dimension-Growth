/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
public import DimensionGrowth.Sharp.QuarticPrice
public import DimensionGrowth.Sharp.QuarticAnyCut
public import DimensionGrowth.Sharp.ConicFamilyCut
import Mathlib.Tactic

/-! The two surface bounds with a common constant and a single error term. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpPlane SharpConic


def Claim.quarticPerFrame : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (η A : ℝ), 0 < η → 0 < A →
    ∃ C > (0:ℝ), ∀ F : Poly K 4, geoForm 4 F → ∀ T ≥ (2:ℝ), ∀ exc : Bool,
      (exc = false → familyBound F (1/2) A) →
      ∃ I : Finset (Submodule K (Vec K 4)), ↑I ⊆ surfaceLines F ∧
        let M := C*T^(3*η)*price T (coeffHeight F) exc
        (I.card:ℝ) ≤ M ∧ CardBound {p ∈ atHeight (hypersurface F) T | ∀ U ∈ I, p ∉ linearPoints U} M

set_option maxHeartbeats 800000 in
theorem Result.quarticPerFrame : Claim.quarticPerFrame := by
  intro K _ _ η A he ha
  obtain ⟨D,hd,cover⟩ := quarticCoverHeight K η he
  obtain ⟨a,pa,regular⟩ := sharpSurfaceFamilyCut K (1/2) A η (by norm_num) ha he
  obtain ⟨b,pb,any⟩ := quarticAnyCut K η he
  let C := 4+a+b
  have c : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C*(8*D^2),by positivity,?_⟩
  intro F geo T ht exc family
  have unit : 1 ≤ T := by linarith
  have tp := zero_lt_one.trans_le unit
  obtain ⟨Z,u,hu,deg,le⟩ := cover F geo T ht
  have uo : (1:ℝ) ≤ u := by exact_mod_cast hu
  let W := (u:ℝ)^2+T^(4/3:ℝ)+T*(u:ℝ)^(if exc then (8/9:ℝ) else 1/2)
  have pw : (u:ℝ) ≤ W := (le_self_pow₀ uo (by decide : 2 ≠ 0)).trans
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  have bounds : ∃ I : Finset (Submodule K (Vec K 4)), ↑I ⊆ surfaceLines F ∧ I.card ≤ u ∧
      CardBound {p ∈ atHeight (hypersurface F) T | ∀ U ∈ I, p ∉ linearPoints U} (C*T^η*W) := by
    unfold W
    cases exc
    · obtain ⟨I,hI,num,bd⟩ := regular 4 F (by decide) geo (family rfl) T ht Z u hu deg
      rw [show (1-1/(4*(1/2)):ℝ) = 1/2 by norm_num,Nat.cast_ofNat] at bd
      simp only [Bool.false_eq_true,↓reduceIte]
      exact ⟨I,hI,num,bd.weaken (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)) (by positivity))⟩
    · obtain ⟨I,hI,num,bd⟩ := any F geo T ht Z u hu deg
      simp only [↓reduceIte]
      exact ⟨I,hI,num,bd.weaken (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)) (by positivity))⟩
  obtain ⟨I,hI,num,cost⟩ := bounds
  have charge : C*T^η*W ≤ C*(8*D^2)*T^(3*η)*price T (coeffHeight F) exc := by
    refine (mul_le_mul_of_nonneg_left (priceBound (h:=coeffHeight F) unit (Height.one_le_mulHeight _) uo hd he le exc)
      (by positivity : 0 ≤ C*T^η)).trans_eq ?_
    rw [show 3*η=η+2*η by ring,Real.rpow_add tp]
    ring
  refine ⟨I,hI,?_,cost.weaken charge⟩
  exact (Nat.cast_le.mpr num).trans ((pw.trans (le_mul_of_one_le_left
    ((zero_le_one.trans uo).trans pw) (one_le_mul_of_one_le_of_one_le c (Real.one_le_rpow unit he.le)))).trans charge)

end DimensionGrowth
