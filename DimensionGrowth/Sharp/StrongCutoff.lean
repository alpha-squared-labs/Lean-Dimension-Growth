/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernarySliceFrames
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
public import DimensionGrowth.Statements.Cubics
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.CoarseCutoffSlices
public import DimensionGrowth.Sharp.StrongAffine
public import DimensionGrowth.Sharp.Nonnormal

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.StrongCoefficientReduction
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.FiniteFieldPlaneCurveCount
import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.LocalSmithGain
import DimensionGrowth.Proofs.Arithmetic.Divisibility.MinorProductUpper
import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates
import DimensionGrowth.Proofs.Arithmetic.Divisibility.PrimeToSpecifiedMinors
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedTernary
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.RuledCubicSurface

import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.AuxiliaryCovers
import Mathlib.Tactic

/-! Exact endpoint. Adapted from CoarseCutoffSlices. -/
@[expose] public noncomputable section
open Filter NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth


def Claim.cubicRetainedSlice : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∀ c > (0:ℝ),
    ∃ H > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), 2 ≤ B → f.totalDegree = 3 → smoothTop f →
      c*B^((19/25:ℝ)*(1-1/10000)) ≤ coeffHeight (homogeneousComponent 3 f) →
      CardBound (zeroBox f B) (H*B)

theorem Result.cubicRetainedSlice : Claim.cubicRetainedSlice := by
  intro K _ _
  have other : Claim.otherPrimesGain :=
    ⟨weightedMinorProductUpper,primeToSpecifiedMinorLower numberFieldPrimeEstimates publishedCover.2⟩
  exact SharpCut.affineSlice curveCountingInput_proved numberFieldPrimeEstimates other localSmithGain
    surfaceAndConicCovers ruledSurfaceGeometry K (ordinaryLowCurveEstimate_proved other localSmithGain K)

namespace SharpCut
theorem projectiveNormal
    (restriction : Claim.retainedTernaryRestriction)
    (K : Type) [Field K] [NumberField K] (n : ℕ) {ν μ : ℝ} (hν : 0 < ν) (νμ : ν < μ)
    (affine : ∀ (c : ℝ), 0 < c → ∃ D > (0 : ℝ),
        ∀ (f : Poly K 3) (T : ℝ), 2 ≤ T → f.totalDegree = 3 → smoothTop f →
          c*T^ν ≤ coeffHeight (homogeneousComponent 3 f) →
          CardBound (zeroBox f T) (D*T^(1+(0:ℝ)))) :
    ∃ C > (0:ℝ), ∀ F : Poly K n, geoForm 3 F → ∀ B ≥ (2:ℝ),
      (4 ≤ n ∧ ¬singularCodim F 1 ∧ B^μ ≤ coeffHeight F) →
      CardBound (atHeight (hypersurface F) B) (C*B^((n:ℝ)-2+0)) := by
  classical
  let ε : ℝ := 0
  by_cases hn : 4 ≤ n
  swap
  · exact ⟨1, one_pos, fun _ _ _ _ h ↦ (hn h.1).elim⟩
  obtain ⟨s,rfl⟩ : ∃ s, n = 3+s := ⟨n-3,by omega⟩
  have μpos := hν.trans νμ
  let ξ := 1-ν/μ
  have hξ : 0 < ξ := sub_pos.mpr ((div_lt_one μpos).mpr νμ)
  have exponent : 1-ξ = ν/μ := by dsimp [ξ]; ring
  have nonneg : 0 ≤ 1-ξ := exponent ▸ div_nonneg hν.le μpos.le
  obtain ⟨frames,c,hc,select⟩ := restriction K (3+s) ξ hn hξ
  obtain ⟨M,hM,completions⟩ := finiteTernaryCompletions K s frames
  have Mp : 0 < M := zero_lt_one.trans_le hM
  let τ := c/M^ν
  obtain ⟨D,hD,estimate⟩ := affine τ (div_pos hc (Real.rpow_pos_of_pos Mp ν))
  let S := (3:ℝ)^Module.finrank ℚ K
  let p := (s:ℝ)+1+ε
  refine ⟨S^s*D*M^p, by dsimp only [S]; positivity, ?_⟩
  intro F geo B hB family
  obtain ⟨_, normal, high⟩ := family
  obtain ⟨A,hA,smooth,retained⟩ := select F geo normal
  let cols (i j) := (A i j : K)
  let G := restricted F cols
  obtain ⟨nz,inj⟩ := smoothCubicRestriction_frame geo.1 cols smooth
  obtain ⟨e,completion,transfer⟩ := completions A hA inj
  let P := linearPullback e.toLinearMap F
  have hom : P.IsHomogeneous 3 := homogeneous_linearPullback _ geo.1
  have hg : G.IsHomogeneous 3 := by
    rw [show G = linearPullback (ternaryFrameMap cols) F from restricted_eq_linearPullback ..]
    exact homogeneous_linearPullback _ geo.1
  let T := M*B
  have Bp : 0 < B := by linarith
  have hT : 2 ≤ T := hB.trans (le_mul_of_one_le_left Bp.le hM)
  have threshold : τ*T^ν ≤ coeffHeight G := calc
    _ = c * B^ν := by dsimp only [τ,T]; rw [Real.mul_rpow Mp.le Bp.le]; field_simp
    _ = c * (B^μ)^(1-ξ) := by
      rw [← Real.rpow_mul Bp.le, exponent, show μ*(ν/μ) = ν by field_simp]
    _ ≤ c * (coeffHeight F)^(1-ξ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Real.rpow_nonneg Bp.le _) high nonneg) hc.le
    _ ≤ _ := retained
  have each (z : Vec K s) (_ : z ∈ integralBox K s T) :
      CardBound (zeroBox (freezeTrailing z P) T) (D*T^(1+(0:ℝ))) := by
    have top : homogeneousComponent 3 (freezeTrailing z P) = G := completedTernarySlice_top F geo.1 cols e completion z
    have deg : (freezeTrailing z P).totalDegree = 3 :=
      (cubicSlice_leading P hom z).1.antisymm (le_of_not_gt fun h ↦
        nz (top.symm.trans (homogeneousComponent_eq_zero 3 _ h)))
    apply estimate _ T hT deg
    · change singularCone (atInfinity (freezeTrailing z P)) ⊆ {0}
      change singularCone (atInfinity G) ⊆ {0} at smooth
      simpa only [atInfinity, deg, top, hg.totalDegree nz, homogeneousComponent_eq_self hg] using smooth
    · rwa [top]
  have count := parallelSliceBox_count P (by linarith : 1 ≤ T)
    (mul_nonneg hD.le (Real.rpow_nonneg (by linarith : 0 ≤ T) _)) each
  refine ⟨atHeight_finite _ _, (Nat.cast_le.mpr (transfer F B geo.1 (by linarith))).trans (count.2.trans_eq ?_)⟩
  change (S*T)^s * (D*T^(1+(0:ℝ))) = S^s*D*M^p * B^(((3+s : ℕ):ℝ)-2+ε)
  have exp : (((3+s : ℕ):ℝ)-2+ε) = p := by dsimp [p]; push_cast; ring
  rw [exp, mul_pow, ← Real.rpow_natCast T s]
  calc
    _ = S^s * D * T^p := by
      rw [show p = (s:ℝ)+(1+ε) by dsimp [p]; ring,
        Real.rpow_add (by linarith : 0 < T) (s:ℝ) (1+ε)]
      ring
    _ = _ := by dsimp only [T]; rw [Real.mul_rpow Mp.le Bp.le]; ring


end SharpCut

def Claim.cubicNormalCut : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 4 ≤ n →
    ∃ C > (0:ℝ), ∀ F : Poly K n, geoForm 3 F → ∀ B ≥ (2:ℝ), B^(19/25:ℝ) ≤ coeffHeight F →
      CardBound (atHeight (hypersurface F) B) (C*B^(n-2))

theorem Result.cubicNormalCut : Claim.cubicNormalCut := by
  intro K _ _ n hn
  obtain ⟨a,ha,other⟩ := Result.cubicNonnormalSmall K n hn
  obtain ⟨c,hc,normal⟩ := SharpCut.projectiveNormal retainedTernaryRestriction K n
    (by norm_num : 0 < (19/25:ℝ)*(1-1/10000)) (by norm_num : (19/25:ℝ)*(1-1/10000) < 19/25)
    (by simpa only [add_zero,Real.rpow_one] using Result.cubicRetainedSlice K)
  refine ⟨a+c,by positivity,?_⟩
  intro F geo B hb high
  have bp : 0 < B := by linarith
  by_cases sg : singularCodim F 1
  · exact (other F geo sg B hb).weaken (mul_le_mul_of_nonneg_right (by linarith : a ≤ a+c) (by positivity))
  have bound := normal F geo B hb ⟨hn,sg,high⟩
  rw [add_zero,←Nat.cast_ofNat (n:=2),←Nat.cast_sub (by omega : 2 ≤ n),Real.rpow_natCast] at bound
  exact bound.weaken (mul_le_mul_of_nonneg_right (by linarith : c ≤ a+c) (by positivity))

end DimensionGrowth
