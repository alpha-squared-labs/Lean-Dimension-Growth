/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeAffineCover
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeAffineLines
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.CoarseCoefficientCutoff
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SurfaceCurveCover
import Mathlib.Tactic

public import DimensionGrowth.Sharp.HigherCut
public import DimensionGrowth.Sharp.StrictBudget
public import DimensionGrowth.Sharp.Transfer
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeTernarySlices

/-! A strict affine cut suffices for the exact projective exponent. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

def Claim.sharpAffineStrict : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ), 3 ≤ d →
    ∀ (D ρ : ℝ), 0 < D → 0 < ρ →
    ∃ A > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), f.totalDegree = d →
      geoForm d (homogeneousComponent d f) → 2 ≤ B →
      StrictCutAt f d B (D*B^(1/2-ρ)) → CardBound (zeroBox f B) (A*B)

theorem Step.sharpAffineStrict (budget : Claim.sharpStrictCurveBudget) :
    Claim.sharpAffineStrict := by
  intro K _ _ d hd D ρ dp' pos
  have dp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  obtain ⟨L,lp,lines⟩ := fixedDegreeAffineSurface_repeatedLines K d hd
  obtain ⟨A,ap,curves⟩ := budget K (D*d) ρ (mul_pos dp' dp) pos
  refine ⟨L+D*d*d+A,by positivity,?_⟩
  intro f B deg top big cut
  obtain ⟨m,H,hm,hom,proper,van⟩ := cut
  let F := dilatedHomogenization f d 1 0
  have geo : geoForm d F := dilatedHomogenization_geo top one_ne_zero 0
  have boundary : freezeTrailing (0 : Vec K 1) F = homogeneousComponent d f := by
    simp only [F,dilatedHomogenization_boundary,one_pow,map_one,one_mul]
  have many := lines F geo.1 geo.irreducible (boundary ▸ top) B big
  obtain ⟨r,I,δ,budget,prime,pos,degree,inside,parts⟩ := surfaceSection_curveFamily geo (by omega) hom proper
  have bOne : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bOne
  let U := B^(1/2-ρ)
  have total : (∑ i, (δ i:ℝ)) ≤ D*d*U := calc
    _ ≤ (m:ℝ)*d := by exact_mod_cast budget
    _ ≤ D*d*U := (mul_le_mul_of_nonneg_right hm dp.le).trans_eq (by dsimp [U]; ring)
  have terms : (r:ℝ) ≤ ∑ i, (δ i:ℝ) := calc
    _ = ∑ _ : Fin r, (1:ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by exact_mod_cast pos i
  have small : (r:ℝ)*d ≤ D*d*d*B := by
    have uv : U ≤ B := (Real.rpow_le_rpow_of_exponent_le bOne (show 1/2-ρ ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
    exact (mul_le_mul_of_nonneg_right ((terms.trans total).trans
      (mul_le_mul_of_nonneg_left uv (mul_nonneg dp'.le dp.le))) dp.le).trans_eq (by ring)
  have linear := (affineLinearExceptions_of_degree F geo.1 (by omega) B r I δ prime degree inside).weaken small
  have nonlinear := curves B big r I δ prime degree total
  have allPts := (many.union linear).union nonlinear
  apply (allPts.subset ?_).weaken (by ring_nf; rfl)
  intro x hx
  by_cases repeatPt : x∈repeatedAffineLinePoints F B
  · exact Or.inl (Or.inl repeatPt)
  have nz : Fin.snoc (α := fun _ ↦ K) x 1≠0 := fun h ↦ (one_ne_zero : (1:K)≠0)
    (by simpa only [Fin.snoc_last,Pi.zero_apply] using congrFun h (Fin.last 3))
  have fx : eval (Fin.snoc x 1) F=0 := by
    simpa only [F,dilationVector,sub_zero,Fin.append_right_eq_snoc,one_pow,one_mul,hx.2] using
      dilatedHomogenization_chart f deg.le 1 0 x
  obtain ⟨i,hit⟩ := parts _ nz fx (van x hx)
  by_cases high : 2≤δ i
  · exact Or.inr ⟨hx.1,i,high,hit⟩
  · exact Or.inl (Or.inr ⟨hx.1,repeatPt,i,by have := pos i; omega,hit⟩)


theorem Result.sharpAffineStrict : Claim.sharpAffineStrict :=
  Step.sharpAffineStrict Result.sharpStrictCurveBudget

/-- Includes the large-leading-height quartic slices for every σ > 0. -/
theorem sharpAffineHeight (K : Type) [Field K] [NumberField K] (d : ℕ) (deg : 3 ≤ d)
    (σ c : ℝ) (hs : 0 ≤ σ) (hc : 0 < c)
    (saving : 2*(d:ℝ)-σ < d*((d:ℝ)^(1/2:ℝ))) :
    ∃ A > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), f.totalDegree = d →
      geoForm d (homogeneousComponent d f) → 2 ≤ B →
      c*B^σ ≤ coeffHeight (homogeneousComponent d f) → CardBound (zeroBox f B) (A*B) := by
  obtain ⟨ρ,hr,D,hD,cut⟩ := sharpAffineCutWithHeight K d deg σ c hs hc saving
  obtain ⟨A,hA,count⟩ := Result.sharpAffineStrict K d deg D ρ hD hr
  exact ⟨A,hA,fun f B h top big high ↦ count f B h top big (cut f B h top big high)⟩

theorem sharpAffineQuartic (K : Type) [Field K] [NumberField K] (σ c : ℝ)
    (hs : 0 < σ) (hc : 0 < c) :
    ∃ A > (0:ℝ), ∀ (f : Poly K 3) (B : ℝ), f.totalDegree = 4 →
      geoForm 4 (homogeneousComponent 4 f) → 2 ≤ B →
      c*B^σ ≤ coeffHeight (homogeneousComponent 4 f) → CardBound (zeroBox f B) (A*B) := by
  apply sharpAffineHeight K 4 (by decide) σ c hs.le hc
  have root : (4:ℝ)^(1/2:ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow]; norm_num
  push_cast
  rw [root]
  linarith

theorem Step.sharpHigherDegrees (count : Claim.sharpAffineStrict) (cover : Claim.sharpHigherCut)
    (project : Claim.sharpProjection) : Claim.sharpHigherDegrees := by
  intro K _ _ N δ hd
  apply project K N δ (by omega)
  intro d h
  obtain ⟨ρ,hr,D,hD,cut⟩ := cover K δ hd
  obtain ⟨A,hA,affine⟩ := count K δ (by omega) D ρ hD hr
  obtain ⟨s,rfl⟩ : ∃ s, d = s+1 := ⟨d-1, by omega⟩
  obtain ⟨M,hM,hyp⟩ := projectiveHypersurface_of_ternaryAffine K s δ (by omega) 1 0
    ⟨A,hA,fun f deg top B big ↦ by
      simpa only [Real.rpow_one,pow_zero,mul_one] using
        affine f B deg top big (cut f B deg top big)⟩
  unfold sharpHypersurfaceAt
  rw [show s+1+2=3+s by omega]
  refine ⟨M,hM,fun F geo B big ↦ ?_⟩
  have e : (s:ℝ) + 1 = ((s+1:ℕ):ℝ) := by push_cast; rfl
  simpa only [pow_zero, mul_one, e, Real.rpow_natCast] using hyp F geo B big

theorem Result.sharpHigherDegrees : Claim.sharpHigherDegrees :=
  Step.sharpHigherDegrees Result.sharpAffineStrict Result.sharpHigherCut Result.sharpProjection

/-- The two missing hypersurface bounds suffice. This theorem retains both hypotheses. -/
theorem sharpDimensionGrowth_of_hypersurfaces (three : Claim.sharpCubicHypersurfaces)
    (four : Claim.sharpQuarticHypersurfaces) : Claim.sharpDimensionGrowth :=
  Step.sharpDimensionGrowth (Step.sharpCubics three Result.sharpProjection)
    (Step.sharpQuartics four Result.sharpProjection) Result.sharpHigherDegrees

end DimensionGrowth
