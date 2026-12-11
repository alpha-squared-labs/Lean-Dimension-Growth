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

/-! Integral points on ternary affine equations with geometrically
integral top form of fixed degree at least four. The cut and all three
parts of the count use the original number-field box. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem fixedDegreeAffineSurface_count (K : Type) [Field K] [NumberField K]
    (d : ℕ) (four : 4≤d) (ε : ℝ) (positive : 0<ε) :
    ∃ A > (0:ℝ), ∀ (f : Poly K 3), f.totalDegree=d → geoForm d (homogeneousComponent d f) →
      ∀ B ≥ (2:ℝ), CardBound (zeroBox f B) (A*B^(1+ε)) := by
  let τ := ε/3
  have tp : 0<τ := by dsimp [τ]; positivity
  have dp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  obtain ⟨D,dp',cuts⟩ := fixedDegreeAffine_originalCut K d four tp
  obtain ⟨L,lp,lines⟩ := fixedDegreeAffineSurface_repeatedLines K d (by omega)
  obtain ⟨A,ap,curves⟩ := affineNonlinearCurveBudget_exponents curveCountingInput_proved K
    (D*d) τ τ (mul_pos dp' dp) tp.le tp
  refine ⟨L+D*d*d+A,by positivity,?_⟩
  intro f deg top B big
  obtain ⟨m,H,hm,hom,proper,van⟩ := cuts f B deg top big
  let F := dilatedHomogenization f d 1 0
  have geo : geoForm d F := dilatedHomogenization_geo top one_ne_zero 0
  have boundary : freezeTrailing (0 : Vec K 1) F = homogeneousComponent d f := by
    simp only [F,dilatedHomogenization_boundary,one_pow,map_one,one_mul]
  have many := lines F geo.1 geo.irreducible (boundary ▸ top) B big
  obtain ⟨r,I,δ,budget,prime,pos,degree,inside,parts⟩ := surfaceSection_curveFamily geo (by omega) hom proper
  have bOne : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bOne
  let U := B^(1/2+τ)
  let V := B^(1+ε)
  have total : (∑ i, (δ i:ℝ)) ≤ D*d*U := calc
    _ ≤ (m:ℝ)*d := by exact_mod_cast budget
    _ ≤ D*d*U := (mul_le_mul_of_nonneg_right hm dp.le).trans_eq (by dsimp [U]; ring)
  have terms : (r:ℝ) ≤ ∑ i, (δ i:ℝ) := calc
    _ = ∑ _ : Fin r, (1:ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ by exact_mod_cast pos i
  have small : (r:ℝ)*d ≤ D*d*d*V := by
    have uv : U≤V := Real.rpow_le_rpow_of_exponent_le bOne (by dsimp [τ]; linarith)
    exact (mul_le_mul_of_nonneg_right ((terms.trans total).trans
      (mul_le_mul_of_nonneg_left uv (mul_nonneg dp'.le dp.le))) dp.le).trans_eq (by ring)
  have linear := (affineLinearExceptions_of_degree F geo.1 (by omega) B r I δ prime degree inside).weaken small
  have nonlinear := curves B big r I δ prime degree total
  rw [show 1+2*τ+τ=1+ε by dsimp [τ]; ring] at nonlinear
  have bLe : B≤V := (Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le bOne (by linarith))
  have allPts := (((many.weaken (mul_le_mul_of_nonneg_left bLe lp.le)).union linear).union nonlinear)
  apply (allPts.subset ?_).weaken (by dsimp only [V]; ring_nf; rfl)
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

end DimensionGrowth
