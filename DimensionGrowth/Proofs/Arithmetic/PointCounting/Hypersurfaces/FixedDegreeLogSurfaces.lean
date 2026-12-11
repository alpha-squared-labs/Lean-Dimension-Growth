/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.ExactAffineCover
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.AffineCurveLogBudget
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeTernarySlices
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeAffineLines
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.SurfaceCurveCover
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.CoarseCoefficientCutoff
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.LargeDegreeHypersurfaceCount
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! At fixed degree the nonlinear curve budget, repeated lines and
isolated points of the remaining lines recover the ternary integral
estimate with a logarithmic loss. The logarithmic exponent is fixed
before the degree. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- For leading form degree d ≥ 3 the exponent of the ternary box
is max(1,2/√d). In particular the quartic has exponent exactly one. -/
theorem fixedDegreeAffineSurface_logCount (K : Type) [Field K] [NumberField K] :
    ∃ κ : ℕ, ∀ (d : ℕ), 3≤d → ∃ C > (0:ℝ), ∀ (f : Poly K 3), f.totalDegree=d →
      geoForm d (homogeneousComponent d f) → ∀ B ≥ (2:ℝ),
      CardBound (zeroBox f B) (C*B^(max 1 (2/Real.sqrt (d:ℝ)))*(Real.log (3*B))^κ) := by
  obtain ⟨κ,nonlinear⟩ := affineNonlinearCurveLogBudget K
  refine ⟨κ+1,?_⟩
  intro d three
  let t := max (1/2:ℝ) (1/Real.sqrt (d:ℝ))
  have half : 1/2≤t := le_max_left ..
  have ex : max 1 (2/Real.sqrt (d:ℝ))=2*t := by
    rw [show t=max (1/2:ℝ) (1/Real.sqrt (d:ℝ)) from rfl,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)]
    congr 1 <;> ring
  have dp : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  obtain ⟨A,ap,cut⟩ := fixedDegreeAffine_logCut K d (by omega)
  obtain ⟨D,dp',lines⟩ := fixedDegreeAffineSurface_repeatedLines K d three
  obtain ⟨E,ep,count⟩ := nonlinear t (A*d) half (mul_pos ap dp)
  refine ⟨D+A*d*d+E,by positivity,?_⟩
  intro f deg top B big
  obtain ⟨m,H,cap,hom,proper,on⟩ := cut f B deg top big
  let F := dilatedHomogenization f d 1 0
  have geo : geoForm d F := dilatedHomogenization_geo top one_ne_zero 0
  have boundary : freezeTrailing (m:=3) (0 : Vec K 1) F=homogeneousComponent d f := by
    simp only [F,dilatedHomogenization_boundary,one_pow,map_one,one_mul]
  have many := lines F geo.1 geo.irreducible (boundary ▸ top) B big
  obtain ⟨r,I,δ,budget,prime,pos,degree,inside,parts⟩ := surfaceSection_curveFamily geo (by omega) hom proper
  let L := Real.log (3*B)
  let U := B^t*L
  let V := B^(2*t)*L^(κ+1)
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lo : 1≤L := (by linarith [Real.log_three_gt_d9] : (1:ℝ)≤Real.log 3).trans
    (Real.log_le_log (by norm_num) (by linarith))
  have lp := zero_lt_one.trans_le lo
  have tp : 0≤t := by linarith
  have sum : (∑ i, (δ i:ℝ))≤(A*d)*U := calc
    _ ≤ (m:ℝ)*d := by exact_mod_cast budget
    _ ≤ (A*B^(1/Real.sqrt (d:ℝ))*L)*d := mul_le_mul_of_nonneg_right cap dp.le
    _ ≤ (A*B^t*L)*d := by gcongr; exact le_max_right ..
    _ = _ := by dsimp only [U]; ring
  have uv : U≤V := mul_le_mul (Real.rpow_le_rpow_of_exponent_le bo (by linarith : t≤2*t))
    (by simpa only [pow_one] using pow_le_pow_right₀ lo (show 1≤κ+1 by omega)) lp.le
    (Real.rpow_nonneg bp.le _)
  have small : (r:ℝ)*d ≤ (A*d*d)*V := by
    have terms : (r:ℝ) ≤ ∑ i, (δ i:ℝ) := by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one] using
        Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ (show (1:ℝ)≤δ i by exact_mod_cast pos i))
    exact (mul_le_mul_of_nonneg_right ((terms.trans sum).trans
      (mul_le_mul_of_nonneg_left uv (mul_nonneg ap.le dp.le))) dp.le).trans_eq (by ring)
  have single := (affineLinearExceptions_of_degree F geo.1 (by omega) B r I δ prime degree inside).weaken small
  have bounded := count B big r I δ prime degree (sum.trans_eq (mul_assoc ..).symm)
  have high := bounded.weaken (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ lo (Nat.le_succ κ)) (mul_nonneg ep.le (Real.rpow_nonneg bp.le _)))
  have bLe : B≤V := (Real.rpow_one B).symm.le.trans ((Real.rpow_le_rpow_of_exponent_le bo
    (by linarith : 1≤2*t)).trans (le_mul_of_one_le_right (Real.rpow_nonneg bp.le _) (one_le_pow₀ lo)))
  have allPts := (((many.weaken (mul_le_mul_of_nonneg_left bLe dp'.le)).union single).union high)
  rw [ex]
  apply (allPts.subset ?_).weaken (by dsimp only [V,L]; simp only [pow_succ]; ring_nf; rfl)
  intro x hx
  by_cases repeatPt : x∈repeatedAffineLinePoints F B
  · exact Or.inl (Or.inl repeatPt)
  have nz : Fin.snoc (α:=fun _ ↦ K) x 1≠0 := fun eq ↦ (one_ne_zero : (1:K)≠0)
    (by simpa only [Fin.snoc_last,Pi.zero_apply] using congrFun eq (Fin.last 3))
  have fx : eval (Fin.snoc x 1) F=0 := by
    simpa only [F,dilationVector,sub_zero,Fin.append_right_eq_snoc,one_pow,one_mul,hx.2] using
      dilatedHomogenization_chart f deg.le 1 0 x
  obtain ⟨i,hit⟩ := parts _ nz fx (on x hx)
  by_cases two : 2≤δ i
  · exact Or.inr ⟨hx.1,i,two,hit⟩
  · exact Or.inl (Or.inr ⟨hx.1,repeatPt,i,by have := pos i; omega,hit⟩)

/-- Parallel slicing lifts the full logarithmic bound to all
geometrically integral hypersurfaces of fixed degree d ≥ 3.
Only the implicit constant here may still depend on d. -/
theorem fixedDegreeHypersurface_logCount (K : Type) [Field K] [NumberField K] :
    ∃ κ : ℕ, ∀ s d : ℕ, 3≤d → ∃ C > (0:ℝ), ∀ F : Poly K (3+s), geoForm d F →
      ∀ B ≥ (2:ℝ), CardBound (atHeight (hypersurface F) B)
        (C*B^((s:ℝ)+max 1 (2/Real.sqrt (d:ℝ)))*(Real.log (3*B))^κ) := by
  obtain ⟨κ,bound⟩ := fixedDegreeAffineSurface_logCount K
  exact ⟨κ,fun s d degree ↦ projectiveHypersurface_of_ternaryAffine K s d (by omega) _ κ (bound d degree)⟩

/-- Over the original field, geometrically reducible hypersurfaces are
covered by the conjugate intersection. This includes every irreducible
cubic and every irreducible hypersurface of a higher fixed degree. -/
theorem fixedDegreeIntegralHypersurface_logCount (K : Type) [Field K] [NumberField K] :
    ∃ κ : ℕ, ∀ s d : ℕ, 3≤d → ∃ C > (0:ℝ), ∀ F : Poly K (3+s),
      F.IsHomogeneous d → Irreducible F → ∀ B ≥ (2:ℝ),
      CardBound (atHeight (hypersurface F) B)
        (C*B^((s:ℝ)+max 1 (2/Real.sqrt (d:ℝ)))*(Real.log (3*B))^κ) := by
  obtain ⟨κ,bound⟩ := fixedDegreeHypersurface_logCount K
  refine ⟨κ,?_⟩
  intro s d deg
  obtain ⟨C,cp,geo⟩ := bound s d deg
  obtain ⟨D,one,splits⟩ := nongeometricHypersurface_count K (s+1)
  have arity : s+1+2=3+s := by omega
  rw [arity] at splits
  let E := max C (D*(d:ℝ)^2)
  refine ⟨E,lt_max_of_lt_left cp,?_⟩
  intro F hom irr B big
  let t := (s:ℝ)+max 1 (2/Real.sqrt (d:ℝ))
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have lo : 1≤Real.log (3*B) := (by linarith [Real.log_three_gt_d9] : (1:ℝ)≤Real.log 3).trans
    (Real.log_le_log (by norm_num) (by linarith))
  by_cases geometric : Irreducible (geometric F)
  · exact (geo F ⟨hom,geometric⟩ B big).weaken (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg bp.le _)) (pow_nonneg (zero_le_one.trans lo) _))
  have lower : B^(s+1)≤B^t := by
    rw [←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le bo
    dsimp only [t]; push_cast
    linarith only [le_max_left 1 (2/Real.sqrt (d:ℝ))]
  have result := splits F B hom irr geometric (by omega) big
  apply result.weaken
  calc
    _ ≤ E*B^t := mul_le_mul (le_max_right ..) lower (pow_nonneg bp.le _) (cp.le.trans (le_max_left ..))
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (cp.le.trans (le_max_left ..)) (Real.rpow_nonneg bp.le _)) (one_le_pow₀ lo)

end DimensionGrowth
