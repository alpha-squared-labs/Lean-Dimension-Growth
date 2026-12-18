/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedHigherDegreeHypersurfaceBounds
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldParameterCount
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProductDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldAbnormalPointCount
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoDimension
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFanoFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourParentCount
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourSpaceCharts
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFourSpaceFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldGeneralContact
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldInitialFlags
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldTangentCuts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.SmallCubicCones

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFixedDegreeReduction
public import DimensionGrowth.Sharp.SevenFlags
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeDimensionGrowth
import Mathlib.Tactic

/-! Exact endpoint. Adapted from SevenfoldFixedDegreeReduction. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpSeven


theorem witnesses (K : Type) [Field K] [NumberField K] (L : ℝ) (hL : 1 ≤ L) :
      ∃ M A C : ℝ, 0 < M ∧ 1 ≤ A ∧ 0 < C ∧ ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F →
        2 ≤ B → ¬singularCodim F 1 → 8 ≤ effective F → shortFree F (M*B) →
        (6 ≤ affineDim (gaussCone (geometric F)) ∨ affineDim (singularCone (geometric F)) ≤ 4) →
        CardBound (sevenfoldSmoothResidual F B (A*B^(5/8:ℝ)) L) (C*B^(7+(0:ℝ))) := by
  apply space K le_rfl hL
  apply sevenfoldSpaceGeometry_of_fixedDegrees cubicFourfolds_proved fixedHigherDegreeHypersurfaceBounds_proved
    conjugateIntersection finiteProjection quadrics K 0 L
  apply sevenfoldResidualCharts_of_openGeometry K 0 L
  apply sevenfoldOpenGeometry_of_tangents K 0 L
  apply tangents K le_rfl
  apply flags latticeMinima K
  · exact fun _ hom irr rank small _ ↦ sevenfold_smallSingular_largeGauss hom irr rank small
  · apply abnormal latticeMinima cubicFourfolds_proved cubicFivefolds_proved K
    apply markedCount K latticeMinima
    exact sevenfold_frameCover_of_fourSpaceFibres K (sevenfold_fourSpacePointGeometry K)

theorem outside (K : Type) [Field K] [NumberField K] :
      ∃ M A C : ℝ, 0 < M ∧ 1 ≤ A ∧ 0 < C ∧ ∀ (F : Poly K 9) (B : ℝ), geoForm 3 F →
        2 ≤ B → ¬singularCodim F 1 → 8 ≤ effective F → shortFree F (M*B) →
        (6 ≤ affineDim (gaussCone (geometric F)) ∨ affineDim (singularCone (geometric F)) ≤ 4) →
        CardBound {p ∈ atHeight (hypersurface F) B | ¬shortIntegralSection F p.rep (A*B^(5/8:ℝ))}
          (C*B^(7+(0:ℝ))) := by
  obtain ⟨L,hL,vector⟩ := threeSpace_shortVector latticeMinima K 9
  obtain ⟨M,A,C,hM,hA,hC,count⟩ := witnesses K L hL
  let D := L*A^(1/4:ℝ)
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hL (Real.one_le_rpow hA (by norm_num))
  obtain ⟨a,ha,singular⟩ := sevenfoldSingularPolars_of_fixedDegrees cubicSixfolds_proved fixedHigherDegreeHypersurfaceBounds_proved conjugateIntersection finiteProjection quadrics boxesAndGrid_proved K hD
  refine ⟨max M D,A,a+C,lt_max_of_lt_left hM,hA,add_pos ha hC,?_⟩
  intro F B geo hB normal rank free scope
  have unit : 1 ≤ B := by linarith
  have pos := zero_lt_one.trans_le unit
  let R := A*B^(5/8:ℝ)
  let T := D*B^(5/32:ℝ)
  have width : T ≤ max M D*B := mul_le_mul (le_max_right ..)
    ((Real.rpow_le_rpow_of_exponent_le unit (by norm_num : (5/32:ℝ) ≤ 1)).trans_eq (Real.rpow_one B))
    (Real.rpow_nonneg pos.le _) (zero_le_one.trans (hD.trans (le_max_right ..)))
  have freeM : shortFree F (M*B) := fun v hv ↦ free v ⟨hv.1,hv.2.1,fun i w ↦ (hv.2.2 i w).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) pos.le)⟩
  have rest := count F B geo hB normal rank freeM scope
  have paid := (singular F B geo normal rank hB).weaken (show a*B^7 ≤ a*B^(7+(0:ℝ)) by
    rw [← Real.rpow_ofNat B 7]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by linarith)) ha.le)
  rw [add_mul]
  apply (paid.union rest).subset
  rintro q ⟨hq,out⟩
  by_cases hit : onCubicSixSpace F q ∨ shortSingularPolar F q T
  · exact Or.inl ⟨hq,hit⟩
  refine Or.inr ⟨hq,out,fun h ↦ hit (Or.inl h),?_⟩
  intro W inside cap rk van
  obtain ⟨v,hv,nv,box⟩ := vector W rk
  let p := Projectivization.mk K v nv
  obtain ⟨s,rep⟩ := Projectivization.exists_smul_eq_mk_rep K v nv
  change (s:K) • v = p.rep at rep
  have inW : p.rep ∈ W := rep ▸ W.smul_mem _ hv
  have hJ : 1 ≤ planeHeight W := Height.one_le_mulHeight _
  have height : p.mulHeight ≤ L*(planeHeight W)^(1/4:ℝ) := by
    rw [Projectivization.mulHeight_mk]
    exact height_of_integralWidth v (one_le_mul_of_one_le_of_one_le hL (Real.one_le_rpow hJ (by norm_num)))
      (fun i ↦ ⟨box.1 i,box.2 i⟩)
  have cap' : L*(planeHeight W)^(1/4:ℝ) ≤ T := calc
    _ ≤ L*R^(1/4:ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hJ) cap (by norm_num))
      (zero_le_one.trans hL)
    _ = _ := by dsimp only [R,T,D]; rw [Real.mul_rpow (zero_le_one.trans hA) (Real.rpow_nonneg pos.le _),
        ← Real.rpow_mul pos.le,show (5/8:ℝ)*(1/4) = 5/32 by norm_num]; ring
  have nonvertex : polar F p.rep ≠ 0 := by
    intro flat
    let V := LinearMap.ker (Fintype.linearCombination K fun j ↦ pderiv j F)
    have h : p.rep ∈ V := flat
    have vin : v ∈ V := (Submodule.smul_mem_iff V s.ne_zero).mp (rep.symm ▸ h)
    exact nv (free v ⟨vin,box.1,fun i w ↦ (box.2 i w).trans (cap'.trans width)⟩)
  exact ⟨p,inW,fun sp ↦ hit (Or.inr ⟨p,sp,height.trans cap',nonvertex,polar_vanishes_on_subspace van inW _ inside⟩),height⟩

end DimensionGrowth.SharpSeven
