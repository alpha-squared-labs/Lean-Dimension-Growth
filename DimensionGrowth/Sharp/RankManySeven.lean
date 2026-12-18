/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldQuotientBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldHeavyPartials
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBinaryCritical
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldSquareCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourHeavyCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.LinearCubicQuotient
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldBaseReduction
public import DimensionGrowth.Sharp.RankCases
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FivefoldBaseReduction. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpHeavy

theorem longRank (frames : Claim.quotientMonomials)
    (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima) (lin : Claim.resultantCount)
    (K : Type) [Field K] [NumberField K] (a : ℕ)
    (nine : sharp K 9 (fun G _ ↦ effective G = 7)) :
    sharp K ((a+1)+9) (fun F B ↦ effective F = 7 ∧ coeffHeight F ≤ B^(5/6:ℝ)) := by
  obtain ⟨A,hA,frame⟩ := frames K ((a+1)+9) 7
  obtain ⟨c,hc,minima⟩ := lattice K ((a+1)+9)
  have ap := zero_lt_one.trans hA
  let D := c*A*A^(7/2:ℝ)
  have one : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc hA.le)
    (Real.one_le_rpow hA.le (by norm_num))
  have small := shortSeven K (a+1) 9 (by decide) D (zero_lt_one.trans_le one) nine
  have linCost := linear boxes lattice lin K ((a+1)+9) a 3 6 (by decide)
    (by omega) (A*A) (A^6*A^(7/2:ℝ)) (by positivity)
  obtain ⟨C,hC,count⟩ := join small linCost
  refine ⟨C,hC,?_⟩
  rintro F geo B hB ⟨rank,low⟩
  have bo : 1 ≤ B := by linarith
  obtain ⟨G,w,L,onto,values,weights,vertex,box⟩ := frame F geo rank
  have rankG := (surjectiveQuotient_effective L onto values).symm.trans rank
  have geoG := surjectiveQuotient_geoForm L onto geo values
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have kerRank : finrank K (LinearMap.ker L) = a+3 := by omega
  apply count F geo B hB
  by_cases short : relMinimum (LinearMap.ker L) (a+1) ≤ D*B
  · exact Or.inl ⟨rank,G,L,onto,values,short⟩
  have long : B ≤ relMinimum (LinearMap.ker L) (a+1) :=
    (le_mul_of_one_le_left (zero_le_one.trans bo) one).trans (le_of_lt (lt_of_not_ge short))
  rcases sevenVariableCubic_weightSplit geoG.1 rankG weights with light | ⟨p,degree,budget⟩
  · exact (short (vertexMinimum_of_weightSum _ kerRank (by decide) hc hA.le (Height.one_le_mulHeight _)
      bo (by norm_num) low light (by norm_num) (minima _).2.1 vertex)).elim
  · exact Or.inr ⟨G,L,p,_,onto,values,degree,kerRank,long,box B bo,
      linearWidths (t:=((3:ℕ):ℝ)) (η:=1/100) p w hA.le (Height.one_le_mulHeight _) bo (by norm_num)
        (by norm_num) weights.1 low budget (by norm_num : (5/6:ℝ)*(7/2) ≤ ((3:ℕ):ℝ)-1/100)⟩

end DimensionGrowth.SharpHeavy
