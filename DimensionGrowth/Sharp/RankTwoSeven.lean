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
public import DimensionGrowth.Sharp.LightBinary
public import DimensionGrowth.Sharp.LightRectangle
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FivefoldBaseReduction. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpHeavy

theorem nine (frames : Claim.quotientMonomials) (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount) (rect : Claim.rectangularCone) (five : Claim.cubicFivefolds)
    (K : Type) [Field K] [NumberField K] :
    sharp K 9 (fun F _ ↦ effective F = 7) := by
  classical
  obtain ⟨A,hA,frame⟩ := frames K 9 7
  have ap := zero_lt_one.trans hA
  have small := shortSeven K 1 8 (by decide) 1 (by norm_num) (eightFamily K)
  have branch := linear boxes lattice lin K 9 0 2 6 (by decide) (by decide)
    (A*A) (A^6*A^(13/5:ℝ)) (by positivity)
  have easy := join (highFamily K 9 (by decide)) (join (singularFamily K) (join small
    (join branch (rectangle rect five lattice K A hA))))
  have binaryCount := join (regularBinary boxes lattice K A hA)
    (squareCount boxes lattice lin K A hA)
  obtain ⟨C,hC,count⟩ := join easy (join binaryCount (heavyFamily K A hA))
  refine ⟨C,hC,?_⟩
  intro F geo B hB rank
  have bo : 1 ≤ B := by linarith
  apply count F geo B hB
  by_cases high : B^(19/25:ℝ) ≤ coeffHeight F
  · exact Or.inl (Or.inl high)
  by_cases bad : singularCodim F 1
  · exact Or.inl (Or.inr (Or.inl bad))
  obtain ⟨G,w,L,onto,values,weights,vertex,box⟩ := frame F geo rank
  by_cases short : relMinimum (LinearMap.ker L) 1 ≤ B
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rank,G,L,onto,values,by simpa using short⟩)))
  have long := lt_of_not_ge short
  by_cases affordable : ∃ p : Fin 7, G.degreeOf p = 1 ∧ (∑ i ∈ Finset.univ.erase p, w i) ≤ 13/5
  · obtain ⟨p,degree,budget⟩ := affordable
    have dim := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
    refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨G,L,p,_,onto,values,degree,by omega,long.le,box B bo,?_⟩))))
    exact linearWidths (t:=((2:ℕ):ℝ)) (η:=1/100) p w hA.le (Height.one_le_mulHeight _) bo (by norm_num)
      (by norm_num) weights.1 (le_of_not_ge high) budget (by norm_num : (19/25:ℝ)*(13/5) ≤ ((2:ℕ):ℝ)-1/100)
  let p := Tuple.sort w 0
  by_cases rectangular : (∑ i, w i)-2*w p ≤ 13/5
  · refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨le_of_not_ge high,G,w,L,p,onto,values,
      weights.1,long.le,box,?_,rectangular⟩))))
    intro i
    have h := Tuple.monotone_sort w (Fin.zero_le ((Tuple.sort w).symm i))
    simpa only [Function.comp_apply,Equiv.apply_symm_apply,p] using h
  have pricey (j) (hj : G.degreeOf j = 1) : 13/5 < ∑ i ∈ Finset.univ.erase j, w i :=
    lt_of_not_ge (fun le ↦ affordable ⟨j,hj,le⟩)
  have geoG := surjectiveQuotient_geoForm L onto geo values
  have rankG := (surjectiveQuotient_effective L onto values).symm.trans rank
  have cases := sevenVariable_residualClassify geoG.1 rankG weights (lt_of_not_ge rectangular) pricey
  let σ := Tuple.sort w
  rcases cases with ⟨light,_,degree,_,binary⟩ | heavy
  · have allLight (i) : 0 ≤ w i ∧ w i ≤ 1/2 := by
      have le := Tuple.monotone_sort w (Fin.le_last (σ.symm i))
      exact ⟨(weights.1 i).1,(show w i ≤ w (σ 6) by simpa [σ,Function.comp_def] using le).trans light⟩
    obtain ⟨q,dq,hom,model⟩ := cubicBinaryBlock_coefficients G σ geoG.1.totalDegree_le binary
    have pivot := binaryBlock_square_ne_zero model degree
    by_cases hd : affineBinaryDiscriminant q = 0
    · exact Or.inr (Or.inl (Or.inr ⟨rank,le_of_not_ge high,G,w,L,onto,values,weights,light,box,long.le,
        q,hom geoG.1,model,pivot,hd⟩))
    · have hm := fivefoldBinaryCritical_ne_zero geo bad G L onto values σ q model pivot hd
      exact Or.inr (Or.inl (Or.inl ⟨le_of_not_ge high,G,w,L,onto,values,allLight,long.le,box,
        regularBinaryChart_of_model G σ rankG q dq model pivot hd hm⟩))
  · exact Or.inr (Or.inr ⟨rank,bad,lt_of_not_ge high,G,w,L,onto,values,weights,vertex,box,long,
      lt_of_not_ge rectangular,pricey,heavy⟩)

end DimensionGrowth.SharpHeavy
