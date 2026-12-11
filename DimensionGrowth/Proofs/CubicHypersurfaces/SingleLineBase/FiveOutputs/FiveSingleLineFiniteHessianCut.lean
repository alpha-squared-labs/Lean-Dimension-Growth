/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.FiniteNormalSectionHessian
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import all DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianWitness
import TauCeti.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A proper Hessian-minor cut in the original coordinates of a cubic. -/
public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth

theorem onCubicRankEight_lowHessianBox (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (B : ℝ), geoForm 3 F →
      (∃ x : Vec (Alg K) n, eval x (geometric F) = 0 ∧ 8 ≤ (hessian (geometric F) x).rank) →
      2 ≤ B → CardBound {x ∈ zeroBox F B | (hessian F x).rank ≤ 7} (C*B^((n:ℝ)-2)) := by
  obtain ⟨C,cp,cut⟩ := intersectionBox_degree_of_grid K n 8 (by decide) (boxesAndGrid_proved.2 _ _)
  refine ⟨C,cp,?_⟩
  rintro F B geo ⟨x,on,high⟩ two
  obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor _ 8).mp high
  let P := hessianMinorPolynomial F a b
  have deg : P.totalDegree ≤ 8 := (totalDegree_det_le (M:=Matrix.of fun i j ↦ pderiv (a i) (pderiv (b j) F))
    (d:=1) (fun i j ↦ (show (pderiv (a i) (pderiv (b j) F)).IsHomogeneous 1 from
      (show (pderiv (b j) F).IsHomogeneous 2 from geo.1.pderiv).pderiv).totalDegree_le)).trans (by decide)
  have hit : eval x (geometric P) ≠ 0 := by
    simpa only [geometric,P,hessianMinor_map,hessianMinor_eval] using minor
  have proper : ¬geometric F ∣ geometric P := by
    rintro ⟨A,eq⟩
    exact hit (by rw [eq,map_mul,on,zero_mul])
  have count := cut B (by linarith) F P geo.2 (geo.1.totalDegree_le.trans (by decide)) deg proper
  apply count.subset
  rintro y ⟨hy,low⟩
  refine ⟨hy,?_⟩
  by_contra live
  have rk := (flagFrame_rank_iff_minor (hessian F y) 8).mpr ⟨a,b,fun zero ↦ live ((hessianMinor_eval F a b y).trans zero)⟩
  omega

theorem fiveSingleLineFinite_lowHessianBox (K : Type) [Field K] [NumberField K] :
    ∃ C > (0:ℝ), ∀ (F : Poly K 12) (B : ℝ), geoForm 3 F →
      (∃ x : Vec (Alg K) 12, eval x (geometric F) = 0 ∧ 8 ≤ (hessian (geometric F) x).rank) →
      2 ≤ B → CardBound {x ∈ zeroBox F B | (hessian F x).rank ≤ 7} (C*B^10) := by
  simpa only [Nat.cast_ofNat,show (12:ℝ)-2=10 by norm_num,Real.rpow_ofNat] using onCubicRankEight_lowHessianBox K 12

end DimensionGrowth
