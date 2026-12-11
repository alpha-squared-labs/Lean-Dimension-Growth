/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeDimensionGrowth
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.IndependentSixfolds
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldReduction
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeProjectiveCurves
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.IndependentCubicSurfaces
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProductDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FixedFamilies.FixedFamilyInduction
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPositiveOutputReduction
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanInduction
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexQuotient

/-! Dimension ranges of the main theorem and vertex descent on the
original number-field box, with constants fixed before the equation. -/

public noncomputable section
namespace DimensionGrowth

/-- One constant for all cubic dimensions from one through six in any
fixed embedding, including geometrically reducible integral varieties. -/
theorem cubicDimensionGrowthThroughSix (K : Type) [Field K] [NumberField K] (N : ℕ) {ε : ℝ} (pos : 0<ε) :
    varietyEstimate K N 3 (fun d ↦ 1≤d ∧ d≤6) ε := by
  have all := ((curveDimensionGrowth K N 3 (by decide)).raiseExponent pos.le).union <|
    ((cubicSurfaces_proved K N).raiseExponent pos.le).union <| (cubicThreefolds_proved K N ε pos).union <|
    (cubicFourfolds_proved K N ε pos).union <| (cubicFivefolds_proved K N ε pos).union (cubicSixfolds_proved K N ε pos)
  exact all.monoFamily (fun d hd ↦ by omega)

/-- Across all degrees at least two, the main estimate holds unconditionally
whenever the degree differs from three or the dimension is at most six. -/
theorem dimensionGrowthThroughSixOrNoncubic (K : Type) [Field K] [NumberField K]
    (N δ : ℕ) (degree : 2≤δ) {ε : ℝ} (pos : 0<ε) :
    varietyEstimate K N δ (fun d ↦ δ≠3 ∨ d≤6) ε := by
  by_cases three : δ=3
  · subst δ
    obtain ⟨C,cp,count⟩ := cubicDimensionGrowthThroughSix K N pos
    refine ⟨C,cp,?_⟩
    intro I d prime hd range B big
    by_cases zero : d=0
    · subst d
      have empty := zeroDimensional_noPoint I prime.2.1 hd degree
      have ball : atHeight (idealPoints I) B=∅ := by ext; simp [atHeight,empty]
      rw [ball]
      exact ⟨Set.finite_empty,by simp; positivity⟩
    exact count I d prime hd (by omega) B big
  obtain ⟨C,cp,count⟩ := noncubicDimensionGrowth K N δ degree three ε pos
  exact ⟨C,cp,fun I d prime hd _ ↦ count I d prime hd⟩

/-- Dividing by any actual short vertex vector gives a quotient in one
fewer homogeneous coordinate, whatever the dimension of the whole vertex. -/
theorem cubicCount_of_shortVertexLine {K : Type} [Field K] [NumberField K] (m : ℕ) (vars : 3≤m)
    (previous : withEpsilon K m (fun _ _ ↦ True)) (A : ℝ) (pos : 0<A) :
    withEpsilon K (m+1) (fun F B ↦ ¬shortFree F (A*B)) := by
  have quotient := shortVertexQuotient K 1 m vars (fun _ ↦ True) A pos
    (previous.monoFamily (fun _ _ _ _ ↦ trivial))
  rw [Nat.add_comm 1 m] at quotient
  intro ε hε
  obtain ⟨C,cp,count⟩ := quotient ε hε
  refine ⟨C,cp,?_⟩
  intro F geo B big short
  have smaller : effective F≤m := by
    have cap := effective_le_variables F
    have ne : effective F≠m+1 := fun h ↦ short (fullRank_shortFree h (A*B))
    omega
  obtain ⟨G,present⟩ := effective_presentation F rfl
  obtain ⟨P,Q,_,onto,values,minimum⟩ := shortVertexLine_preserves_presentation smaller present
    (mul_nonneg pos.le (by linarith)) short
  exact count F geo B big ⟨P,Q,trivial,onto,values,minimum⟩

/-- Once `Claim.cubicSevenfolds` is supplied, higher-dimensional short-free estimates in
the original height suffice. The radius may depend on field and dimension. -/
theorem dimensionGrowth_of_shortFreeCubics (seven : Claim.cubicSevenfolds)
    (higher : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10≤n →
      ∃ A>(0:ℝ), withEpsilon K n (fun F B ↦ shortFree F (A*B))) : Claim.dimensionGrowth := by
  intro K _ _ N δ degree ε pos
  by_cases three : δ=3
  swap
  · exact noncubicDimensionGrowth K N δ degree three ε pos
  subst δ
  have hypers (n : ℕ) (large : 9≤n) : withEpsilon K n (fun _ _ ↦ True) := by
    induction n, large using Nat.le_induction with
    | base => exact fun η hη ↦ cubicEstimate_of_variety (d:=7) (seven K 8 η hη)
    | succ m hm previous =>
      obtain ⟨A,ap,outside⟩ := higher K (m+1) (by omega)
      exact (outside.union (cubicCount_of_shortVertexLine m (by omega) previous A ap)).monoFamily
        (fun F B _ _ ↦ Classical.em (shortFree F (A*B)))
  apply uniform_over_dimensions K N 3 degree ε
  intro i
  by_cases small : i.val≤6
  · obtain ⟨C,cp,count⟩ := dimensionGrowthThroughSixOrNoncubic K N 3 degree pos
    exact ⟨C,cp,fun I prime hd ↦ count I i.val prime hd (Or.inr small)⟩
  apply projectiveBound_of_projection finiteProjection conjugateIntersection K N i.val 3 degree ε pos
  obtain ⟨C,cp,count⟩ := hypers (i.val+2) (by omega) ε pos
  exact ⟨C,cp,fun F geo B big ↦ by
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_right] using count F geo B big trivial⟩

end DimensionGrowth
