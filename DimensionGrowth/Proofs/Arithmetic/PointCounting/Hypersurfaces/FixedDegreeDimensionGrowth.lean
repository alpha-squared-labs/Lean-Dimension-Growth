/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeAffineSurfaces
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeTernarySlices
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedHigherDegreeHypersurfaceBounds
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.Quadrics

/-! Dimension growth for each fixed degree at least four over arbitrary
fixed number fields, first on hypersurfaces and then in any embedding. -/

public noncomputable section
namespace DimensionGrowth

/-- Choose finitely many ternary sections before the equation. Each of
the remaining d-1 box coordinates costs one power of the relative height. -/
theorem fixedHigherDegreeHypersurfaceBounds_proved : FixedHigherDegreeHypersurfaceBounds := by
  intro K _ _ d δ dimension four ε pos
  obtain ⟨s,eq⟩ : ∃ s, d=s+1 := ⟨d-1,by omega⟩
  subst d
  obtain ⟨A,ap,affine⟩ := fixedDegreeAffineSurface_count K δ four ε pos
  obtain ⟨C,cp,bound⟩ := projectiveHypersurface_of_ternaryAffine K s δ (by omega) (1+ε) 0
    ⟨A,ap,fun f deg top T big ↦ by simpa only [pow_zero,mul_one] using affine f deg top T big⟩
  have arity : s+1+2=3+s := by omega
  have exponent : ((s+1:ℕ):ℝ)+ε=(s:ℝ)+(1+ε) := by push_cast; ring
  rw [arity,exponent]
  exact ⟨C,cp,fun F geo B big ↦ by simpa only [pow_zero,mul_one] using bound F geo B big⟩

/-- For every noncubic fixed degree at least two the relative-height
bound holds for all integral projective varieties and all dimensions,
with one constant for a fixed field, embedding dimension, degree and ε. -/
theorem noncubicDimensionGrowth (K : Type) [Field K] [NumberField K]
    (N δ : ℕ) (degree : 2≤δ) (noncubic : δ≠3) (ε : ℝ) (pos : 0<ε) :
    ∃ C > (0:ℝ), ∀ (I : Ideal (Poly K (N+1))) (d : ℕ),
      IsProjectiveIdeal I → DimDegree I d δ → ∀ B ≥ (2:ℝ),
        CardBound (atHeight (idealPoints I) B) (C*B^((d:ℝ)+ε)) := by
  apply uniform_over_dimensions K N δ degree ε
  intro i
  by_cases zero : i.val=0
  · refine ⟨1,one_pos,?_⟩
    intro I prime hd B big
    have empty := zeroDimensional_noPoint I prime.2.1 (zero ▸ hd : DimDegree I 0 δ) degree
    have ball : atHeight (idealPoints I) B=∅ := by ext; simp [atHeight,empty]
    rw [ball]
    exact ⟨Set.finite_empty,by simp; positivity⟩
  apply projectiveBound_of_projection finiteProjection conjugateIntersection K N i.val δ degree ε pos
  by_cases two : δ=2
  · subst δ
    simpa only [show ((i.val+2:ℕ):ℝ)-2+ε=(i.val:ℝ)+ε by push_cast; ring] using quadrics K (i.val+2) ε pos
  exact fixedHigherDegreeHypersurfaceBounds_proved K i.val δ (by omega) (by omega) ε pos

end DimensionGrowth
