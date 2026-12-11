/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightDoubleBoundary
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.SortedWeightRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.SmallSectionVertexProjective
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.IndependentInvariantDirections
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual

/-! A weighted hyperplane section with three effective translation directions.
Taking the inverse image gives five original directions in ten variables. -/
public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

/-- For three heavy directions the hyperplane x₀=0 acquires a vertex:
every cubic monomial involving any heavy direction is divisible by x₀. -/
theorem eightWeight_invariantFiveRows (K : Type) [Field K] [NumberField K] (A : ℝ) (one : 1≤A) :
    ∃ D≥(1:ℝ),∀ {F : Poly K 10} {G : Poly K 8} {w : Vec ℝ 8}, geoForm 3 F → quotientFrame F A G w →
      1<2*w (Tuple.sort w 1)+w (Tuple.sort w 5) →
      (∑ i : Fin 5,w (Tuple.sort w (i.castAdd 3)))≤2 →
      ∃ H E : Submodule K (Vec K 10), invariantSection F H E ∧ finrank K E=5 ∧
        planeHeight E≤D*(coeffHeight F)^2 := by
  obtain ⟨D,du,prices⟩ := sortedRows_ker_price K 10 8 5 (by decide) A 2 one (by norm_num)
  refine ⟨D,du,?_⟩
  rintro F G w geo ⟨L,sur,values,weights,_,box⟩ heavy cost
  obtain ⟨dim,ht⟩ := prices F L w sur box cost
  exact ⟨_,_,sortedRows_invariantSection (s:=6) (m:=5) (by decide) (by decide) F G w L sur geo values weights heavy,
    by omega,by simpa using ht⟩

/-- The invariant five-space gives the desired count in the entire original
short-free coefficient range whenever the five-row weight fits. -/
theorem eightWeight_invariantFiveCount (K : Type) [Field K] [NumberField K] (A : ℝ) (one : 1≤A) :
    ∃ M≥(1:ℝ),withEpsilon K 10 (fun F B ↦ ¬singularCodim F 1 ∧ coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B) ∧
      ∃ (G : Poly K 8) (w : Vec ℝ 8),quotientFrame F A G w ∧ 1<2*w (Tuple.sort w 1)+w (Tuple.sort w 5) ∧
        (∑ i : Fin 5,w (Tuple.sort w (i.castAdd 3)))≤2) := by
  obtain ⟨D,du,invariant⟩ := eightWeight_invariantFiveRows K A one
  obtain ⟨M,mu,count⟩ := smallInvariantSection_projective invariantVertexSmallHeight_proved K 10 D du
  refine ⟨M,mu,fun ε pos ↦ ?_⟩
  obtain ⟨C,cp,points⟩ := count ε pos
  refine ⟨C,cp,?_⟩
  rintro F geo B two ⟨normal,height,free,G,w,frame,heavy,budget⟩
  obtain ⟨H,E,inv,dim,small⟩ := invariant geo frame heavy budget
  refine points F geo B two ⟨normal,height,free,H,E,inv,by omega,small.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans du))⟩
  rw [dim]
  calc (coeffHeight F)^2 ≤ (B^(19/25:ℝ))^2 := pow_le_pow_left₀ (Height.mulHeight_pos _).le height _
       _ = B^((19/25:ℝ)*2) := by rw [←Real.rpow_natCast (B^(19/25:ℝ)) 2,←Real.rpow_mul (by linarith : 0≤B)];norm_num
       _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

end DimensionGrowth
