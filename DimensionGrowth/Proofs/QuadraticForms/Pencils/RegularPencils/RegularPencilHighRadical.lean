/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilPairCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FixedFamilies.UniqueCubicSpaceHeight
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.QuotientWeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights

/-! The remaining part of `Claim.eightVariableRegularQuotient` has a large descended common radical
in both possible ranks. The height constant and the radius for
excluding true vertices are chosen before the equation. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- After the divisor estimates in both ranks, only a radical of
height above a chosen multiple of B² remains in ten or eleven original
coordinates. Its tangent space and radical are taken over K. -/
abbrev sixActiveHighRadicalCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10≤n → n≤11 →
      ∃ C≥(1:ℝ), ∃ M≥(1:ℝ), withEpsilon K n (fun F B ↦ pencilCase F 6 sixActiveRadical ∧
        coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B) ∧ ∃ S A : Submodule K (Vec K n),
        finrank K S+2=n ∧ (∀ x∈baseSpace S, eval x (geometric F)=0) ∧
        (∀ U : Submodule (Alg K) (Vec (Alg K) n), n≤finrank (Alg K) U+2 →
          (∀ x∈U, eval x (geometric F)=0) → U=baseSpace S) ∧
        baseSpace A=pencilTangentRadical (geometric F) (baseSpace S) ∧
        kernelSpace F≤A ∧ (A : Set _)⊆singularCone F ∧
        (finrank K A+7=n ∨ finrank K A+6=n) ∧ C*B^2<planeHeight A)

/-- The positive-radical branch follows from coordinate-wise counts on the large descended common radicals. -/
theorem sixActive_of_highRadical (flag : Claim.divisibilityOnFlag) (lin : Claim.resultantCount)
    (boxes : Claim.boxesAndGrid)
    (remaining : sixActiveHighRadicalCount) : sixActiveShortFreeCount := by
  intro K _ _ n hn top
  obtain ⟨C,one,m,mOne,heavy⟩ := remaining K n hn top
  obtain ⟨p,pOne,pair⟩ := regularPencil_smallPairCount latticeMinima flag K n hn C one
  have line := eightVariable_singularLineCount quotientMonomials boxes latticeMinima lin K n hn C one
  let M := max m p
  have mRadius : m≤M := le_max_left ..
  have pRadius : p≤M := le_max_right ..
  refine ⟨M,mOne.trans mRadius,?_⟩
  intro η pos
  obtain ⟨D,hD,count⟩ := ((line.union pair).union heavy) η pos
  refine ⟨D,hD,?_⟩
  rintro F geo B big ⟨model,coeff,free⟩
  apply count F geo B big
  obtain ⟨S,sd,van,unique⟩ := sixActive_groundSpace F model
  obtain ⟨A,desc,vertices,sing,dims⟩ := sixActive_groundRadical_of_space F geo.1 model S sd van unique
  have smaller {r : ℝ} (bound : r≤M) : shortFree F (r*B) := by
    intro x hx
    exact free x ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans (mul_le_mul_of_nonneg_right bound (by linarith))⟩
  by_cases small : planeHeight A≤C*B^2
  · rcases dims with single | two
    · have original : shortFree F B := by simpa only [one_mul] using smaller (mOne.trans mRadius)
      exact Or.inl (Or.inl ⟨model.choose_spec.1,coeff,original,A,vertices,sing,single,small⟩)
    · have ground (x : Vec K n) (hx : x∈S) : eval x F=0 := by
        let ι := algebraMap K (Alg K)
        have up := van (extendVec ι x) (Submodule.subset_span ⟨x,hx,rfl⟩)
        exact ι.injective ((MvPolynomial.map_eval ι x F).trans (up.trans ι.map_zero.symm))
      exact Or.inl (Or.inr ⟨model.choose_spec.1,coeff,smaller pRadius,S,A,sd,ground,
        sixActive_groundSpace_transverse geo.1 model S sd van,pencilTangentRadical_ground_le F S A desc,
        vertices,two,small⟩)
  · exact Or.inr ⟨model,coeff,smaller mRadius,S,A,sd,van,unique,desc,vertices,sing,dims,lt_of_not_ge small⟩

theorem eightRegularQuotient_of_highRadical (six : Claim.sixVariableRegularPencil)
    (low : Claim.lowDimensionalCubics) (strong : Claim.strongCoefficientCutoff)
    (ind : Claim.fixedFamilyInduction) (flag : Claim.divisibilityOnFlag) (lin : Claim.resultantCount)
    (boxes : Claim.boxesAndGrid)
    (remaining : sixActiveHighRadicalCount) : Claim.eightVariableRegularQuotient :=
  eightRegularQuotient_of_activeCounts six low strong ind boxes (sixActive_of_highRadical flag lin boxes remaining)

end DimensionGrowth
