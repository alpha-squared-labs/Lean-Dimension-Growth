/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilCommonRadical
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilEffectivePresentation
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveWidthCount
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

/-! The remaining common-radical case of the regular quotient count in eight effective variables
in the original number-field lattice. Its only ambient vector dimensions are ten and eleven. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- On the essential six-space the general member is nonsingular
modulo the fixed radical of dimension one or two. -/
@[expose] def sixActiveRadical {k : Type} [Field k] (P : Pencil k 6) : Prop :=
  ∃ t : Vec k 2, t≠0 ∧ (P.matrix t).mulVecLin.ker=P.commonRadical ∧
    ((finrank k P.commonRadical=1 ∧ (P.matrix t).rank=5) ∨
     (finrank k P.commonRadical=2 ∧ (P.matrix t).rank=4))

/-- The original short-free boxes for positive common radicals in the regular quotient count in
eight effective variables. -/
abbrev sixActiveShortFreeCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10≤n → n≤11 →
      ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦ pencilCase F 6 sixActiveRadical ∧
        coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B))

/-- The original vertex induction preserves any condition on the same geometric
six-variable pencil. Only the low-coefficient short-free boxes in ten and eleven
coordinates have to be supplied. -/
theorem eightPencil_of_shortFreeBoxes (low : Claim.lowDimensionalCubics)
    (strong : Claim.strongCoefficientCutoff) (ind : Claim.fixedFamilyInduction) (boxes : Claim.boxesAndGrid)
    (K : Type) [Field K] [NumberField K] (cond : Pencil (Alg K) 6 → Prop)
    (localCount : ∀ n : ℕ, 10≤n → n≤11 → ∃ M ≥ (1:ℝ), withEpsilon K n (fun F B ↦
      pencilCase F 6 cond ∧ coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (M*B)))
    (n : ℕ) : withEpsilon K n (fun F _ ↦ pencilCase F 6 cond) := by
  have small (d : ℕ) (lo : 1≤d) (hi : d≤7) : withEpsilon K (d+2) (fun _ _ ↦ True) := fun ε hε ↦
    cubicEstimate_of_variety ((low K (d+1) ε hε).monoFamily (fun _ eq ↦ eq ▸ ⟨lo,hi⟩))
  by_cases below : n<8
  · intro ε _
    refine ⟨1,zero_lt_one,?_⟩
    rintro F _ _ _ ⟨_,rank,_⟩
    have := effective_le_variables F
    omega
  by_cases eight : n=8
  · subst n
    exact (small 6 (by decide) (by decide)).monoFamily fun _ _ _ _ ↦ trivial
  obtain ⟨a,rfl⟩ : ∃ a, n=8+a := ⟨n-8,by omega⟩
  let family := fun G : Poly K 8 ↦ pencilCase G 6 cond
  have lift := ind K 8 1 family (by decide) ((small 7 (by decide) le_rfl).monoFamily fun _ _ _ _ ↦ trivial)
  apply (lift ?_ a (by omega)).monoFamily
  · intro F _ _ caseF
    exact (pencilCase_effectivePresentation 6 cond F).mp caseF
  intro j hj
  let N := 8+j+1
  have hn : 10≤N := by dsimp [N]; omega
  by_cases above : 12≤N
  · obtain ⟨M,one,count⟩ := eightEffective_largeAmbient_shortFree boxes K N above
    refine ⟨M,zero_lt_one.trans_le one,((strong K N).union count).monoFamily ?_⟩
    rintro F B _ ⟨present,free⟩
    by_cases high : B^(19/25:ℝ)≤coeffHeight F
    · exact Or.inl ⟨by omega,high⟩
    obtain ⟨_,rank,_⟩ := (pencilCase_effectivePresentation 6 cond F).mpr present
    exact Or.inr ⟨rank,le_of_not_ge high,free⟩
  obtain ⟨M,one,count⟩ := localCount N hn (by omega)
  refine ⟨M,zero_lt_one.trans_le one,((strong K N).union count).monoFamily ?_⟩
  rintro F B _ ⟨present,free⟩
  by_cases high : B^(19/25:ℝ)≤coeffHeight F
  · exact Or.inl ⟨by omega,high⟩
  exact Or.inr ⟨(pencilCase_effectivePresentation 6 cond F).mpr present,le_of_not_ge high,free⟩

theorem eightRegularQuotient_of_activeCounts (six : Claim.sixVariableRegularPencil)
    (low : Claim.lowDimensionalCubics) (strong : Claim.strongCoefficientCutoff)
    (ind : Claim.fixedFamilyInduction) (boxes : Claim.boxesAndGrid)
    (active : sixActiveShortFreeCount) : Claim.eightVariableRegularQuotient := by
  intro K _ _ n
  refine eightPencil_of_shortFreeBoxes low strong ind boxes K Pencil.regularModRadical ?_ n
  intro N hn top
  obtain ⟨M,one,count⟩ := active K N hn top
  refine ⟨M,one,((six K N).union count).monoFamily ?_⟩
  rintro F B _ ⟨⟨P,eff,model,minimum,regular⟩,height,free⟩
  rcases P.six_regularRadical_alternatives minimum regular with nonsingular | radical
  · exact Or.inl ⟨P,eff,model,minimum,nonsingular⟩
  · exact Or.inr ⟨⟨P,eff,model,minimum,radical⟩,height,free⟩

end DimensionGrowth
