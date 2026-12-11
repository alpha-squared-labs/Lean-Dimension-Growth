/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.MaximalLinearConicHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineRadicalReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineRadicalAllHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineSurfaceReduction
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SevenOutputs.SevenOutputNonoppositeRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SevenOutputs.SevenOutputNonzeroCentre

/-! The number-field count for a maximal linear singular component uses epsilon estimates. A plane
in the base supplies a conic whose restrictions are all zero. Single
lines with at least six outputs are generically finite, and the
nongenerically finite five-output case is the counted radical model. -/

public noncomputable section
open Module Matrix
namespace DimensionGrowth

theorem quaternaryPlaneBase_conic {k : Type} [Field k] {f : ℕ} (M : NormalForms k 4 f)
    (plane : containsPlane M.base) : M.vanishesOnPlaneConic 3 := by
  obtain ⟨U,three,base⟩ := plane
  let E := (finBasisOfFinrankEq k U three).equivFun.symm
  let L := U.subtype.comp E.toLinearMap
  refine ⟨L,1,Subtype.val_injective.comp E.injective,Matrix.isSymm_one,by simp,fun i ↦ ?_⟩
  refine ⟨0,fun x ↦ ?_⟩
  rw [zero_mul]
  exact congrFun (quaternaryBaseLine_values M U base (L x) (E x).property) i

/-- The part of the finite-base estimate reached from a maximal
linear component of singular codimension three. -/
abbrev maximalLinearFiniteEpsilon : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
  withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ withNormal F 4
    (fun f M ↦ 4≤f ∧ f≠6 ∧ M.base.Finite))

/-- The line with isolated points or the generically finite single line,
after the small-effective cubic count. -/
abbrev maximalLinearLinePointsEpsilon : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
  withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ withNormal F 4
    (fun f M ↦ 4≤f ∧ f≤5 ∧ (lineAndPoints M.base ∨ (singleLine M.base ∧ M.genericallyFinite))))

/-- Only a four-output single line with surface image is needed from `Claim.singleLineSurfaceImage`. -/
abbrev maximalLinearSingleSurfaceEpsilon : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
  withEpsilon K n (fun F _ ↦ singularCodim F 3 ∧ geomNormal F 4 4
    (fun M ↦ singleLine M.base ∧ affineDim (Set.range M.mapValue)=3))

private theorem normal_to_maximal {K : Type} [Field K] [NumberField K] {n f : ℕ} {F : Poly K n}
    (cod : singularCodim F 3) (four : 4≤f) (M : NormalForms (Alg K) 4 f) (model : M.hasModel (geometric F)) :
    4<n ∧ singularCodim F 3 ∧ spanCase F 4 := by
  have rank := BinaryOutputCoordinates.quaternaryNormal_effective_of_singularCodim cod M model
  have size := effective_le_variables F
  exact ⟨by omega,cod,quaternaryNormal_spanCase (by omega) cod M model⟩

private theorem conicLower {k : Type} [Field k] {f a b : ℕ} {M : NormalForms k 4 f}
    (le : a≤b) : M.vanishesOnPlaneConic b → M.vanishesOnPlaneConic a := by
  rintro ⟨L,A,inj,sym,rank,res⟩
  exact ⟨L,A,inj,sym,le.trans rank,res⟩

private theorem highOutputLine {k : Type} [Field k] [Infinite k] {f : ℕ} (M : NormalForms k 4 f)
    (high : 7≤f) (U : Submodule k (Vec k 4)) (two : finrank k U=2) (base : linearPoints U⊆M.base) :
    f=7 ∧ singleLine M.base := by
  let grid := (Finset.range 3).map (Infinite.natEmbedding k)
  obtain ⟨e,A,sur,dim,frame,out⟩ := quaternary_baseLine_quotient_of_grid grid (by simp [grid]) M U two base
  have eq : f=7 := by omega
  subst f
  refine ⟨rfl,U,two,Set.Subset.antisymm ?_ base⟩
  intro p hp
  obtain ⟨z,hz⟩ := e.surjective p.rep
  have zero : A (baseLineQuadraticValue z)=0 := (out z).symm.trans (hz ▸ hp)
  have axes := (baseLineQuadraticValue_zero z).mp (A.injective_iff_surjective.mpr sur (zero.trans A.map_zero.symm))
  have read : baseLineCoordinates k ![z 2,z 3]=z := by
    funext i; fin_cases i <;> simp [baseLineCoordinates,axes.1,axes.2]
  change p.rep∈U
  rw [←hz,←read]
  exact frame _

private theorem sevenOutputLine_count (K : Type) [Field K] [NumberField K] (n : ℕ) :
    withEpsilon K n (fun F _ ↦ geomNormal F 4 7 (fun M ↦ singleLine M.base)) := by
  apply (sevenOutput_singleLine_sharp_proved K n).withEpsilon.monoFamily
  rintro F _ _ ⟨M,model,line⟩
  refine ⟨M,model,line,sixOrMore_singleLine_genericallyFinite M (by decide) line,fun y ny ↦ ?_⟩
  let grid := (Finset.range 3).map (Infinite.natEmbedding (Alg K))
  have finite : (M.fiber y).Finite := by
    rcases (M.fiber y).eq_empty_or_nonempty with empty|⟨x,hx⟩
    · rw [empty]; exact Set.finite_empty
    · rw [sevenOutput_nonzeroFibre_sign grid (by simp [grid]) M line y ny x hx]
      exact Set.toFinite _
  exact (affineDim_le_of_dimAtMost (d:=0) (dimAtMost_zero_of_finite finite)).trans (by decide)

/-- Exact number-field reduction of `Claim.maximalLinearComponent` using the independent epsilon
estimate on skew lines and five-output plane conics. -/
theorem maximalLinearComponent_iff_epsilonParents_of_counts (small : Claim.basesThroughFive)
    (seven : Claim.cubicSevenfolds) (six : Claim.geometricSingularPlane)
    (skew : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),withEpsilon K n
      (fun F _ ↦ geomNormal F 4 4 (fun Q ↦ twoSkew Q.base) ∨ geomNormal F 4 5 (fun Q ↦ Q.vanishesOnPlaneConic 1))) :
    Claim.maximalLinearComponent ↔ maximalLinearFiniteEpsilon ∧ maximalLinearLinePointsEpsilon ∧
      maximalLinearSingleSurfaceEpsilon ∧
        ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),10≤n → n≤11 → fourOutputConicMiddle K n := by
  constructor
  · intro claim
    refine ⟨?_,?_,?_,(fourOutputConic_iff_middle seven).mp ?_⟩
    · intro K _ _ n
      apply (claim K n).monoFamily
      rintro F _ _ ⟨cod,_,M,model,lo,_⟩
      exact normal_to_maximal cod lo M model
    · intro K _ _ n
      apply (claim K n).monoFamily
      rintro F _ _ ⟨cod,_,M,model,lo,_⟩
      exact normal_to_maximal cod lo M model
    · intro K _ _ n
      apply (claim K n).monoFamily
      rintro F _ _ ⟨cod,M,model,_⟩
      exact normal_to_maximal cod le_rfl M model
    · intro K _ _ n
      apply (claim K n).monoFamily
      rintro F _ _ ⟨cod,M,model,_⟩
      exact normal_to_maximal cod le_rfl M model
  rintro ⟨finite,points,surface,middle⟩ K _ _ n
  have conic := (fourOutputConic_iff_middle seven).mpr middle K n
  have radical := fiveSingleLineRadical_allHeights_of_seven seven K n
  apply (((small K n).union (((six K n).withEpsilon).union (sevenOutputLine_count K n))).union (((finite K n).union (points K n)).union
    (((surface K n).union radical).union ((skew K n).union conic)))).monoFamily
  rintro F _ geo ⟨_,cod,span⟩
  obtain ⟨f,M,model,rank⟩ := maximalLinear_normalModel geo cod span
  by_cases low : f≤3
  · exact Or.inl (Or.inl (by omega))
  have lo : 4≤f := by omega
  by_cases sixEq : f=6
  · subst f
    exact Or.inl (Or.inr (Or.inl ⟨M,model,trivial⟩))
  by_cases high : 7≤f
  · by_cases fin : M.base.Finite
    · exact Or.inr (Or.inl (Or.inl ⟨cod,f,M,model,lo,sixEq,fin⟩))
    obtain ⟨U,two,base,_⟩ := manyQuaternary_infiniteBase_offLine (M:=M) (by omega) fin
    obtain ⟨rfl,line⟩ := highOutputLine M high U two base
    exact Or.inl (Or.inr (Or.inr ⟨M,model,line⟩))
  right
  have hi : f≤5 := by omega
  have mark (h : M.vanishesOnPlaneConic 2) :
      (geomNormal F 4 4 (fun Q ↦ twoSkew Q.base) ∨ geomNormal F 4 5 (fun Q ↦ Q.vanishesOnPlaneConic 1)) ∨
        fourOutputConicFamily F := by
    rcases (show f=4 ∨ f=5 by omega) with rfl|rfl
    · exact Or.inr ⟨cod,M,model,h⟩
    · exact Or.inl (Or.inr ⟨M,model,conicLower (by decide) h⟩)
  rcases quaternaryBase_classification M lo with h|h|h|h|⟨rfl,h⟩|h
  · exact Or.inl (Or.inl ⟨cod,f,M,model,lo,sixEq,h⟩)
  · exact Or.inr (Or.inr (mark (conicLower (by decide) (quaternaryPlaneBase_conic M h))))
  · by_cases gen : M.genericallyFinite
    · exact Or.inl (Or.inr ⟨cod,f,M,model,lo,hi,Or.inr ⟨h,gen⟩⟩)
    rcases (show f=4 ∨ f=5 by omega) with rfl|rfl
    · exact Or.inr (Or.inl (Or.inl ⟨cod,M,model,h,fourOutput_smallImage_surface M gen⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨cod,fiveSingleLine_radicalModel cod M model h gen⟩))
  · exact Or.inl (Or.inr ⟨cod,f,M,model,lo,hi,Or.inl h⟩)
  · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨M,model,h⟩)))
  · exact Or.inr (Or.inr (mark h))

end DimensionGrowth
