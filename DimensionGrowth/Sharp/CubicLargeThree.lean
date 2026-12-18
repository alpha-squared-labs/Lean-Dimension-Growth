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

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.MaximalLinearEpsilonParents
public import DimensionGrowth.Sharp.CubicLargeQuadric
public import DimensionGrowth.Sharp.CubicPolarFive
public import DimensionGrowth.Sharp.CubicHyperplaneSpan
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.LargeCodimensionTwoSpan
import DimensionGrowth.Results
import Mathlib.Tactic

/-! Exact endpoint. Adapted from MaximalLinearEpsilonParents. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth
open SharpHeavy SharpEight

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
    sharp K n (fun F _ ↦ geomNormal F 4 7 (fun M ↦ singleLine M.base)) := by
  apply restrict (Result.singleLineSmallFibers K n).2
  rintro F _ _ ⟨M,model,line⟩
  refine ⟨7,M,model,by decide,by decide,line,sixOrMore_singleLine_genericallyFinite M (by decide) line,fun y ny ↦ ?_⟩
  let grid := (Finset.range 3).map (Infinite.natEmbedding (Alg K))
  have finite : (M.fiber y).Finite := by
    rcases (M.fiber y).eq_empty_or_nonempty with empty|⟨x,hx⟩
    · rw [empty]; exact Set.finite_empty
    · rw [sevenOutput_nonzeroFibre_sign grid (by simp [grid]) M line y ny x hx]
      exact Set.toFinite _
  exact (affineDim_le_of_dimAtMost (d:=0) (dimAtMost_zero_of_finite finite)).trans (by decide)

def Claim.cubicLargeLinear : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
    sharp K n (fun F _ ↦ 10 ≤ effective F ∧ singularCodim F 3 ∧ spanCase F 4)

theorem Result.cubicLargeLinear : Claim.cubicLargeLinear := by
  intro K _ _ n
  apply restrict (join (geometricSingularPlane K n)
    (join (finiteFourNormalBase K n).2 (sevenOutputLine_count K n)))
  rintro F _ geo ⟨eff,cod,span⟩
  obtain ⟨f,M,model,rank⟩ := maximalLinear_normalModel geo cod span
  by_cases six : f=6
  · subst f
    exact Or.inl ⟨M,model,trivial⟩
  by_cases fin : M.base.Finite
  · exact Or.inr (Or.inl ⟨f,M,model,by omega,fin⟩)
  obtain ⟨U,two,base,_⟩ := manyQuaternary_infiniteBase_offLine (M:=M) (by omega) fin
  obtain ⟨rfl,line⟩ := highOutputLine M (by omega) U two base
  exact Or.inr (Or.inr ⟨M,model,line⟩)

def Claim.cubicLargeThree : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n →
    sharp K n (fun F _ ↦ 10 ≤ effective F ∧ singularCodim F 3)

theorem Result.cubicLargeThree : Claim.cubicLargeThree := by
  intro K _ _ n hn
  apply restrict (join (join (cubicAmbientSpan K n (by omega)) (cubicHyperplaneSpan K n (by omega)))
    (join (movingRadicals K n).2 (join (cubicLargeQuadric K n (by omega)) (cubicLargeLinear K n))))
  rintro F _ geo ⟨eff,cod⟩
  obtain ⟨⟨j,le,span⟩,quad,_⟩ := possibleSpans K n F hn (by omega) geo cod
  interval_cases j
  · exact Or.inl (Or.inl ⟨cod,span⟩)
  · exact Or.inl (Or.inr ⟨cod,span⟩)
  · obtain ⟨m,P,width,model,rank,_⟩ := codimensionTwoSpan_pencilCase quadraticIdealOfSpan geo cod span
    exact Or.inr (Or.inl ⟨m,by omega,P,width,model,rank,trivial⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨eff,cod,quad span⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨eff,cod,span⟩))

end DimensionGrowth
