/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineBaseRankCriterion
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineFiniteLevelCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.OutputSystems.SingleLineFourMiddle
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineMiddle
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveComponents

/-! Rank-one points on the geometric base in the remaining four- and
five-output boxes over the original number field. -/
public noncomputable section
namespace DimensionGrowth

@[expose] def singleLineRankOneModel {K : Type} [Field K] {n : ℕ} (f : ℕ) (F : Poly K n) : Prop :=
  geomNormal F 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧
    (∀ y ≠ 0, affineDim (M.fiber y) ≤ 1) ∧ ∃ p ≠ 0, M.mapValue p = 0 ∧ (jacobian M.outputs p).rank = 1)

/-- This condition uses only the base line and its transverse differential. -/
@[expose] def singleLineFullBaseRankModel {K : Type} [Field K] {n : ℕ} (f : ℕ) (F : Poly K n) : Prop :=
  geomNormal F 4 f (fun M ↦ singleLine M.base ∧
    ∀ p ≠ 0, M.mapValue p = 0 → 2 ≤ (jacobian M.outputs p).rank)

/-- A nonzero output coordinate gives a nonempty principal open for
generic finiteness once all nonzero fibres are finite. -/
theorem singleLine_fullBaseRank_iff_finiteModel {K : Type} [Field K] [CharZero K]
    {n f : ℕ} (j : Fin f) (F : Poly K n) :
    singleLineFullBaseRankModel f F ↔ singleLineBoundedFibreModel f 0 F := by
  constructor
  · rintro ⟨M,shape,line,rank⟩
    have finite := (singleLine_finiteLevels_iff_baseRank M line (by norm_num)).mpr rank
    have active : ∃ x, M.mapValue x j ≠ 0 := by
      by_contra! van
      exact M.independent.ne_zero j (MvPolynomial.funext fun x ↦ (van x).trans (map_zero _).symm)
    obtain ⟨x,nx⟩ := active
    have gen : M.genericallyFinite := by
      refine ⟨MvPolynomial.X j,⟨x,by simpa using nx⟩,fun y ny ↦ finite y ?_⟩
      rintro rfl
      simp at ny
    exact ⟨M,shape,line,gen,fun y ny ↦ affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (finite y ny))⟩
  rintro ⟨M,shape,line,_,cap⟩
  have finite (y) (ny : y ≠ 0) := fourPolar_finite_of_dimZero (M.fiber y)
    (dimAtMost_of_affineDim_le _ (cap y ny))
  exact ⟨M,shape,line,(singleLine_finiteLevels_iff_baseRank M line (by norm_num)).mp finite⟩

private theorem forget_rankOne {K : Type} [Field K] {n f : ℕ} {F : Poly K n}
    (model : singleLineRankOneModel f F) : singleLineSmallFibreModel f F := by
  obtain ⟨M,shape,line,gen,small,_⟩ := model
  exact ⟨M,shape,line,gen,small⟩

private theorem finite_or_rankOne {K : Type} [Field K] [CharZero K] {n f : ℕ} {F : Poly K n}
    (model : singleLineSmallFibreModel f F) :
    singleLineBoundedFibreModel f 0 F ∨ singleLineRankOneModel f F := by
  obtain ⟨M,shape,line,gen,small⟩ := model
  rcases singleLine_finite_or_rankOne M line (by norm_num) gen small with finite | one
  · exact Or.inl ⟨M,shape,line,gen,fun y ny ↦ affineDim_le_of_dimAtMost
      (dimAtMost_zero_of_finite (finite y ny))⟩
  · exact Or.inr ⟨M,shape,line,gen,small,one⟩

theorem singleLineFourTenCount_iff_rankOne (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] : singleLineFourTenCount K ↔
      ∃ M ≥ (1:ℝ), withEpsilon K 10 (fun F B ↦ singleLineRankOneModel 4 F ∧
        B^(4/7:ℝ) < coeffHeight F ∧ coeffHeight F < B^(19/25:ℝ) ∧ shortFree F (M*B)) := by
  constructor
  · rintro ⟨M,one,count⟩
    exact ⟨M,one,count.monoFamily fun _ _ _ h ↦ ⟨forget_rankOne h.1,h.2⟩⟩
  rintro ⟨M,one,count⟩
  have finite := singleLine_finiteLevels_allHeights_of_seven seven 4 (by decide) (by decide) K 10
  exact ⟨M,one,(finite.union count).monoFamily fun _ _ _ h ↦
    (finite_or_rankOne h.1).imp id (fun model ↦ ⟨model,h.2⟩)⟩

theorem fiveSingleLineMiddleCount_iff_rankOne (seven : Claim.cubicSevenfolds)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    fiveSingleLineMiddleCount K n fiveSingleLineFiniteLevels 4 ↔
      fiveSingleLineMiddleCount K n (singleLineRankOneModel 5) 4 := by
  constructor
  · rintro ⟨M,one,count⟩
    exact ⟨M,one,count.monoFamily fun _ _ _ h ↦ ⟨h.1,forget_rankOne h.2.1,h.2.2⟩⟩
  rintro ⟨M,one,count⟩
  have finite := singleLine_finiteLevels_allHeights_of_seven seven 5 (by decide) (by decide) K n
  exact ⟨M,one,(finite.union count).monoFamily fun _ _ _ h ↦
    (finite_or_rankOne h.2.1).imp id (fun model ↦ ⟨h.1,model,h.2.2⟩)⟩

end DimensionGrowth
