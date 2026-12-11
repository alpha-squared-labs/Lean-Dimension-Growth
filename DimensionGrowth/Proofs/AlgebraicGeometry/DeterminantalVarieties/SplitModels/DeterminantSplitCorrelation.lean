/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoBudget
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitZero
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! The split case of `Claim.matrixCorrelation` for every finite field, every nonzero
shift and every trace frequency in the original nine coordinates. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

/-- Constant 54 works uniformly over all finite fields and all
degree-one presentations, including the singular rank strata. -/
theorem matrixPresentation_splitCorrelationEstimate (degree : finrank k E=1) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ)
    (h l : Vec k 9) (A : Mat E 3) (nt : ψ≠1) (hnz : h≠0)
    (trace : ∀ x,algebraMap k E (dot l x)=(A*U x).trace) :
    ‖correlationFT ψ (centered F Set.univ) h l‖≤54*(residueSize k^3+
      ∑ i ∈ Finset.Icc 4 7,if detExceptional i (U h) A then residueSize k^i else 0) := by
  let H := U h
  let budget (M : Mat E 3) := residueSize k^3+
    ∑ i ∈ Finset.Icc 4 7,if detExceptional i H M then residueSize k^i else 0
  have nn (M : Mat E 3) : 0≤budget M := by
    apply add_nonneg (by dsimp only [residueSize]; positivity)
    exact Finset.sum_nonneg fun i _ ↦ by dsimp only [residueSize]; split_ifs <;> positivity
  change ‖correlationFT ψ (centered F Set.univ) h l‖≤54*budget A
  by_cases az : A=0
  · subst A
    apply (matrixPresentation_splitZeroEstimate degree F U pres ψ h l nt hnz trace).trans
    change budget 0≤54*budget 0
    linarith [nn 0]
  have hz : H≠0 := fun z ↦ hnz (pres.1 (z.trans U.map_zero.symm))
  by_cases two : H.rank=2 ∨ A.rank=2
  · obtain ⟨e⟩ := (Module.nonempty_algEquiv_iff_finrank_eq_one (R:=k) (S:=E)).mpr degree
    let χ := ψ.compAddMonoidHom e.symm.toRingEquiv.toAddEquiv.toAddMonoidHom
    have nz : χ≠1 := fun eq ↦ nt <| DFunLike.ext _ _ fun x ↦ by
      simpa [χ] using DFunLike.congr_fun eq (e x)
    have size : residueSize E=residueSize k := by
      unfold residueSize
      rw [Fintype.card_congr e.toEquiv.symm]
    rw [matrixPresentation_splitPair degree e F U pres ψ h l A trace]
    simpa only [budget,←size,H,χ] using determinantSplit_rankTwoBudget χ nz H A hz az two
  have dichotomy (X : Mat E 3) (nz : X≠0) (off : X.rank≠2) : X.rank=1 ∨ IsUnit X.det := by
    have pos : 1≤X.rank := Nat.le_of_not_gt (fun lt ↦ nz ((determinantFrame_rankLtOne X).mp lt))
    by_cases one : X.rank=1
    · exact Or.inl one
    · exact Or.inr (isUnit_iff_ne_zero.mpr (mt (determinantSplit_singularRank X).mp (by omega)))
  have h := dichotomy H hz (mt Or.inl two)
  have a := dichotomy A az (mt Or.inr two)
  by_cases both : IsUnit H.det ∧ IsUnit A.det
  · apply (matrixPresentation_splitFullRankEstimate degree F U pres ψ nt _ l A trace both.1 both.2).trans
    exact mul_le_mul_of_nonneg_right (by norm_num : (20:ℝ)≤54) (nn A)
  have one : (H.rank=1 ∧ A.rank=1) ∨ (H.rank=1 ∧ IsUnit A.det) ∨ (IsUnit H.det ∧ A.rank=1) := by tauto
  apply (matrixPresentation_splitRankOneEstimate degree F U pres ψ nt _ l A trace one).trans
  exact mul_le_mul_of_nonneg_right (by norm_num : (36:ℝ)≤54) (nn A)

end DimensionGrowth
