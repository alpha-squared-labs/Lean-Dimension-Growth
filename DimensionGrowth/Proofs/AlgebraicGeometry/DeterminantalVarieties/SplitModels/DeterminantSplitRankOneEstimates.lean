/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankOnePairs
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitFullRank

/-! The rank-one double-transform estimates in the original split
coordinate frame, for rank pairs (1,1), (1,3) and (3,1). -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

theorem determinantSplit_pairLeft (ψ : AddChar k ℂ) (G H A : Mat k 3) (unit : IsUnit G.det) :
    determinantSplitPair ψ (G*H) A=determinantSplitPair ψ H (A*G) := by
  let e : Mat k 3 ≃ Mat k 3 := {
    toFun := (G*·)
    invFun := (G⁻¹*·)
    left_inv X := by dsimp; rw [←mul_assoc,Matrix.nonsing_inv_mul _ unit,one_mul]
    right_inv X := by dsimp; rw [←mul_assoc,Matrix.mul_nonsing_inv _ unit,one_mul] }
  have scale (X : Mat k 3) : determinantSplitCentered (G*X)=determinantSplitCentered X := by
    simp [determinantSplitCentered,det_mul,unit.ne_zero]
  unfold determinantSplitPair
  rw [←Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  change determinantSplitCentered (G*X+G*H)*determinantSplitCentered (G*X)*ψ ((A*(G*X)).trace)=_
  rw [←Matrix.mul_add,scale,scale,Matrix.mul_assoc A G X]

theorem determinantSplit_rankOneStrata (ψ : AddChar k ℂ) (nt : ψ≠1) (H A : Mat k 3)
    (ranks : (H.rank=1 ∧ A.rank=1) ∨ (H.rank=1 ∧ IsUnit A.det) ∨ (IsUnit H.det ∧ A.rank=1)) :
    ‖determinantSplitPair ψ H A‖≤36*(Fintype.card k:ℝ)^(if H.rank=1 ∧ A.rank=1 then 6 else 4 : ℕ) := by
  rcases ranks with both|⟨one,unit⟩|⟨unit,one⟩
  · rw [ite_eq_left both]
    exact (determinantSplit_rankOnePairBound ψ nt H A both.1 both.2).trans (by gcongr; norm_num)
  · have off : ¬(H.rank=1 ∧ A.rank=1) := fun h ↦ unit.ne_zero ((determinantSplit_singularRank _).mpr (by omega))
    have eq := determinantSplit_pairLeft ψ A H 1 unit
    rw [one_mul] at eq
    rw [ite_eq_right off,←eq]
    exact (determinantSplit_unitRankOneBounds ψ nt (A*H) ((rank_mul_eq_right_of_isUnit_det A H unit).trans one)).2
  · have off : ¬(H.rank=1 ∧ A.rank=1) := fun h ↦ unit.ne_zero ((determinantSplit_singularRank _).mpr (by omega))
    rw [ite_eq_right off,determinantSplit_pairNormalize ψ H A unit]
    exact (determinantSplit_unitRankOneBounds ψ nt (A*H) ((rank_mul_eq_left_of_isUnit_det H A unit).trans one)).1

theorem matrixPresentation_splitRankOneEstimate {E : Type} [Field E] [Fintype E] [Algebra k E]
    (degree : finrank k E=1) (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3)
    (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k 9) (A : Mat E 3)
    (trace : ∀ x,algebraMap k E (dot l x)=(A*U x).trace)
    (ranks : ((U h).rank=1 ∧ A.rank=1) ∨ ((U h).rank=1 ∧ IsUnit A.det) ∨ (IsUnit (U h).det ∧ A.rank=1)) :
    ‖correlationFT ψ (centered F Set.univ) h l‖≤36*(residueSize k^3+
      ∑ i ∈ Finset.Icc 4 7,if detExceptional i (U h) A then residueSize k^i else 0) := by
  obtain ⟨e⟩ := (Module.nonempty_algEquiv_iff_finrank_eq_one (R:=k) (S:=E)).mpr degree
  let ψ' := ψ.compAddMonoidHom e.symm.toRingEquiv.toAddEquiv.toAddMonoidHom
  have nt' : ψ'≠1 := fun eq ↦ nt <| DFunLike.ext _ _ fun x ↦ by
    simpa [ψ'] using DFunLike.congr_fun eq (e x)
  let q := residueSize k
  let j : ℕ := if (U h).rank=1 ∧ A.rank=1 then 6 else 4
  let row (i : ℕ) : ℝ := if detExceptional i (U h) A then q^i else 0
  have size : Fintype.card E=Fintype.card k := Fintype.card_congr e.toEquiv.symm
  have mem : j∈Finset.Icc 4 7 := by dsimp only [j]; split_ifs <;> decide
  have ex : detExceptional j (U h) A := by
    dsimp only [j]
    split_ifs with both
    · exact Or.inr (Or.inl ⟨both.2,Or.inl both.1⟩)
    · apply Or.inl
      rcases ranks with r|r|r
      · exact (both r).elim
      · exact mul_eq_zero.mpr (Or.inr ((determinantSplit_singularRank _).mpr (by omega)))
      · exact mul_eq_zero.mpr (Or.inl ((determinantSplit_singularRank _).mpr (by omega)))
  have nn (i : ℕ) (_ : i∈Finset.Icc 4 7) : 0≤row i := by dsimp only [row,q,residueSize]; split_ifs <;> positivity
  have budget := Finset.single_le_sum (f:=row) nn mem
  rw [show row j=q^j from ite_eq_left ex] at budget
  rw [matrixPresentation_splitPair degree e F U pres ψ h l A trace]
  have bound := determinantSplit_rankOneStrata ψ' nt' (U h) A ranks
  rw [size] at bound
  apply bound.trans
  change 36*q^j≤36*(q^3+∑ i ∈ Finset.Icc 4 7,row i)
  gcongr
  exact budget.trans (le_add_of_nonneg_left (by dsimp only [q,residueSize]; positivity))

end DimensionGrowth
