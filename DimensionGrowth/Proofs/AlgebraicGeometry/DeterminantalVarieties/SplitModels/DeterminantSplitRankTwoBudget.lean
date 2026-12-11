/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoPairs
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankOneEstimates
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! Comparison of the reciprocal rank-two bounds on the exceptional strata. At ranks `(2,2)` the
reverse scalar-compression condition also belongs to the level-five locus. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

omit [Fintype k] in
theorem determinantSplit_reverseCompression (H A : Mat k 3) (hr : H.rank=2) (ar : A.rank=2)
    (reverse : ∃ c : k,A*H*A=c • A) : (∃ c : k,H*A*H=c • H) ∨ ((A*H).rank≤1 ∧ (A*H).trace=0) := by
  obtain ⟨c,eq⟩ := reverse
  by_cases cz : c=0
  · rw [cz,zero_smul] at eq
    have square : (A*H)*(A*H)=0 := by rw [←Matrix.mul_assoc (A*H),eq,zero_mul]
    have dim := Matrix.rank_add_rank_le_card_of_mul_eq_zero square
    rw [Fintype.card_fin] at dim
    have nil : IsNilpotent (A*H) := ⟨2,by rwa [pow_two]⟩
    exact Or.inr ⟨by omega,isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent nil)⟩
  have lower := Matrix.rank_mul_le_right A (H*A)
  rw [←Matrix.mul_assoc,eq,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero cz),ar] at lower
  have upper := Matrix.rank_mul_le_left H A
  have dim : (H*A).rank=H.rank := by omega
  have inc : (H*A).mulVecLin.range≤H.mulVecLin.range := by
    rw [Matrix.mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _
  have same := Submodule.eq_of_le_of_finrank_le inc (by simp only [finrank_range_mulVecLin,dim,le_refl])
  have square : (H*A)*(H*A)=c • (H*A) := by
    rw [Matrix.mul_assoc H A,←Matrix.mul_assoc A H A,eq,Matrix.mul_smul]
  refine Or.inl ⟨c,Matrix.mulVecLin_injective (LinearMap.ext fun x ↦ ?_)⟩
  obtain ⟨y,hy⟩ := (show H.mulVecLin x∈(H*A).mulVecLin.range from same ▸ H.mulVecLin.mem_range_self x)
  change (H*A) *ᵥ y=H *ᵥ x at hy
  change ((H*A)*H) *ᵥ x=(c • H) *ᵥ x
  rw [←mulVec_mulVec,smul_mulVec,←hy,mulVec_mulVec,square,smul_mulVec]

omit [Fintype k] in
theorem determinantSplit_quadraticNoncyclic (J : Mat k 3) (quad : ∃ c : k,J^2=c • J) :
    ¬LinearIndependent k (![1,J,J^2] : Fin 3 → Mat k 3) := by
  obtain ⟨c,eq⟩ := quad
  intro ind
  let a : Fin 3 → k := ![0,-c,1]
  have rel : ∑ i,a i • (![1,J,J^2] : Fin 3 → Mat k 3) i=0 := by simp [a,Fin.sum_univ_three,eq]
  simpa [a] using Fintype.linearIndependent_iff.mp ind a rel 2

theorem determinantSplit_rankTwoBudget (ψ : AddChar k ℂ) (nt : ψ≠1) (H A : Mat k 3) (hn : H≠0) (an : A≠0)
    (rank : H.rank=2 ∨ A.rank=2) :
    ‖determinantSplitPair ψ H A‖≤54*(residueSize k^3+
      ∑ i ∈ Finset.Icc 4 7,if detExceptional i H A then residueSize k^i else 0) := by
  let q := residueSize k
  let row (i : ℕ) : ℝ := if detExceptional i H A then q^i else 0
  have nn (i : ℕ) (_ : i∈Finset.Icc 4 7) : 0≤row i := by dsimp only [row,q,residueSize]; split_ifs <;> positivity
  have cover (i : ℕ) (c : ℝ) (lc : c≤54) (mem : i∈Finset.Icc 4 7) (ex : detExceptional i H A)
      (b : ‖determinantSplitPair ψ H A‖≤c*q^i) :
      ‖determinantSplitPair ψ H A‖≤54*(q^3+∑ j ∈ Finset.Icc 4 7,row j) := by
    have one := Finset.single_le_sum (f:=row) nn mem
    rw [show row i=q^i from ite_eq_left ex] at one
    have budget : q^i≤q^3+∑ j ∈ Finset.Icc 4 7,row j :=
      one.trans (le_add_of_nonneg_left (by dsimp [q,residueSize]; positivity))
    exact b.trans (mul_le_mul lc budget (by dsimp [q,residueSize]; positivity) (by norm_num))
  have base : detExceptional 4 H A := Or.inl (by
    rcases rank with hh|aa
    · exact mul_eq_zero.mpr (Or.inr ((determinantSplit_singularRank _).mpr (by omega)))
    · exact mul_eq_zero.mpr (Or.inl ((determinantSplit_singularRank _).mpr (by omega))))
  have other (X : Mat k 3) (nz : X≠0) (off : X.rank≠2) : X.rank=1 ∨ IsUnit X.det := by
    have pos : 1≤X.rank := Nat.le_of_not_gt (fun lt ↦ nz ((determinantFrame_rankLtOne X).mp lt))
    by_cases one : X.rank=1
    · exact Or.inl one
    · exact Or.inr (isUnit_iff_ne_zero.mpr (mt (determinantSplit_singularRank X).mp (by omega)))
  change ‖determinantSplitPair ψ H A‖≤54*(q^3+∑ i ∈ Finset.Icc 4 7,row i)
  by_cases hh : H.rank=2
  · by_cases aa : A.rank=2
    · have b := determinantSplit_twoPairBound ψ nt H A hh aa
      dsimp only at b
      split_ifs at b with ex
      · have five : detExceptional 5 H A := Or.inr (Or.inr (Or.inl ⟨hh,by
          rcases ex with forward|back
          · exact Or.inl forward
          · exact determinantSplit_reverseCompression H A hh aa back⟩))
        exact cover 5 18 (by norm_num) (by decide) five b
      · exact cover 4 18 (by norm_num) (by decide) base b
    rcases other A an aa with one|unit
    · have b := (determinantSplit_oneTwoPairBounds ψ nt H A hh one).2
      split_ifs at b with z
      · have six : detExceptional 6 H A := Or.inr (Or.inl ⟨one,Or.inr (z.elim Or.inr Or.inl)⟩)
        exact cover 6 22 (by norm_num) (by decide) six b
      · exact cover 4 22 (by norm_num) (by decide) base b
    · have eq := determinantSplit_pairLeft ψ A H 1 unit
      rw [one_mul] at eq
      have b := (determinantSplit_unitTwoPairBounds ψ nt (A*H)
        ((rank_mul_eq_right_of_isUnit_det A H unit).trans hh)).2
      exact cover 4 54 le_rfl (by decide) base (eq ▸ b)
  have aa := rank.resolve_left hh
  rcases other H hn hh with one|unit
  · have b := (determinantSplit_oneTwoPairBounds ψ nt A H aa one).1
    split_ifs at b with z
    · have five : detExceptional 5 H A := Or.inr (Or.inr (Or.inr ⟨one,z⟩))
      exact cover 5 33 (by norm_num) (by decide) five b
    · exact cover 4 33 (by norm_num) (by decide) base b
  · have eq := determinantSplit_pairNormalize ψ H A unit
    have b := (determinantSplit_unitTwoPairBounds ψ nt (A*H)
      ((rank_mul_eq_left_of_isUnit_det H A unit).trans aa)).1
    split_ifs at b with ex
    · have five : detExceptional 5 H A := Or.inr (Or.inl ⟨unit.ne_zero,determinantSplit_quadraticNoncyclic _ ex⟩)
      exact cover 5 36 (by norm_num) (by decide) five (eq.symm ▸ b)
    · exact cover 4 36 (by norm_num) (by decide) base (eq.symm ▸ b)

end DimensionGrowth
