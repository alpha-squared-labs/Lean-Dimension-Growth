/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitUnitPair
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.FieldTheory.Perfect

/-! The rank-one trace slice is supported at the at most three rational
roots of the characteristic polynomial. Eigenspace dimensions control
its multiplicities, including repeated and scalar spectra. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

theorem determinantSplit_eigenFlags (T : Mat k 3) (s : k) :
    determinantContainingFlags (T-s • 1).mulVecLin.range 2=
      ∑ i ∈ Finset.range (finrank k (Module.End.eigenspace T.mulVecLin s)),Fintype.card k^i := by
  have lin : (T-s • 1).mulVecLin=T.mulVecLin-s • (1:Module.End k (Vec k 3)) := by
    ext v
    simp
  have dim := (T-s • 1).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fin_fun,lin,←Module.End.eigenspace_def] at dim
  rw [determinantContainingFlags_planes,lin,show 3-finrank k (T.mulVecLin-s • 1).range=
    finrank k (Module.End.eigenspace T.mulVecLin s) by omega]

theorem determinantSplit_eigenFlags_offRoots (T : Mat k 3) (s : k) (miss : s∉T.charpoly.roots.toFinset) :
    determinantContainingFlags (T-s • 1).mulVecLin.range 2=0 := by
  have nr : ¬T.charpoly.IsRoot s := by
    simpa only [Multiset.mem_toFinset,Polynomial.mem_roots T.charpoly_monic.ne_zero] using miss
  have bound := LinearMap.finrank_eigenspace_le T.mulVecLin s
  rw [Matrix.charpoly_mulVecLin,Polynomial.rootMultiplicity_eq_zero nr] at bound
  rw [determinantSplit_eigenFlags,Nat.eq_zero_of_le_zero bound]
  simp

theorem determinantSplit_eigenFlags_simple (T : Mat k 3) (simple : Squarefree T.charpoly) (s : k) :
    determinantContainingFlags (T-s • 1).mulVecLin.range 2≤1 := by
  have bound := LinearMap.finrank_eigenspace_le T.mulVecLin s
  rw [Matrix.charpoly_mulVecLin] at bound
  have dim := bound.trans (Polynomial.rootMultiplicity_le_one_of_separable
    (PerfectField.separable_iff_squarefree.mpr simple) s)
  rw [determinantSplit_eigenFlags]
  interval_cases d : finrank k (Module.End.eigenspace T.mulVecLin s) <;> simp

theorem determinantSplit_eigenFlags_nonscalar (T : Mat k 3) (ns : ¬∃ c : k,T=c • 1) (s : k) :
    determinantContainingFlags (T-s • 1).mulVecLin.range 2≤Fintype.card k+1 := by
  let X := T-s • (1:Mat k 3)
  have nz : X≠0 := fun eq ↦ ns ⟨s,sub_eq_zero.mp eq⟩
  have pos : 1≤X.rank := Nat.le_of_not_gt (fun lt ↦ nz ((determinantFrame_rankLtOne X).mp lt))
  have cap := X.rank_le_width
  change determinantContainingFlags X.mulVecLin.range 2≤_
  rw [determinantContainingFlags_planes,finrank_range_mulVecLin]
  interval_cases rk : X.rank <;> simp [Finset.sum_range_succ]
  omega

theorem determinantSplit_eigenFlags_bound (T : Mat k 3) (s : k) :
    determinantContainingFlags (T-s • 1).mulVecLin.range 2≤(Fintype.card k)^2+Fintype.card k+1 := by
  let X := T-s • (1:Mat k 3)
  have cap := X.rank_le_width
  change determinantContainingFlags X.mulVecLin.range 2≤_
  rw [determinantContainingFlags_planes,finrank_range_mulVecLin]
  interval_cases rk : X.rank <;> simp [Finset.sum_range_succ] <;> omega

theorem determinantSplit_rankOneSliceBound (ψ : AddChar k ℂ) (nt : ψ≠1) (T : Mat k 3) (M : ℕ)
    (cap : ∀ s : k,determinantContainingFlags (T-s • 1).mulVecLin.range 2≤M) :
    ‖determinantSplitRankOneSlice ψ T‖≤3*(Fintype.card k:ℝ)^2*M := by
  let roots := T.charpoly.roots.toFinset
  let n (s : k) := determinantContainingFlags (T-s • 1).mulVecLin.range 2
  let val (s : k) := ψ (-s)*(n s:ℂ)
  have card : roots.card≤3 := T.charpoly.roots.toFinset_card_le.trans (by
    simpa only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] using Polynomial.card_roots' T.charpoly)
  have support : ∑ s ∈ roots,val s=∑ s : k,val s :=
    Finset.sum_subset (Finset.subset_univ roots) fun s _ off ↦ by
      simp only [val,n,determinantSplit_eigenFlags_offRoots T s off,Nat.cast_zero,mul_zero]
  have bound : ‖∑ s : k,val s‖≤3*(M:ℝ) := by
    rw [←support]
    calc
      _ ≤ ∑ s ∈ roots,‖val s‖ := norm_sum_le ..
      _ ≤ ∑ _ ∈ roots,(M:ℝ) := Finset.sum_le_sum fun s _ ↦ by
        simpa only [val,n,norm_mul,AddChar.norm_apply,one_mul,Complex.norm_natCast,Nat.cast_le] using cap s
      _ ≤ 3*(M:ℝ) := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        gcongr
        exact_mod_cast card
  rw [determinantSplit_rankOneSliceSpectrum ψ nt,norm_mul,norm_pow,Complex.norm_natCast]
  change (Fintype.card k:ℝ)^2*‖∑ s : k,val s‖≤_
  calc
    _ ≤ (Fintype.card k:ℝ)^2*(3*M) := by gcongr
    _ = _ := by ring

theorem determinantSplit_unitPairBound (ψ : AddChar k ℂ) (nt : ψ≠1) (T : Mat k 3)
    (unit : IsUnit T.det) (M : ℕ) (cap : ∀ s : k,determinantContainingFlags (T-s • 1).mulVecLin.range 2≤M) :
    ‖determinantSplitPair ψ 1 T‖≤6*(Fintype.card k:ℝ)^3*M+2*(Fintype.card k:ℝ)^2 := by
  let q : ℝ := Fintype.card k
  let phase := ψ (-T.trace)
  have normPhase : ‖phase‖=1 := AddChar.norm_apply ..
  let S := determinantSplitRankOneSlice ψ T
  let R := determinantSplitRankOneSlice ψ⁻¹ T
  have first : ‖S‖≤3*q^2*M := determinantSplit_rankOneSliceBound ψ nt T M cap
  have second : ‖R‖≤3*q^2*M := determinantSplit_rankOneSliceBound ψ⁻¹ (inv_ne_one.mpr nt) T M cap
  have both : ‖S+phase*R‖≤3*q^2*M+3*q^2*M := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,normPhase,one_mul]
    exact add_le_add first second
  have offset : ‖(1:ℂ)+phase‖≤2 := (norm_add_le _ _).trans (by rw [norm_one,normPhase]; norm_num)
  rw [determinantSplit_unitPairFormula ψ nt T unit]
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,norm_neg,norm_pow,Complex.norm_natCast]
  change q*‖S+phase*R‖+q^2*‖1+phase‖≤_
  calc
    _ ≤ q*(3*q^2*M+3*q^2*M)+q^2*2 := by
      have : 0≤q := Nat.cast_nonneg _
      gcongr
    _ = _ := by dsimp only [q]; ring

end DimensionGrowth
