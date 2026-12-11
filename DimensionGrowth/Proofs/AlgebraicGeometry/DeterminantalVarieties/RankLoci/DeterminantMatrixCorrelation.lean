/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianRankTwoPairs
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitCorrelation
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantZeroFrequency
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoBudget
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitZeroSpectrum
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence

/-! Completion of `Claim.matrixCorrelation` in the original displacement-frequency
coordinates. The constant 54 and characteristic threshold 2 are
uniform in both matrix presentations over all finite residue fields. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

private theorem rankOffTwo {L : Type} [Field L] (X : Mat L 3) (nz : X≠0) (off : X.rank≠2) :
    X.rank=1 ∨ IsUnit X.det := by
  have pos : 1≤X.rank := Nat.le_of_not_gt (fun r ↦ nz ((determinantFrame_rankLtOne X).mp r))
  by_cases one : X.rank=1
  · exact Or.inl one
  · exact Or.inr (isUnit_iff_ne_zero.mpr (mt (determinantSplit_singularRank X).mp (by omega)))

theorem matrixPresentation_hermitianRankTwoEstimate [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1)
    (h l : Vec k 9) (A : Mat E 3) (fixed : frobeniusAdj (k:=k) A=A) (hn : U h≠0) (an : A≠0)
    (trace : ∀ x,algebraMap k E (dot l x)=(A*U x).trace) (two : (U h).rank=2 ∨ A.rank=2) :
    ‖correlationFT ψ (centered F Set.univ) h l‖≤24*(residueSize k^3+
      ∑ i ∈ Finset.Icc 4 7,if detExceptional i (U h) A then residueSize k^i else 0) := by
  obtain ⟨a,rfl,toPair⟩ := hermitianFrame_pairTrace F U pres ψ h l A fixed trace
  let H := U h
  let A := U a
  let q := residueSize k
  let row (i : ℕ) : ℝ := if detExceptional i H A then q^i else 0
  let S := determinantPairedCorrelation ψ (hermitianFramePair U) (centered F Set.univ) h a
  have nn (i : ℕ) (_ : i∈Finset.Icc 4 7) : 0≤row i := by dsimp only [row,q,residueSize]; split_ifs <;> positivity
  have cover (i : ℕ) (c : ℝ) (cost : c≤24) (mem : i∈Finset.Icc 4 7) (ex : detExceptional i H A)
      (bound : ‖S‖≤c*q^i) : ‖S‖≤24*(q^3+∑ j ∈ Finset.Icc 4 7,row j) := by
    have b := Finset.single_le_sum (f:=row) nn mem
    rw [show row i=q^i from ite_eq_left ex] at b
    have budget := b.trans (le_add_of_nonneg_left (show 0≤q^3 by dsimp [q,residueSize]; positivity))
    exact bound.trans (mul_le_mul cost budget (by dsimp [q,residueSize]; positivity) (by norm_num))
  have base : detExceptional 4 H A := Or.inl (by
    rcases two with r|r
    · exact mul_eq_zero.mpr (Or.inr ((determinantSplit_singularRank _).mpr (by change (U h).rank<3; omega)))
    · exact mul_eq_zero.mpr (Or.inl ((determinantSplit_singularRank _).mpr (by change (U a).rank<3; omega))))
  rw [toPair]
  change ‖S‖≤24*(q^3+∑ j ∈ Finset.Icc 4 7,row j)
  by_cases rh : (U h).rank=2
  · by_cases ra : (U a).rank=2
    · have b := hermitianFrame_twoTwo deg F U pres ψ nt h a rh ra
      split_ifs at b with scalar
      · have ex : detExceptional 5 H A := Or.inr (Or.inr (Or.inl ⟨rh,by
          rcases scalar with first|reverse
          · exact Or.inl first
          · exact determinantSplit_reverseCompression H A rh ra reverse⟩))
        exact cover 5 16 (by norm_num) (by decide) ex b
      · exact cover 4 16 (by norm_num) (by decide) base b
    rcases rankOffTwo (U a) an ra with one|unit
    · have b := (hermitianFrame_twoOne deg F U pres ψ nt h a rh one).1
      split_ifs at b
      · exact cover 5 16 (by norm_num) (by decide) (Or.inl one.le) b
      · exact cover 4 16 (by norm_num) (by decide) base b
    · exact cover 4 24 le_rfl (by decide) base (hermitianFrame_twoUnit deg F U pres ψ nt h a rh unit).1
  · have ra := two.resolve_left rh
    rcases rankOffTwo (U h) hn rh with one|unit
    · have b := (hermitianFrame_twoOne deg F U pres ψ nt a h ra one).2
      split_ifs at b with z
      · have ex : detExceptional 5 H A := Or.inr (Or.inr (Or.inr ⟨one,z⟩))
        exact cover 5 16 (by norm_num) (by decide) ex b
      · exact cover 4 16 (by norm_num) (by decide) base b
    · have b := (hermitianFrame_twoUnit deg F U pres ψ nt a h ra unit).2
      split_ifs at b with scalar
      · obtain ⟨c,eq⟩ := scalar
        have relation : (A*H)^2=c • (A*H) := by
          rw [pow_two,←Matrix.mul_assoc (A*H) A H,show A*H*A=c • A from eq,Matrix.smul_mul]
        have ex : detExceptional 5 H A := Or.inr (Or.inl ⟨unit.ne_zero,determinantSplit_quadraticNoncyclic _ ⟨c,relation⟩⟩)
        exact cover 5 16 (by norm_num) (by decide) ex b
      · exact cover 4 16 (by norm_num) (by decide) base b

/-- The two-factor estimate for both presentations uses the rank spectra of
the given model and its original trace representative. -/
theorem matrixCorrelation_of_rankSpectra : Claim.matrixCorrelation := by
  refine ⟨54,2,?_⟩
  intro k E _ _ _ _ _ high degree F U pres ψ h l A nt hn fixed trace
  rcases degree with split|quad
  · exact matrixPresentation_splitCorrelationEstimate split F U pres ψ h l A nt hn trace
  have odd : 2<ringChar E := high.trans_eq (Algebra.ringChar_eq k E)
  let : NeZero (2:E) := ⟨fun z ↦ odd.not_ge (Nat.le_of_dvd (by decide : 0<2)
    ((ringChar.spec E 2).mp (by simpa using z)))⟩
  let H := U h
  let budget := residueSize k^3+∑ i ∈ Finset.Icc 4 7,if detExceptional i H A then residueSize k^i else 0
  have nn : 0≤budget := by
    apply add_nonneg (by dsimp only [residueSize]; positivity)
    exact Finset.sum_nonneg fun _ _ ↦ by dsimp only [residueSize]; split_ifs <;> positivity
  change ‖correlationFT ψ (centered F Set.univ) h l‖≤54*budget
  by_cases az : A=0
  · subst A
    apply (matrixPresentation_zeroFrequencyEstimate high (Or.inr quad) F U pres ψ h l nt hn trace).trans
    change budget≤54*budget
    linarith
  have hz : H≠0 := fun z ↦ hn (pres.1 (z.trans U.map_zero.symm))
  by_cases two : H.rank=2 ∨ A.rank=2
  · exact (matrixPresentation_hermitianRankTwoEstimate quad F U pres ψ nt h l A (fixed quad) hz az trace two).trans
      (mul_le_mul_of_nonneg_right (by norm_num) nn)
  have hr := rankOffTwo H hz (mt Or.inl two)
  have ar := rankOffTwo A az (mt Or.inr two)
  by_cases units : IsUnit H.det ∧ IsUnit A.det
  · exact (matrixPresentation_hermitianFullRankEstimate quad F U pres ψ nt h l A (fixed quad) trace units.1 units.2).trans
      (mul_le_mul_of_nonneg_right (by norm_num) nn)
  have one : (H.rank=1 ∧ A.rank=1) ∨ (H.rank=1 ∧ IsUnit A.det) ∨ (IsUnit H.det ∧ A.rank=1) := by tauto
  exact (matrixPresentation_hermitianRankOneEstimate quad F U pres ψ nt h l A (fixed quad) trace one).trans
    (mul_le_mul_of_nonneg_right (by norm_num) nn)

end DimensionGrowth
