/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.HermitianForms.DeterminantHermitianZeroCorrelation
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitZero

/-! The zero-frequency part of `Claim.matrixCorrelation` in every allowed finite-field
presentation, for all original shifts and a single absolute constant. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]

theorem matrixPresentation_hermitianZeroBound [NeZero (2:E)] (deg : finrank k E=2) (F : Poly k 9)
    (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ)
    (h l : Vec k 9) (nt : ψ≠1) (hnz : h≠0)
    (trace : ∀ x,algebraMap k E (dot l x)=((0:Mat E 3)*U x).trace) :
    ‖correlationFT ψ (centered F Set.univ) h l‖≤
      residueSize k^(if (U h).rank=1 then 7 else if (U h).rank=2 then 6 else 4 : ℕ) := by
  let q : ℝ := Fintype.card k
  let v := if (U h).rank=1 then -q^7+3*q^6-4*q^5+3*q^4-3*q^3+2*q^2
    else if (U h).rank=2 then q^6-2*q^5+2*q^4-3*q^3+2*q^2 else -q^4+2*q^2
  have val : correlationFT ψ (centered F Set.univ) h l=(v:ℂ) := by
    rw [matrixPresentation_hermitianZeroByRank deg F U pres ψ h l nt hnz trace]
    by_cases first : (U h).rank=1 <;> by_cases second : (U h).rank=2 <;> simp [v,q,first,second]
  have twoNat : 2≤Fintype.card k := Fintype.one_lt_card
  have two : 2≤q := by dsimp [q]; exact_mod_cast twoNat
  obtain ⟨t,ht,qt⟩ : ∃ t : ℝ,0≤t ∧ q=2+t := ⟨q-2,by linarith,by ring⟩
  rw [val,Complex.norm_real,Real.norm_eq_abs,abs_le]
  change -q^_≤v ∧ v≤q^_
  dsimp only [v]
  rw [qt]
  split_ifs <;> constructor
  all_goals apply sub_nonneg.mp; ring_nf; positivity

/-- The entire original zero-frequency branch of the main correlated
determinant estimate. The residue characteristic threshold and constant
are independent of the presentation, shift and finite field. -/
theorem matrixPresentation_zeroFrequencyEstimate (high : 2<ringChar k) (deg : finrank k E=1 ∨ finrank k E=2)
    (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0)
    (ψ : AddChar k ℂ) (h l : Vec k 9) (nt : ψ≠1) (hnz : h≠0)
    (trace : ∀ x,algebraMap k E (dot l x)=((0:Mat E 3)*U x).trace) :
    ‖correlationFT ψ (centered F Set.univ) h l‖≤residueSize k^3+
      ∑ i ∈ Finset.Icc 4 7,if detExceptional i (U h) 0 then residueSize k^i else 0 := by
  rcases deg with one|two
  · exact matrixPresentation_splitZeroEstimate one F U pres ψ h l nt hnz trace
  have odd : 2<ringChar E := high.trans_eq (Algebra.ringChar_eq k E)
  let : NeZero (2:E) := ⟨fun z ↦ odd.not_ge (Nat.le_of_dvd (by decide : 0<2)
    ((ringChar.spec E 2).mp (by simpa using z)))⟩
  exact (matrixPresentation_hermitianZeroBound two F U pres ψ h l nt hnz trace).trans
    (determinantZeroFrequency_budget k (U h))

end DimensionGrowth
