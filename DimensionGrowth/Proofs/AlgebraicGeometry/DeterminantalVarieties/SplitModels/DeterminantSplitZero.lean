/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitZeroSpectrum

/-! The zero-frequency branch of the determinant correlation estimate
in every degree-one presentation. The three exact polynomials have
absolute value at most q⁷, q⁶ and q⁴ for shifts of ranks 1, 2 and 3. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

theorem determinantSplit_zeroBound (ψ : AddChar k ℂ) (nt : ψ≠1) (H : Mat k 3) (nz : H≠0) :
    ‖determinantSplitZero H‖≤(Fintype.card k:ℝ)^(if H.rank=1 then 7 else if H.rank=2 then 6 else 4 : ℕ) := by
  let q : ℝ := Fintype.card k
  let v := if H.rank=1 then q^7-q^6-2*q^5+q^4+3*q^3-2*q^2
    else if H.rank=2 then q^6-2*q^5+3*q^3-2*q^2 else q^4-2*q^2
  have val : determinantSplitZero H=(v:ℂ) := by
    rw [determinantSplit_zeroByRank ψ nt H nz]
    by_cases first : H.rank=1 <;> by_cases second : H.rank=2 <;> simp [v,q,first,second]
  have twoNat : 2≤Fintype.card k := Fintype.one_lt_card
  have two : 2≤q := by dsimp [q]; exact_mod_cast twoNat
  obtain ⟨t,ht,qt⟩ : ∃ t : ℝ,0≤t ∧ q=2+t := ⟨q-2,by linarith,by ring⟩
  rw [val,Complex.norm_real,Real.norm_eq_abs,abs_le]
  change -q^_≤v ∧ v≤q^_
  dsimp only [v]
  rw [qt]
  split_ifs <;> constructor
  all_goals apply sub_nonneg.mp; ring_nf; positivity

/-- At zero matrix frequency the levels 7, 6 and 4 cover the respective
shift ranks 1, 2 and 3 in the original exceptional-locus table. -/
theorem determinantZeroFrequency_budget (k : Type) [Fintype k] {E : Type} [Field E] (H : Mat E 3) :
    residueSize k^(if H.rank=1 then 7 else if H.rank=2 then 6 else 4 : ℕ)≤residueSize k^3+
      ∑ i ∈ Finset.Icc 4 7,if detExceptional i H 0 then residueSize k^i else 0 := by
  let n : ℕ := if H.rank=1 then 7 else if H.rank=2 then 6 else 4
  have mem : n∈Finset.Icc 4 7 := by dsimp only [n]; split_ifs <;> decide
  have ex : detExceptional n H 0 := by
    dsimp only [n]
    split_ifs <;> simp_all [detExceptional]
  let term (i : ℕ) : ℝ := if detExceptional i H 0 then residueSize k^i else 0
  have nonneg (i : ℕ) (_ : i∈Finset.Icc 4 7) : 0≤term i := by
    dsimp only [term,residueSize]; split_ifs <;> positivity
  have part := Finset.single_le_sum (f:=term) nonneg mem
  have full : residueSize k^n≤∑ i ∈ Finset.Icc 4 7,term i := by
    simpa only [term,ex,ite_true] using part
  exact full.trans (le_add_of_nonneg_left (by unfold residueSize; positivity))

/-- The original estimate with constant one at the zero trace frequency.
This includes every degree-one coefficient extension and every split
coordinate frame in the statement of `Claim.matrixCorrelation`. -/
theorem matrixPresentation_splitZeroEstimate {E : Type} [Field E] [Fintype E] [Algebra k E]
    (degree : finrank k E=1) (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3) (pres : matrixPresentation F U 0)
    (ψ : AddChar k ℂ) (h l : Vec k 9) (nt : ψ≠1) (hnz : h≠0)
    (trace : ∀ x,algebraMap k E (dot l x)=((0:Mat E 3)*U x).trace) :
    ‖correlationFT ψ (centered F Set.univ) h l‖≤residueSize k^3+
      ∑ i ∈ Finset.Icc 4 7,if detExceptional i (U h) 0 then residueSize k^i else 0 := by
  have zero (x : Vec k 9) : dot l x=0 := (algebraMap k E).injective (by simpa using trace x)
  have nz : U h≠0 := fun eq ↦ hnz (pres.1 (eq.trans U.map_zero.symm))
  obtain ⟨e⟩ := (Module.nonempty_algEquiv_iff_finrank_eq_one (R:=k) (S:=E)).mpr degree
  let ψ' := ψ.compAddMonoidHom e.symm.toRingEquiv.toAddEquiv.toAddMonoidHom
  have nt' : ψ'≠1 := fun eq ↦ nt <| DFunLike.ext _ _ fun x ↦ by
    simpa [ψ'] using DFunLike.congr_fun eq (e x)
  let n : ℕ := if (U h).rank=1 then 7 else if (U h).rank=2 then 6 else 4
  have size : Fintype.card E=Fintype.card k := Fintype.card_congr e.toEquiv.symm
  have bound : ‖determinantSplitZero (U h)‖≤residueSize k^n := by
    simpa only [n,residueSize,size] using determinantSplit_zeroBound ψ' nt' (U h) nz
  rw [matrixPresentation_splitZero degree F U pres ψ h l zero]
  exact bound.trans (determinantZeroFrequency_budget k (U h))

end DimensionGrowth
