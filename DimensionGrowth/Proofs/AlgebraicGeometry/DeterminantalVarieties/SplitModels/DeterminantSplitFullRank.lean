/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitEigenBounds

/-! For the split matrix cubic, a full-rank shift and a full-rank
frequency satisfy the original double-transform estimate. The
characteristic polynomial and scalar exceptional strata are tested
on the product of the two matrices in the given coordinates. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

theorem determinantSplit_fullRankStrata (ψ : AddChar k ℂ) (nt : ψ≠1) (H A : Mat k 3)
    (hH : IsUnit H.det) (hA : IsUnit A.det) :
    let T := A*H
    ‖determinantSplitPair ψ H A‖≤20*(Fintype.card k:ℝ)^
      (if Squarefree T.charpoly then 3 else if ∃ c : k,T=c • 1 then 5 else 4 : ℕ) := by
  intro T
  let q : ℝ := Fintype.card k
  have oq : 1≤q := by dsimp only [q]; exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have mono (i j : ℕ) (le : i≤j) : q^i≤q^j := pow_le_pow_right₀ oq le
  have unit : IsUnit T.det := by simpa only [T,det_mul] using hA.mul hH
  rw [determinantSplit_pairNormalize ψ H A hH]
  change ‖determinantSplitPair ψ 1 T‖≤20*q^_
  by_cases simple : Squarefree T.charpoly
  · rw [ite_eq_left simple]
    have bound := determinantSplit_unitPairBound ψ nt T unit 1 (determinantSplit_eigenFlags_simple T simple)
    change ‖_‖≤6*q^3*(1:ℕ)+2*q^2 at bound
    norm_num only [Nat.cast_one,mul_one] at bound
    nlinarith [mono 2 3 (by decide),pow_nonneg (le_trans zero_le_one oq) 3]
  rw [ite_eq_right simple]
  by_cases scalar : ∃ c : k,T=c • 1
  · rw [ite_eq_left scalar]
    have bound := determinantSplit_unitPairBound ψ nt T unit _ (determinantSplit_eigenFlags_bound T)
    push_cast at bound
    change ‖_‖≤6*q^3*(q^2+q+1)+2*q^2 at bound
    nlinarith [mono 2 5 (by decide),mono 3 5 (by decide),mono 4 5 (by decide)]
  · rw [ite_eq_right scalar]
    have bound := determinantSplit_unitPairBound ψ nt T unit _ (determinantSplit_eigenFlags_nonscalar T scalar)
    push_cast at bound
    change ‖_‖≤6*q^3*(q+1)+2*q^2 at bound
    nlinarith [mono 2 4 (by decide),mono 3 4 (by decide),pow_nonneg (le_trans zero_le_one oq) 4]

/-- Change of variables valid for every shift and frequency in a degree-one
presentation, including an arbitrary extension-field model of degree one. -/
theorem matrixPresentation_splitPair {E : Type} [Field E] [Fintype E] [Algebra k E]
    (degree : finrank k E=1) (e : k ≃ₐ[k] E) (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3)
    (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (h l : Vec k 9) (A : Mat E 3)
    (trace : ∀ x,algebraMap k E (dot l x)=(A*U x).trace) :
    correlationFT ψ (centered F Set.univ) h l=
      determinantSplitPair (ψ.compAddMonoidHom e.symm.toRingEquiv.toAddEquiv.toAddMonoidHom) (U h) A := by
  have image : Set.range U=Set.univ := by
    simpa only [degree,show ¬(1:ℕ)=2 by decide,false_implies,zero_mul,trace_zero,true_and,
      Set.ofPred_true] using pres.2.1
  let frame := Equiv.ofBijective U ⟨pres.1,Set.range_eq_univ.mp image⟩
  obtain ⟨c,nz,evaluate⟩ := pres.2.2.2
  have size : Fintype.card E=Fintype.card k := Fintype.card_congr e.toEquiv.symm
  have hit (x : Vec k 9) : MvPolynomial.eval x F=0 ↔ (U x).det=0 := by
    rw [←(algebraMap k E).injective.eq_iff,map_zero,evaluate x,mul_eq_zero]
    exact or_iff_right nz
  have phase (x : Vec k 9) : e.symm ((A*U x).trace)=dot l x := by
    rw [←trace,e.symm.commutes]
    rfl
  unfold correlationFT singleFT determinantSplitPair
  rw [←Equiv.sum_comp frame]
  apply Finset.sum_congr rfl
  intro x _
  change _=determinantSplitCentered (U x+U h)*determinantSplitCentered (U x)*ψ (e.symm ((A*U x).trace))
  simp only [centered,Set.mem_univ,ite_true,hit,map_add,phase,determinantSplitCentered,size]

theorem matrixPresentation_splitFullRankEstimate {E : Type} [Field E] [Fintype E] [Algebra k E]
    (degree : finrank k E=1) (F : Poly k 9) (U : Vec k 9 →ₗ[k] Mat E 3)
    (pres : matrixPresentation F U 0) (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k 9) (A : Mat E 3)
    (trace : ∀ x,algebraMap k E (dot l x)=(A*U x).trace)
    (hH : IsUnit (U h).det) (hA : IsUnit A.det) :
    ‖correlationFT ψ (centered F Set.univ) h l‖≤20*(residueSize k^3+
      ∑ i ∈ Finset.Icc 4 7,if detExceptional i (U h) A then residueSize k^i else 0) := by
  obtain ⟨e⟩ := (Module.nonempty_algEquiv_iff_finrank_eq_one (R:=k) (S:=E)).mpr degree
  let ψ' := ψ.compAddMonoidHom e.symm.toRingEquiv.toAddEquiv.toAddMonoidHom
  have nt' : ψ'≠1 := fun eq ↦ nt <| DFunLike.ext _ _ fun x ↦ by
    simpa [ψ'] using DFunLike.congr_fun eq (e x)
  have size : Fintype.card E=Fintype.card k := Fintype.card_congr e.toEquiv.symm
  let q := residueSize k
  let T := A*U h
  let row (i : ℕ) : ℝ := if detExceptional i (U h) A then q^i else 0
  have qone : 1≤q := by dsimp [q,residueSize]; exact_mod_cast (Fintype.card_pos (α:=k))
  have pos (i : ℕ) : 0≤q^i := pow_nonneg (zero_le_one.trans qone) _
  have nn (i : ℕ) (_ : i∈Finset.Icc 4 7) : 0≤row i := by dsimp only [row]; split_ifs <;> positivity
  have cover (i : ℕ) (mem : i∈Finset.Icc 4 7) (ex : detExceptional i (U h) A) :
      q^i≤q^3+∑ j ∈ Finset.Icc 4 7,row j := by
    have one := Finset.single_le_sum (f:=row) nn mem
    rw [show row i=q^i from ite_eq_left ex] at one
    exact one.trans (le_add_of_nonneg_left (pos 3))
  rw [matrixPresentation_splitPair degree e F U pres ψ h l A trace]
  have bound := determinantSplit_fullRankStrata ψ' nt' (U h) A hH hA
  dsimp only at bound
  rw [size] at bound
  apply bound.trans
  change 20*q^(if Squarefree T.charpoly then 3 else if ∃ c : E,T=c • 1 then 5 else 4 : ℕ)≤
    20*(q^3+∑ i ∈ Finset.Icc 4 7,row i)
  gcongr
  by_cases simple : Squarefree T.charpoly
  · rw [ite_eq_left simple]
    exact le_add_of_nonneg_right (Finset.sum_nonneg nn)
  rw [ite_eq_right simple]
  by_cases scalar : ∃ c : E,T=c • 1
  · rw [ite_eq_left scalar]
    exact (pow_le_pow_right₀ qone (show 5≤6 by decide)).trans
      (cover 6 (by decide) (Or.inr (Or.inr (Or.inl ⟨hH.ne_zero,scalar⟩))))
  · rw [ite_eq_right scalar]
    exact cover 4 (by decide) (Or.inr simple)

end DimensionGrowth
