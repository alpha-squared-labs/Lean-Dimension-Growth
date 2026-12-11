/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.BoundedFlagNormals
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Schubert conditions for the original normals. A rank bound in
each prefix gives an independent list of equations cutting out the
chosen three-space. Its integral specialization uses the same prefixes. -/

@[expose] public noncomputable section
open Module Matrix
namespace DimensionGrowth
variable {K : Type} [Field K] {m n : ℕ}

def normalPrefix (z : Fin m → Vec K n) (s : ℕ) : Submodule K (Vec K n) :=
  Submodule.span K (z '' {i | i.val < s})

theorem normalPrefix_mono (z : Fin m → Vec K n) : Monotone (normalPrefix z) :=
  fun _ _ le ↦ Submodule.span_mono (Set.image_mono (fun _ h ↦ lt_of_lt_of_le h le))

theorem normalPrefix_eq_span (z : Fin m → Vec K n) {s : ℕ} (hs : s ≤ m) :
    normalPrefix z s = Submodule.span K (Set.range (z ∘ Fin.castLE hs)) := by
  apply congrArg (Submodule.span K)
  ext v
  constructor
  · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i.val,hi⟩,rfl⟩
  · rintro ⟨i,rfl⟩; exact ⟨Fin.castLE hs i,i.isLt,rfl⟩

theorem normalPrefix_rank (z : Fin m → Vec K n) (ind : LinearIndependent K z) {s : ℕ} (hs : s ≤ m) :
    finrank K (normalPrefix z s) = s := by
  rw [normalPrefix_eq_span z hs,finrank_span_eq_card (ind.comp _ (Fin.castLE_injective hs)),Fintype.card_fin]

theorem normalPrefix_full (z : Fin m → Vec K n) : normalPrefix z m = Submodule.span K (Set.range z) := by
  simp [normalPrefix]

theorem annihilator_antitone : Antitone (coordinateAnnihilator (k := K) (n := n)) := by
  intro U V le x hx
  exact (mem_coordinateAnnihilator _ _).mpr fun y hy ↦ (mem_coordinateAnnihilator _ _).mp hx y (le hy)

private theorem prefixCoefficients (z : Fin m → Vec K n) {w : Vec K n} {s : ℕ}
    (hw : w ∈ normalPrefix z s) :
    ∃ a : Fin m → K, (∀ j, s ≤ j.val → a j = 0) ∧ ∑ j, a j • z j = w := by
  classical
  let v (i : Fin m) := if i.val < s then z i else 0
  have sub : normalPrefix z s ≤ Submodule.span K (Set.range v) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact Submodule.subset_span ⟨i,by simp [v,show i.val < s from hi]⟩
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (sub hw)
  refine ⟨fun j ↦ if j.val < s then a j else 0,fun j hj ↦ by simp [not_lt.mpr hj],?_⟩
  rw [← ha]; apply Finset.sum_congr rfl; intro j _
  by_cases h : j.val < s <;> simp [v,h]

private theorem independentInRows (r : ℕ) (P : Fin r → Submodule K (Vec K n))
    (rank : ∀ i, i.val+1 ≤ finrank K (P i)) :
    ∃ w : Fin r → Vec K n, LinearIndependent K w ∧ ∀ i, w i ∈ P i := by
  induction r with
  | zero => exact ⟨0,linearIndependent_empty_type,fun i ↦ i.elim0⟩
  | succ r ih =>
    obtain ⟨w,ind,rows⟩ := ih (fun i ↦ P i.castSucc) (fun i ↦ rank i.castSucc)
    let V := Submodule.span K (Set.range w)
    have dim : finrank K V = r := (finrank_span_eq_card ind).trans (Fintype.card_fin _)
    obtain ⟨v,hv,out⟩ : ∃ v ∈ P (Fin.last r), v ∉ V := by
      by_contra! le
      have cap := Submodule.finrank_mono (show P (Fin.last r) ≤ V from le)
      have low := rank (Fin.last r)
      rw [Fin.val_last] at low
      omega
    refine ⟨Fin.snoc w v,ind.finSnoc out,?_⟩
    intro i
    cases i using Fin.lastCases with
    | last => simpa using hv
    | cast i => simpa using rows i

/-- The prefix dimensions suffice even if witnesses in different
prefixes were originally found in different bases. -/
theorem normalFlagKernel_of_prefixRanks {r : ℕ} (z : Fin m → Vec K n) (I : Fin r → Fin m)
    (U : Submodule K (Vec K n)) (rank : finrank K (coordinateAnnihilator U) = r)
    (fits : ∀ i, i.val+1 ≤ finrank K (coordinateAnnihilator U ⊓ normalPrefix z ((I i).val+1) : Submodule K _)) :
    ∃ M : Matrix (Fin r) (Fin m) K, (∀ i j, I i < j → M i j = 0) ∧ normalFlagKernel z M = U := by
  classical
  obtain ⟨w,ind,rows⟩ := independentInRows r (fun i ↦ coordinateAnnihilator U ⊓ normalPrefix z ((I i).val+1)) fits
  choose a supp eq using fun i ↦ prefixCoefficients z (rows i).2
  have frame : flagNormalRows z a = w := funext eq
  have span : Submodule.span K (Set.range w) = coordinateAnnihilator U := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i,rfl⟩; exact (rows i).1
    · rw [rank,finrank_span_eq_card ind,Fintype.card_fin]
  refine ⟨a,fun i j h ↦ supp i j (show (I i).val+1 ≤ j.val from h),?_⟩
  change LinearMap.ker (Matrix.of (flagNormalRows z a)).mulVecLin = U
  rw [← coordinateAnnihilator_frame]
  change coordinateAnnihilator (Submodule.span K (Set.range (flagNormalRows z a))) = U
  rw [frame,span,coordinateAnnihilator_involutive]

/-- A whole flag can use a uniform integer grid once the indicated
Schubert incidence contains an integral surface over the original field. -/
theorem boundedSurfaceFlag_of_prefixRanks (K : Type) [Field K] [NumberField K] :
    ∃ E ≥ (1:ℝ), ∀ (n r m : ℕ), r+1+4 = n → ∀ (F : Poly K n), F.IsHomogeneous 3 →
      ∀ (z : Fin m → Vec K n) (I : Fin (r+1) → Fin m) (U : Submodule K (Vec K n)),
      integralCubicFrameOn F U →
      (∀ i, i.val+1 ≤ finrank K (coordinateAnnihilator U ⊓ normalPrefix z ((I i).val+1) : Submodule K _)) →
      admissibleSurfaceFlag F z I E := by
  obtain ⟨E,hE,chooseFlag⟩ := admissibleSurfaceFlag_of_integralKernel K
  refine ⟨E,hE,?_⟩
  intro n r m dims F hom z I U good fits
  have dim := integralCubicFrame_rank good
  have dimsU := coordinateAnnihilator_rank U
  obtain ⟨M,supp,ker⟩ := normalFlagKernel_of_prefixRanks z I U (by omega) fits
  exact chooseFlag n r m dims F hom z I M supp (ker.symm ▸ good)

/-- If the initial normals already cut out a contained three-space,
their coordinate rows work in every list that allows them. -/
theorem containedPrefix_admissible {K : Type} [Field K] [NumberField K] {r m n : ℕ}
    (z : Fin m → Vec K n) (ind : LinearIndependent K z) (I : Fin r → Fin m)
    (hr : r ≤ m) (fits : ∀ i, i.val ≤ (I i).val) {E : ℝ} (width : 1 ≤ E)
    (F : Poly K n) (contained : ∀ x ∈ coordinateAnnihilator (normalPrefix z r), MvPolynomial.eval x F = 0) :
    admissibleSurfaceFlag F z I E := by
  classical
  let e := Fin.castLE hr
  let M : Matrix (Fin r) (Fin m) K := fun i ↦ Pi.single (e i) 1
  have row : flagNormalRows z M = z ∘ e := by
    funext i; simp [flagNormalRows,M,Pi.single_apply,ite_smul]
  have span : Submodule.span K (Set.range (z ∘ e)) = normalPrefix z r := (normalPrefix_eq_span z hr).symm
  have ker : normalFlagKernel z M = coordinateAnnihilator (normalPrefix z r) := by
    rw [normalFlagKernel,← coordinateAnnihilator_frame]
    change coordinateAnnihilator (Submodule.span K (Set.range (flagNormalRows z M))) = _
    rw [row,span]
  have entry (i j) : M i j = 0 ∨ M i j = 1 := by by_cases h : j = e i <;> simp [M,h]
  refine ⟨M,fun i ↦ ⟨fun j ↦ ?_,fun j v ↦ ?_⟩,?_,row ▸ ind.comp e (Fin.castLE_injective hr),Or.inl ?_⟩
  · rcases entry i j with h | h <;> rw [h] <;> first | exact isIntegral_zero | exact isIntegral_one
  · rcases entry i j with h | h <;> simp [h,finrank_pos.ne',zero_le_one.trans width,width]
  · intro i j h
    have ne : j ≠ e i := by rintro rfl; exact (not_lt_of_ge (fits i)) h
    simp [M,ne.symm]
  · intro x hx; exact contained x (ker ▸ (show x ∈ normalFlagKernel z M from hx))

end DimensionGrowth
