/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetTopStratum
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! Counting the level-six exceptional set on rational frequency lines.
The test for a dense line involves the two actual zero products,
independently of which split or Hermitian coordinates gave the line. -/

public noncomputable section
open Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k E : Type} [Field k] [Fintype k] [Field E] [Algebra k E]

/-- A nonzero leading minor of order r gives at most r rational line
parameters at which the matrix rank is below r, even over an extension. -/
theorem determinantCoset_lowRankLine (A N : Mat E 3) {r : ℕ} (rank : r≤N.rank) :
    (Finset.univ.filter (fun t : k ↦ (A+t • N).rank<r)).card≤r := by
  classical
  obtain ⟨u,v,unit⟩ := (flagFrame_rank_iff_minor N r).mp rank
  let U := N.submatrix u v
  let V := A.submatrix u v
  let M := (Polynomial.X : Polynomial E) • U.map Polynomial.C+V.map Polynomial.C
  let P := M.det
  have high : P.coeff (Fintype.card (Fin r))=U.det := Polynomial.coeff_det_X_add_C_card U V
  have nz : P≠0 := fun zero ↦ unit (high.symm.trans (by rw [zero,Polynomial.coeff_zero]))
  have degree : P.natDegree≤r := (Polynomial.natDegree_det_X_add_C_le U V).trans_eq (Fintype.card_fin r)
  have value (t : k) : P.eval (algebraMap k E t)=((A+t • N).submatrix u v).det := by
    change Polynomial.evalRingHom (algebraMap k E t) M.det=_
    rw [RingHom.map_det]
    congr 1
    ext a b
    change Polynomial.eval (algebraMap k E t) (Polynomial.X*Polynomial.C (N (u a) (v b))+
      Polynomial.C (A (u a) (v b)))=A (u a) (v b)+t • (N (u a) (v b))
    simp [Algebra.smul_def,add_comm]
    exact mul_comm .. 
  have roots := (Multiset.toFinset_card_le P.roots).trans (P.card_roots'.trans degree)
  apply le_trans _ roots
  apply Finset.card_le_card_of_injOn (algebraMap k E) _ (algebraMap k E).injective.injOn
  intro t mem
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots nz).mpr
  change P.eval (algebraMap k E t)=0
  rw [value]
  by_contra det
  exact (Finset.mem_filter.mp mem).2.not_ge ((flagFrame_rank_iff_minor _ r).mpr ⟨u,v,det⟩)

private theorem subspaceLine {T : Type} [AddCommGroup T] [Module k T] (W : Submodule k T) (A N : T)
    (out : N∉W) : (Finset.univ.filter (fun t : k ↦ A+t • N∈W)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro s hs t ht
  by_contra diff
  have difference := W.sub_mem (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2
  rw [show A+s • N-(A+t • N)=(s-t) • N by rw [sub_smul]; abel] at difference
  exact out ((W.smul_mem_iff (sub_ne_zero.mpr diff)).mp difference)

/-- Away from simultaneous annihilation the six-stratum has at most
three rational parameters. In the simultaneous case it is the whole
line provided the displacement is singular. -/
theorem determinantCoset_levelSixLine [NeZero (3:E)] (h A N : Mat E 3) (rank : 2≤N.rank)
    (trace : (N*h).trace=0) :
    let S := Finset.univ.filter (fun t : k ↦ detExceptional 6 h (A+t • N))
    if h.det=0 ∧ N*h=0 ∧ h*N=0 ∧ A*h=0 ∧ h*A=0 then S=Finset.univ else S.card≤3 := by
  classical
  let line (t : k) := A+t • N
  let low := Finset.univ.filter (fun t : k ↦ (line t).rank<2)
  have size : low.card≤2 := determinantCoset_lowRankLine A N rank
  let S := Finset.univ.filter (fun t : k ↦ detExceptional 6 h (line t))
  have split {t : k} (mem : t∈S) : t∈low ∨
      (h.det≠0 ∧ ∃ c : E, line t*h=c • (1 : Mat E 3)) ∨
      (h.det=0 ∧ line t*h=0 ∧ h*line t=0) := by
    have level := (Finset.mem_filter.mp mem).2
    rcases level with zero|⟨one,_⟩|scalar|both
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [zero,rank_zero]; decide⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [one]; decide⟩)
    · exact Or.inr (Or.inl scalar)
    · exact Or.inr (Or.inr both)
  have product (t : k) : line t*h=A*h+t • (N*h) := by simp [line,add_mul]
  have reverse (t : k) : h*line t=h*A+t • (h*N) := by simp [line,mul_add]
  by_cases dense : h.det=0 ∧ N*h=0 ∧ h*N=0 ∧ A*h=0 ∧ h*A=0
  · simp only [dense]
    apply Finset.eq_univ_of_forall
    intro t
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Or.inr (Or.inr (Or.inr ⟨dense.1,?_,?_⟩))⟩
    · change line t*h=0
      simp [product,dense.2.1,dense.2.2.2.1]
    · change h*line t=0
      simp [reverse,dense.2.2.1,dense.2.2.2.2]
  simp only [dense,ite_false]
  have combine (Q : Finset k) (bound : Q.card≤1) (inside : S⊆low∪Q) : S.card≤3 :=
    (Finset.card_le_card inside).trans ((Finset.card_union_le ..).trans (Nat.add_le_add size bound))
  by_cases singular : h.det=0
  · let W : Submodule k (Mat E 3 × Mat E 3) := ⊥
    let P := (A*h,h*A)
    let D := (N*h,h*N)
    have contain {t : k} (mem : t∈S) (outside : t∉low) : P+t • D=0 := by
      obtain ⟨_,left,right⟩ := ((split mem).resolve_left outside).resolve_left (fun s ↦ s.1 singular)
      exact Prod.ext ((product t).symm.trans left) ((reverse t).symm.trans right)
    by_cases kill : D=0
    · have np : P≠0 := fun zero ↦ dense ⟨singular,congrArg Prod.fst kill,congrArg Prod.snd kill,
          congrArg Prod.fst zero,congrArg Prod.snd zero⟩
      apply combine ∅ (by simp)
      intro t mem
      by_contra absent
      apply np
      simpa only [kill,smul_zero,add_zero] using contain mem (fun lowmem ↦ absent (Finset.mem_union_left _ lowmem))
    · apply combine (Finset.univ.filter (fun t : k ↦ P+t • D∈W)) (subspaceLine W P D kill)
      intro t mem
      by_cases hit : t∈low
      · exact Finset.mem_union_left _ hit
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,contain mem hit⟩)
  · let W := (E ∙ (1 : Mat E 3)).restrictScalars k
    have out : N*h∉W := by
      intro member
      obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp (show N*h∈E ∙ (1 : Mat E 3) from member)
      have tr : c*3=0 := by simpa [←eq,trace_smul,smul_eq_mul] using trace
      have zero : N=0 := ((Matrix.isUnit_iff_isUnit_det h).mpr (isUnit_iff_ne_zero.mpr singular)).mul_left_inj.mp
        (by rw [←eq,(mul_eq_zero.mp tr).resolve_right (NeZero.ne _),zero_smul,zero_mul])
      rw [zero,rank_zero] at rank
      omega
    apply combine (Finset.univ.filter (fun t : k ↦ A*h+t • (N*h)∈W)) (subspaceLine W _ _ out)
    intro t mem
    rcases split mem with hit|⟨_,c,eq⟩|⟨bad,_⟩
    · exact Finset.mem_union_left _ hit
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,Submodule.mem_span_singleton.mpr ⟨c,eq.symm.trans (product t)⟩⟩
    · exact (singular bad).elim

end DimensionGrowth
