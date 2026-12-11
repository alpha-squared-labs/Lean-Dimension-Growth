/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollPointRulings
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollPointRulings

/-! At most one output over each nonzero horizontal vector lies on two rulings. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineCubicScroll.Frame
variable {k : Type} [Field k] [IsAlgClosed k] {M : NormalForms k 4 4} (D : Frame M)

omit [IsAlgClosed k] in
private theorem vertical_difference {p : Point k 2} {w v : Vec k 4} (hw : w∈(D.rulingMap p.rep).range)
    (hv : v∈(D.rulingMap p.rep).range) (eq : D.horizontal w=D.horizontal v) (nz : D.horizontal w≠0) :
    (D.output w).2-(D.output v).2∈p.submodule := by
  obtain ⟨x,rfl⟩ := hw;obtain ⟨y,rfl⟩ := hv
  have read (u : Vec k 2) :
      D.output (D.rulingMap p.rep u)=(u 0 • D.q (binaryMomentValue p.rep),
        u 0 • D.h (binaryMomentValue p.rep)+u 1 • p.rep) := by
    have h := D.rulingMap_val p.rep (u 0) (u 1)
    rwa [show ![u 0,u 1]=u by funext i;fin_cases i <;> rfl] at h
  change (D.output _).1=(D.output _).1 at eq
  change (D.output _).1≠0 at nz
  rw [read,read] at eq
  rw [read] at nz
  have nq : D.q (binaryMomentValue p.rep)≠0 := fun z ↦ nz (by simp [z])
  have same := smul_left_injective k nq eq
  rw [read,read,same,p.submodule_eq]
  change y 0 • _+x 1 • p.rep-(y 0 • _+y 1 • p.rep)∈_
  rw [add_sub_add_left_eq_sub]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

omit [IsAlgClosed k] in
private theorem samePoint_of_common {p q : Point k 2} (ne : p≠q) {z : Vec k 2}
    (hp : z∈p.submodule) (hq : z∈q.submodule) : z=0 := by
  by_contra n
  let u := Projectivization.mk k z n
  have idem (l : Point k 2) (h : z∈l.submodule) : u=l := by
    apply Projectivization.submodule_injective
    apply Submodule.eq_of_le_of_finrank_eq _ (u.finrank_submodule.trans l.finrank_submodule.symm)
    change k ∙ z≤l.submodule
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)
  exact ne ((idem p hp).symm.trans (idem q hq))

private theorem samePair {α : Type} [DecidableEq α] (S : Finset α) (cap : S.card≤2)
    {p q : α} (ne : p≠q) (hp : p∈S) (hq : q∈S) : ({p,q} : Finset α)=S := by
  apply Finset.eq_of_subset_of_card_le
  · simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hp hq
  · simpa [ne] using cap

set_option maxHeartbeats 350000 in
/-- Over a fixed nonzero horizontal vector, at most one output has two
distinct ruling directions. -/
theorem doubleRulingFibre (a : Vec k 2) (na : a≠0) :
    {w : Vec k 4 | D.horizontal w=a ∧ ∃ p q : Point k 2,p≠q ∧
      w∈(D.rulingMap p.rep).range ∧ w∈(D.rulingMap q.rep).range}.Subsingleton := by
  classical
  obtain ⟨S,cap,all⟩ := D.horizontal_roots a
  have roots (w : Vec k 4) (p : Point k 2) (hw : D.horizontal w=a) (on : w∈(D.rulingMap p.rep).range) : p∈S :=
    (all w p hw on).resolve_right (fun h ↦ na h.1)
  rintro w ⟨hw,p,q,ne,wp,wq⟩ v ⟨hv,r,s,rs,vr,vs⟩
  have eq := (samePair S cap ne (roots w p hw wp) (roots w q hw wq)).trans
    (samePair S cap rs (roots v r hv vr) (roots v s hv vs)).symm
  have mem (u : Point k 2) (h : u∈({p,q} : Finset _)) : v∈(D.rulingMap u.rep).range := by
    rw [eq] at h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact vr
    · exact Finset.mem_singleton.mp h ▸ vs
  have h0 : D.horizontal w≠0 := fun h ↦ na (hw.symm.trans h)
  have vp : v∈(D.rulingMap p.rep).range := mem p (Finset.mem_insert_self ..)
  have vq : v∈(D.rulingMap q.rep).range := mem q (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
  have dif := D.vertical_difference (p:=p) wp vp (hw.trans hv.symm) h0
  have diq := D.vertical_difference (p:=q) wq vq (hw.trans hv.symm) h0
  have second := sub_eq_zero.mp (samePoint_of_common ne dif diq)
  exact D.output.injective (Prod.ext (hw.trans hv.symm) second)

end DimensionGrowth.SingleLineCubicScroll.Frame
