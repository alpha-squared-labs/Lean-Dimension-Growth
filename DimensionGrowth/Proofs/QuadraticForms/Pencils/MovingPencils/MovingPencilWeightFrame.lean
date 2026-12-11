/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.WeightedPencilFlag

/-! Complete the intrinsic three-step pencil flag to a geometric
basis carrying the weights of the original quotient columns. -/

public noncomputable section
open Module Submodule
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private def flagStep (U V : Submodule k (Vec k n)) : Prop :=
  U ≤ V ∧ finrank k U+1=finrank k V

private structure FlagInterval (V U : Submodule k (Vec k n)) (d : ℕ) where
  space : ℕ → Submodule k (Vec k n)
  start : space 0 = V
  finish : space d = U
  steps : ∀ j<d, flagStep (space (j+1)) (space j)

private theorem flagInterval_exists {V U : Submodule k (Vec k n)} (inc : U ≤ V)
    {d : ℕ} (size : finrank k U+d=finrank k V) : Nonempty (FlagInterval V U d) := by
  induction d generalizing U with
  | zero =>
    have same := Submodule.eq_of_le_of_finrank_eq inc (by simpa only [Nat.add_zero] using size)
    exact ⟨⟨fun _ ↦ V,rfl,same.symm,fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩⟩
  | succ d ih =>
    obtain ⟨v,hv,out⟩ : ∃ v∈V, v∉U := by
      by_contra! all
      have := Submodule.finrank_mono (show V ≤ U from all)
      omega
    let Z := U ⊔ k ∙ v
    have sz : finrank k Z=finrank k U+1 := Submodule.finrank_sup_span_singleton out
    have inz : Z ≤ V := sup_le inc ((span_singleton_le_iff_mem _ _).mpr hv)
    obtain ⟨f⟩ := ih inz (by omega)
    let T (j : ℕ) := if j≤d then f.space j else U
    refine ⟨⟨T,by simpa [T] using f.start,by simp [T],?_⟩⟩
    intro j hj
    by_cases h : j<d
    · simpa only [T,ite_eq_left (Nat.succ_le_of_lt h),ite_eq_left h.le] using f.steps j h
    · have eq : j=d := by omega
      subst j
      simpa only [T,ite_eq_right (Nat.not_succ_le_self d),ite_eq_left le_rfl,f.finish] using
        (show flagStep U Z from ⟨le_sup_left,sz.symm⟩)

private def joinFlagIntervals {V D U : Submodule k (Vec k n)} {d e : ℕ}
    (p : FlagInterval V D d) (q : FlagInterval D U e) : FlagInterval V U (d+e) where
  space j := if j≤d then p.space j else q.space (j-d)
  start := by simp [p.start]
  finish := by
    by_cases he : e=0
    · subst e
      simp only [Nat.add_zero,ite_eq_left le_rfl,p.finish]
      exact q.start.symm.trans q.finish
    · rw [ite_eq_right (by omega),Nat.add_sub_cancel_left,q.finish]
  steps j hj := by
    rcases lt_trichotomy j d with before | rfl | after
    · simpa only [ite_eq_left (Nat.succ_le_of_lt before),ite_eq_left before.le] using p.steps j before
    · have he : 0<e := by omega
      simp only [ite_eq_right (Nat.not_succ_le_self j),ite_eq_left le_rfl,p.finish]
      simpa only [Nat.add_sub_cancel_left,q.start] using q.steps 0 he
    · simp only [ite_eq_right (by omega : ¬j+1≤d),ite_eq_right (not_le_of_gt after)]
      rw [show j+1-d=(j-d)+1 by omega]
      exact q.steps (j-d) (by omega)

/-- Adapt a single inverse weight permutation to all three intrinsic
spaces. The basis is built in the original coordinate vector space,
and all four quotient bases are read off consecutive runs of columns. -/
theorem movingPencil_weightFrame (w : Vec ℝ n) (W D S : Submodule k (Vec k n))
    (wd : W ≤ D) (ds : D ≤ S) :
    ∃ (σ : Equiv.Perm (Fin n)) (x : Fin n → Vec k n),
      (∀ i,supportedAtWeight w (w (σ i)) (x i)) ∧ span k (Set.range x)=⊤ ∧
      columnTailSpan x (n-finrank k S)=S ∧ columnTailSpan x (n-finrank k D)=D ∧
      columnTailSpan x (n-finrank k W)=W := by
  have ns : finrank k S ≤ n := by simpa using Submodule.finrank_le S
  have nd := Submodule.finrank_mono ds
  have nw := Submodule.finrank_mono wd
  let a := n-finrank k S
  let b := finrank k S-finrank k D
  let c := finrank k D-finrank k W
  let d := finrank k W
  have ha : finrank k S+a=n := by dsimp [a]; omega
  have hb : finrank k D+b=finrank k S := by dsimp [b]; omega
  have hc : finrank k W+c=finrank k D := by dsimp [c]; omega
  have total : a+(b+(c+d))=n := by dsimp [d]; omega
  obtain ⟨t⟩ := flagInterval_exists (V:=⊤) (U:=S) le_top (d:=a) (by simpa using ha)
  obtain ⟨s⟩ := flagInterval_exists ds hb
  obtain ⟨u⟩ := flagInterval_exists wd hc
  obtain ⟨v⟩ := flagInterval_exists (V:=W) (U:=⊥) bot_le (d:=d) (by simp [d])
  let f := joinFlagIntervals t (joinFlagIntervals s (joinFlagIntervals u v))
  obtain ⟨σ,x,sup,all⟩ := pencil_weightedFlag w f.space f.start (fun j hj ↦ f.steps j (total ▸ hj))
  have hit {V D U : Submodule k (Vec k n)} {r e : ℕ} (p : FlagInterval V D r) (q : FlagInterval D U e)
      (j : ℕ) : (joinFlagIntervals p q).space (r+j)=q.space j := by
    by_cases zero : j=0
    · subst j
      simp [joinFlagIntervals,p.finish,q.start]
    · simp only [joinFlagIntervals,ite_eq_right (by omega : ¬r+j≤r),Nat.add_sub_cancel_left]
  refine ⟨σ,x,sup,(columnTailSpan_zero x).symm.trans ((all 0 (Nat.zero_le _)).trans f.start),?_,?_,?_⟩
  · exact (all a (by omega)).trans (by simpa [f,joinFlagIntervals] using t.finish)
  · rw [show n-finrank k D=a+b by omega,all _ (by omega)]
    change (joinFlagIntervals t _).space (a+b)=D
    rw [hit]
    simpa [joinFlagIntervals] using s.finish
  · rw [show n-finrank k W=a+(b+c) by omega,all _ (by omega)]
    change (joinFlagIntervals t _).space (a+(b+c))=W
    rw [hit,hit]
    simpa [joinFlagIntervals] using u.finish

end DimensionGrowth
