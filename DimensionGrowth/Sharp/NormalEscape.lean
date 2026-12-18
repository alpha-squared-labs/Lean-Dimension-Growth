/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}

structure Moving (U : Ultrafilter ι) (A : ι → Submodule k (Vec k n)) : Prop where
  two : ∀ᶠ i in U, finrank k (A i) = 2
  escapes : ∀ T : Submodule k (Vec k n), T ≠ ⊤ → ∀ᶠ i in U, ¬ A i ≤ T
  avoids : ∀ a : Vec k n, a ≠ 0 → ∀ᶠ i in U, a ∉ A i

theorem rankOneSpan {S : Submodule k (Vec k n)} {a : Vec k n} (ha : a ∈ S)
    (ne : a ≠ 0) (le : finrank k S ≤ 1) : k ∙ a = S :=
  Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem ..).mpr ha)
    (le.trans_eq (finrank_span_singleton ne).symm)

theorem properRank {S : Submodule k (Vec k n)} (hs : finrank k S < n) : S ≠ ⊤ := by
  intro e
  rw [e,finrank_top,finrank_fin_fun] at hs
  exact (lt_irrefl _) hs

theorem smallMeet {S T : Submodule k (Vec k n)} (size : finrank k S=2) (miss : ¬ S ≤ T) :
    finrank k (S ⊓ T : Submodule k _) ≤ 1 := by
  by_contra! rank
  have eq : S ⊓ T = S := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  exact miss (eq ▸ (inf_le_right : S ⊓ T ≤ T))

theorem meetFixed {S T : Submodule k (Vec k n)} (hs : finrank k S=2) (ne : S ≠ T)
    (ht : finrank k T=2) (move : Moving U A) (hn : 5 ≤ n)
    (one : ∀ᶠ i in U, ¬Disjoint S (A i)) (two : ∀ᶠ i in U, ¬Disjoint T (A i)) : False := by
  have small := smallMeet hs (show ¬ S ≤ T from fun le ↦ ne (Submodule.eq_of_le_of_finrank_le le (by omega)))
  have proper : S ⊔ T ≠ ⊤ := properRank (by
    have := Submodule.finrank_sup_add_finrank_inf_eq S T
    omega)
  have meet : ∀ᶠ i in U, ∃ a ∈ S ⊓ T, a ≠ (0 : Vec k n) ∧ a ∈ A i := by
    filter_upwards [move.two,move.escapes _ proper,one,two] with i rank miss si ti
    rw [Submodule.disjoint_def] at si ti
    push Not at si ti
    obtain ⟨a,sa,ia,na⟩ := si
    obtain ⟨b,tb,ib,nb⟩ := ti
    have eq := rankOneSpan (show b ∈ A i ⊓ (S ⊔ T) from
      ⟨ib,(le_sup_right : T ≤ S ⊔ T) tb⟩) nb (smallMeet rank miss)
    have mem : a ∈ k ∙ b := by rw [eq]; exact ⟨ia,(le_sup_left : S ≤ S ⊔ T) sa⟩
    exact ⟨a,⟨sa,((Submodule.span_singleton_le_iff_mem ..).mpr tb) mem⟩,na,ia⟩
  obtain ⟨_,a,ha,na,_⟩ := meet.exists
  obtain ⟨i,⟨b,hb,nb,ib⟩,out⟩ := (meet.and (move.avoids _ na)).exists
  apply out
  apply ((Submodule.span_singleton_le_iff_mem ..).mpr ib)
  rwa [rankOneSpan hb nb small]

theorem movingPlane (move : Moving U A) (hn : 5 ≤ n) :
    ∃ P : Submodule k (Vec k n), finrank k P ≤ 2 ∧
      ∀ S : Submodule k (Vec k n), finrank k S = 2 → ¬ S ≤ P → ∀ᶠ i in U, Disjoint S (A i) := by
  by_cases bad : ∃ P : Submodule k (Vec k n), finrank k P = 2 ∧ ∀ᶠ i in U, ¬Disjoint P (A i)
  · obtain ⟨P,r,h⟩ := bad
    refine ⟨P,r.le,?_⟩
    intro S s out
    exact (U.em _).resolve_right (fun t ↦ meetFixed s (fun e ↦ out e.le) r move hn t h)
  refine ⟨⊥,by simp,?_⟩
  exact fun S s _ ↦ (U.em _).resolve_right (fun t ↦ bad ⟨S,s,t⟩)

end DimensionGrowth.SharpTest

