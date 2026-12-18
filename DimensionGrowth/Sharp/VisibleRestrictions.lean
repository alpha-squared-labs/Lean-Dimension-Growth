/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.PatchPlanes
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}
variable {g : ι → Vec k n}


abbrev flat (h : Vec k n) := (dotProductEquiv k _ h).ker

theorem flatRank {h : Vec k n} (ne : h ≠ 0) :
    finrank k (flat h) + 1 = n := by
  have eq := Module.Dual.finrank_ker_add_one_of_ne_zero ((dotProductEquiv k _).map_ne_zero_iff.mpr ne)
  rwa [finrank_fin_fun] at eq

theorem rankCut (S : Submodule k (Vec k n)) {h : Vec k n} (ne : h ≠ 0) :
    finrank k S ≤ finrank k (S ⊓ flat h : Submodule k _) + 1 := by
  have := Submodule.finrank_sup_add_finrank_inf_eq S (flat h)
  have cap := (S ⊔ flat h : Submodule k _).finrank_le.trans_eq (finrank_fin_fun k)
  have d := flatRank ne
  have add := Nat.add_le_add_right (cap.trans_eq d.symm) (finrank k (S ⊓ flat h : Submodule k _))
  rw [this] at add
  exact Nat.le_of_add_le_add_right (by simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using add : finrank k S + finrank k (flat h) ≤ (finrank k (S ⊓ flat h : Submodule k _) + 1) + finrank k (flat h))

theorem spread.pull (esc : spread U g) {L : Vec k m →ₗ[k] Vec k n} (inj : Function.Injective L) :
    spread U (fun i ↦ dualRows L (g i)) := by
  have sur : Function.Surjective (dualRows L) :=
    (dotProductEquiv k _).symm.surjective.comp
      ((LinearMap.dualMap_surjective_iff.mpr inj).comp (dotProductEquiv k _).surjective)
  intro T ne
  have gap : T.comap (dualRows L) ≠ ⊤ := by
    intro eq
    apply ne
    apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := sur x
    exact (show y ∈ T.comap (dualRows L) by rw [eq];exact Submodule.mem_top)
  exact esc _ gap

theorem dense [Infinite k] (esc : spread U g) (hn : 2 ≤ n)
    (P : Poly k n) (z : ∀ᶠ i in U, ∀ x, g i ⬝ᵥ x = 0 → eval x P = 0) : P = 0 := by
  by_contra ne
  let A (i) := k ∙ g i
  have rich : broad U A := by
    intro T nt
    filter_upwards [esc T nt] with i hi
    exact fun sub ↦ hi (sub (Submodule.mem_span_singleton_self _))
  have small : ∀ᶠ i in U, finrank k (A i) ≤ 1 := by
    filter_upwards [esc.nonzero (by omega)] with i nz
    exact (finrank_span_singleton nz).le
  apply noRays hn rich small _ _ le_rfl ne
  filter_upwards [z] with i hi
  exact fun x hx ↦ hi x (hx _ (Submodule.mem_span_singleton_self _))

def visible (S : Submodule k (Vec k n)) (P : Poly k n) := ∃ x ∈ S, eval x P ≠ 0

def scales (S : Submodule k (Vec k n)) (P Q : Poly k n) :=
  ∃ c : k, ∀ x ∈ S, eval x P = c * eval x Q

theorem keepVisible [Infinite k] (esc : spread U g)
    {S : Submodule k (Vec k n)} (room : 2 ≤ finrank k S) {P : Poly k n} (pos : visible S P) :
    ∀ᶠ i in U, visible (S ⊓ flat (g i)) P := by
  let e : Vec k (finrank k S) ≃ₗ[k] S := LinearEquiv.ofFinrankEq _ _ (finrank_fin_fun _)
  let L := S.subtype.comp e.toLinearMap
  have inj : Function.Injective L := S.subtype_injective.comp e.injective
  apply (U.em _).resolve_right
  intro none
  have zero : linearPullback L P = 0 := by
    apply dense (esc.pull inj) room
    filter_upwards [none] with i miss
    intro v hv
    rw [eval_linearPullback]
    exact Classical.byContradiction (fun bad ↦ miss ⟨L v,⟨(e v).property,(dualDot L (g i) v).symm.trans hv⟩,bad⟩)
  obtain ⟨x,hx,nz⟩ := pos
  obtain ⟨v,eq⟩ := e.surjective ⟨x,hx⟩
  exact nz (by rw [show x = L v from (congrArg Subtype.val eq).symm,←eval_linearPullback,zero,map_zero])

theorem keepDistinct [Infinite k] (esc : spread U g)
    {S : Submodule k (Vec k n)} (room : 3 ≤ finrank k S)
    {P Q : Poly k n} (pos : visible S Q) (diff : ¬ scales S P Q) :
    ∀ᶠ i in U, ¬ scales (S ⊓ flat (g i)) P Q := by
  apply (U.em _).resolve_left
  intro all
  obtain ⟨i,⟨c,eq⟩,vis,ne⟩ := (all.and ((keepVisible esc (by omega) pos).and
    (esc.nonzero (by have := S.finrank_le.trans_eq (finrank_fin_fun k); omega)))).exists
  have nz : visible S (P-C c*Q) := by
    by_contra bad
    apply diff
    refine ⟨c,?_⟩
    intro x hx
    have z : eval x (P-C c*Q) = 0 := Classical.byContradiction fun no ↦ bad ⟨x,hx,no⟩
    rwa [map_sub,map_mul,eval_C,sub_eq_zero] at z
  have many := keepVisible esc (by have := rankCut S ne;omega) vis
  obtain ⟨j,⟨d,e⟩,⟨x,hx,z⟩,⟨y,hy,bad⟩⟩ := (all.and (many.and (keepVisible esc (by omega) nz))).exists
  have cd : c = d := mul_right_cancel₀ z ((eq x hx.1).symm.trans (e x ⟨hx.1.1,hx.2⟩))
  exact bad (by rw [map_sub,map_mul,eval_C,e y hy,cd,sub_self])

end DimensionGrowth.SharpTest

