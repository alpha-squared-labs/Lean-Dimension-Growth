/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.SectionPairs
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}
variable {g : ι → Vec k n}

variable [Infinite k] {h : Vec k n} {F P Q B D : Poly k n} {S : Submodule k (Vec k n)}


def aligned (S : Submodule k (Vec k n)) (P Q B D : Poly k n) :=
  ∀ x ∈ S, eval x P = eval x B ∧ eval x Q = eval x D

theorem matching {l : Vec k n} (p : Presentation F h P Q) (q : Presentation F l B D)
    (pr : primeOn (flat h ⊓ flat l) P) (vis : visible (flat h ⊓ flat l) Q) :
    relates (flat h ⊓ flat l) P Q B D ∨ relates (flat h ⊓ flat l) P Q D B :=
  paired p.fst q.fst q.snd pr vis (fun x hx ↦ (p.factor x hx.1).trans (q.factor x hx.2).symm)

theorem adjust {l : Vec k n} (q : Presentation F l B D)
    (hit : relates S P Q B D) :
    ∃ X Y, Presentation F l X Y ∧ aligned S P Q X Y ∧
      (scales (flat l) B D → scales (flat l) X Y) := by
  obtain ⟨c,hc,e⟩ := hit
  refine ⟨_,_,q.scale (inv_ne_zero hc),?_,?_⟩
  · intro x hx
    obtain ⟨u,v⟩ := e x hx
    rw [map_mul,eval_C,map_mul,eval_C,inv_inv,u,v,inv_mul_cancel_left₀ hc]
    exact ⟨rfl,rfl⟩
  · rintro ⟨a,eq⟩
    refine ⟨a*c⁻¹*c⁻¹,?_⟩
    intro x hx
    rw [map_mul,eval_C,map_mul,eval_C,inv_inv,eq x hx]
    field_simp

theorem scales.flip (e : scales S P Q) (pos : visible S P) : scales S Q P := by
  obtain ⟨c,eq⟩ := e
  obtain ⟨x,hx,nz⟩ := pos
  have ne := left_ne_zero_of_mul ((eq x hx) ▸ nz : c * eval x Q ≠ 0)
  exact ⟨c⁻¹,fun y hy ↦ by rw [eq y hy,inv_mul_cancel_left₀ ne]⟩

theorem chooseAligned {l : Vec k n} (p : Presentation F h P Q) (q : Presentation F l B D)
    (pr : primeOn (flat h ⊓ flat l) P) (vis : visible (flat h ⊓ flat l) Q) :
    ∃ X Y, Presentation F l X Y ∧ aligned (flat h ⊓ flat l) P Q X Y ∧
      (scales (flat l) B D → scales (flat l) X Y) := by
  rcases matching p q pr vis with one|two
  · exact adjust q one
  obtain ⟨X,Y,r,v,sub⟩ := adjust q.swap two
  exact ⟨X,Y,r,v,fun s ↦ sub (s.flip q.left.visible)⟩

theorem directAgreement {T : Submodule k (Vec k n)} (sub : T ≤ S)
    (agree : aligned T P Q B D) (pos : visible T P)
    (rel : relates S P Q B D) : aligned S P Q B D := by
  obtain ⟨c,_,eq⟩ := rel
  obtain ⟨x,hx,nz⟩ := pos
  have one : c = 1 := mul_right_cancel₀ nz
    (((eq x (sub hx)).1.symm.trans (agree x hx).1.symm).trans (one_mul _).symm)
  intro y hy
  obtain ⟨u,v⟩ := eq y hy
  rw [one,one_mul] at u v
  exact ⟨u.symm,v⟩

theorem compatiblePair {T : Submodule k (Vec k n)} (sub : T ≤ S)
    (agree : aligned T P Q B D) (pos : visible T P)
    (cases : ¬ scales T P Q ∨ scales S P Q)
    (rel : relates S P Q B D ∨ relates S P Q D B) : aligned S P Q B D := by
  rcases rel with ok|⟨c,hc,eq⟩
  · exact directAgreement sub agree pos ok
  have t : scales T P Q := by
    refine ⟨c⁻¹,?_⟩
    intro x hx
    rw [(agree x hx).2,(eq x (sub hx)).1,inv_mul_cancel_left₀ hc]
  obtain ⟨a,ea⟩ := cases.resolve_left (not_not.mpr t)
  have ne : a ≠ 0 := by
    obtain ⟨x,hx,nz⟩ := pos
    exact left_ne_zero_of_mul (show a*eval x Q ≠ 0 by rwa [← ea x (sub hx)])
  apply directAgreement sub agree pos
  refine ⟨(c*a)⁻¹,inv_ne_zero (mul_ne_zero hc ne),?_⟩
  intro x hx
  obtain ⟨u,v⟩ := eq x hx
  rw [u,ea x hx,v]
  constructor <;> field_simp

theorem flatLarge (dim : 7 ≤ n) (ne : h ≠ 0) : 6 ≤ finrank k (flat h) :=
  Nat.le_of_succ_le_succ (dim.trans_eq (flatRank ne).symm)

theorem Presentation.overlap (p : Presentation F h P Q) (dim : 7 ≤ n)
    (ne : h ≠ 0) (esc : spread U g) :
    ∀ᶠ j in U, primeOn (flat h ⊓ flat (g j)) P ∧ visible (flat h ⊓ flat (g j)) Q :=
  (p.left.cut p.fst (flatLarge dim ne) esc).and
    (keepVisible esc ((by decide : 2 ≤ 6).trans (flatLarge dim ne)) p.right.visible)

end DimensionGrowth.SharpTest

