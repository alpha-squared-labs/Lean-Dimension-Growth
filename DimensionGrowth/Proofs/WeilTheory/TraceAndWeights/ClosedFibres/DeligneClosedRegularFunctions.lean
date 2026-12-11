/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.FiniteField
public import Mathlib.RingTheory.Nullstellensatz

/-! On a closed affine geometric locus the local rational formulae in
the phase definition give a single polynomial on the entire locus. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne

variable {K : Type} [Field K] {n : ℕ} (S : Set (Vec K n)) (v : Vec K n → K)

private def regularDenominators : Ideal (Poly K n) where
  carrier := {b | ∃ a : Poly K n, ∀ x ∈ S, eval x a = v x * eval x b}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro b c ⟨f,hf⟩ ⟨g,hg⟩
    exact ⟨f+g,fun x hx ↦ by rw [map_add,map_add,hf x hx,hg x hx,mul_add]⟩
  smul_mem' := by
    rintro c b ⟨f,hf⟩
    exact ⟨c*f,fun x hx ↦ by change _ = _ * eval x (c*b); rw [map_mul,map_mul,hf x hx]; ring⟩

theorem closed_regular_polynomial [IsAlgClosed K] (closed : zeroLocus K (vanishingIdeal K S) = S)
    (regular : regOn S v) : ∃ P : Poly K n, ∀ x ∈ S, eval x P = v x := by
  let I := regularDenominators S v
  have inside : vanishingIdeal K S ≤ I := fun p hp ↦ ⟨0,fun x hx ↦ by
    have h : eval x p = 0 := hp x hx
    simp [h]⟩
  have one : (1 : Poly K n) ∈ I := by
    by_contra absent
    have proper : I ≠ ⊤ := fun h ↦ absent (h ▸ Submodule.mem_top)
    obtain ⟨M,hM,sub⟩ := Ideal.exists_le_maximal I proper
    obtain ⟨x,hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
    have zero (b : Poly K n) (hb : b ∈ I) : eval x b = 0 :=
      mem_vanishingIdeal_singleton_iff x b |>.mp (hx ▸ sub hb)
    have mem : x ∈ S := closed ▸ fun f hf ↦ zero f (inside hf)
    obtain ⟨a,b,nb,h⟩ := regular x mem
    have den : b*b ∈ I := by
      refine ⟨a*b,fun y hy ↦ ?_⟩
      rw [map_mul,map_mul]
      by_cases hb : eval y b = 0
      · simp [hb]
      · rw [← h y hy hb,mul_assoc]
    exact (mul_ne_zero nb nb) ((map_mul (eval x) b b).symm.trans (zero _ den))
  obtain ⟨P,hP⟩ := one
  exact ⟨P,fun x hx ↦ by simpa using hP x hx⟩

end DimensionGrowth.Deligne
