/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkSlopeMass
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkFredholmCoefficients
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
import Mathlib.Tactic

/-! Summing the positive parts of the contributions of distinct lattice
indices gives the integrated simplex count exactly. -/
@[expose] public noncomputable section
open Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {J : Type} [Fintype J]

theorem dworkLattice_count (T : Finset (J →₀ ℕ)) (j : ℕ) :
    (T.filter (fun w ↦ dworkWeight w=j)).card≤(Fintype.card J).multichoose j := by
  classical
  let U := T.filter (fun w ↦ dworkWeight w=j)
  let a (w : U) : {v : J →₀ ℕ // v.sum (fun _ ↦ id)=j} := ⟨w.val,by
    have e := (mem_filter.mp w.property).2
    simpa only [id_eq,Finsupp.sum_fintype w.val (fun _ ↦ id) (fun _ ↦ rfl),dworkWeight] using e⟩
  have inj : Function.Injective a := by intro i k h; exact Subtype.ext (congrArg (fun z : {v : J →₀ ℕ // v.sum (fun _ ↦ id)=j} ↦ z.val) h)
  simpa only [Fintype.card_coe,Sym.card_sym_eq_multichoose] using
    Fintype.card_le_of_injective ((Sym.equivNatSum J j).symm ∘ a) ((Sym.equivNatSum J j).symm.injective.comp inj)

theorem dworkLattice_mass (s : Finset (J →₀ ℕ)) (X : ℝ) :
    (s.card:ℝ)*X-(dworkMinorWeight s:ℝ)≤dworkSimplexMass (Fintype.card J) X := by
  classical
  let bins := range (⌈X⌉₊+1)
  let weight (w : J →₀ ℕ) (j : ℕ) := if dworkWeight w=j then max (X-j) 0 else 0
  have single (w) : X-dworkWeight w≤∑ j∈bins,weight w j := by
    by_cases inside : dworkWeight w∈bins
    · simpa [weight,inside] using le_max_left (X-(dworkWeight w:ℝ)) 0
    · have bound : ⌈X⌉₊≤dworkWeight w := by simp [bins] at inside; omega
      have xle : X≤(dworkWeight w:ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast bound)
      simp [weight,inside,xle]
  have count (j) : (∑ w∈s,weight w j)≤((Fintype.card J).multichoose j:ℝ)*max (X-j) 0 := by
    simp only [weight,←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast dworkLattice_count s j) (le_max_right ..)
  calc
    _ = ∑ w∈s,(X-(dworkWeight w:ℝ)) := by simp [sum_sub_distrib,dworkMinorWeight,nsmul_eq_mul]
    _ ≤ ∑ w∈s,∑ j∈bins,weight w j := sum_le_sum (fun w _ ↦ single w)
    _ = ∑ j∈bins,∑ w∈s,weight w j := sum_comm
    _ ≤ _ := sum_le_sum (fun j _ ↦ count j)

end DimensionGrowth.BettiPhaseGraph
