/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Flags
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes

/-! The actual geometric endpoint opens obtained by deleting a bounded
list of hyperplanes have a single equation for their complement. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem hyperplaneListPolynomial {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (V : List (Submodule K (Vec K (n+1)))) (dim : ∀ U ∈ V, finrank K U = n) :
    ∃ P : Poly K (n+1), P.totalDegree ≤ V.length ∧
      ∀ x, eval x P ≠ 0 ↔ ∀ U ∈ V, x ∉ U := by
  induction V with
  | nil => exact ⟨1,by simp,by simp⟩
  | cons U V ih =>
    obtain ⟨L,deg,_,_,zeros⟩ := hyperplaneFactor U (dim U (by simp)) 0 (by simp)
    obtain ⟨Q,bound,mem⟩ := ih (fun W hW ↦ dim W (List.mem_cons_of_mem _ hW))
    refine ⟨L*Q,(totalDegree_mul _ _).trans (by simp only [deg,List.length_cons]; omega),fun x ↦ ?_⟩
    have atU : eval x L = 0 ↔ x ∈ U := (Set.ext_iff.mp zeros x).symm
    simp only [map_mul,mul_ne_zero_iff,mem,List.forall_mem_cons]
    exact and_congr_left' (not_congr atU)

/-- The degree bound counts the deleted hyperplanes, including repetitions.
The polynomial is defined over the geometric field of the original coordinates. -/
theorem admissibleOpen_principal {k : Type} [Field k] {n b : ℕ}
    {H : Submodule (Alg k) (Vec (Alg k) n)} {O : Set (Vec (Alg k) n)} (adm : admissibleOpen H O b) :
    ∃ P : Poly (Alg k) n, P.totalDegree ≤ b ∧ ∀ x, x ∈ O ↔ eval x P ≠ 0 := by
  obtain ⟨_,V,hH,size,dim,opens,_⟩ := adm
  cases n with
  | zero => have := dim H hH; omega
  | succ n =>
    obtain ⟨P,deg,test⟩ := hyperplaneListPolynomial V (fun U hU ↦ Nat.add_right_cancel (dim U hU))
    exact ⟨P,deg.trans size,fun x ↦ opens ▸ (test x).symm⟩

theorem admissibleOpen_complement_algebraic {k : Type} [Field k] {n b : ℕ}
    {H : Submodule (Alg k) (Vec (Alg k) n)} {O : Set (Vec (Alg k) n)} (adm : admissibleOpen H O b) :
    algebraicSet Oᶜ := by
  obtain ⟨P,_,test⟩ := admissibleOpen_principal adm
  have zero (x : Vec (Alg k) n) : x ∈ Oᶜ ↔ eval x P = 0 := by
    change x ∉ O ↔ _
    rw [test,not_not]
  exact Set.Subset.antisymm (fun x hx ↦ (zero x).mpr (hx P (fun y hy ↦ (zero y).mp hy)))
    (zeroLocus_vanishingIdeal_le _)

end DimensionGrowth
