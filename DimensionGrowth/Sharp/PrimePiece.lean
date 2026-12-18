/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ChowDimension
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type} {n a r : ℕ}
variable {F P : Poly k 4} {e : Fin (r+1) ≃ ConicTestGrid}

theorem primePiece {I : Ideal (Poly k n)} (pr : I.IsPrime)
    {S : Set (Vec k n)} (lo : vanishingIdeal k S ≤ I)
    {G : Poly k n} (nz : G ∉ I) [Fintype ι] (T : ι → Set (Vec k n))
    (covers : ∀ z ∈ S, eval z G ≠ 0 → ∃ i, z ∈ T i) :
    ∃ i, vanishingIdeal k (S ∩ T i) ≤ I := by
  by_contra! bad
  have sel (i : ι) : ∃ f ∈ vanishingIdeal k (S ∩ T i), f ∉ I := by
    by_contra! b
    exact bad i (fun f hf ↦ b f hf)
  choose f mem out using sel
  have van : G * ∏ i, f i ∈ vanishingIdeal k S := by
    intro z hz
    change eval z (G * ∏ i, f i) = 0
    rw [map_mul,map_prod]
    by_cases h : eval z G = 0
    · rw [h,zero_mul]
    obtain ⟨i,hi⟩ := covers z hz h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (show eval z (f i) = 0 from mem i z ⟨hz,hi⟩),mul_zero]
  have h := (pr.mem_or_mem (lo van)).resolve_left nz
  obtain ⟨i,_,hi⟩ := pr.prod_mem_iff.mp h
  exact out i hi

theorem dimBelow {I : Ideal (Poly k n)} (pr : IsProjectiveIdeal I)
    {d δ : ℕ} (dg : DimDegree I d δ) {S : Set (Vec k n)}
    (lo : vanishingIdeal k S ≤ I) : (↑(d+1) : WithBot ℕ∞) ≤ affineDim S := by
  have fixed : vanishingIdeal k (zeroLocus k (vanishingIdeal k S)) = vanishingIdeal k S :=
    le_antisymm (fun _ hf z hz ↦ hf z (fun _ hg ↦ hg z hz)) (le_vanishingIdeal_zeroLocus _)
  have b := affineDim_mono (zeroLocus_anti_mono (K:=k) lo)
  rw [affineDim,(vanishingIdeal_zeroLocus_eq_radical I).trans pr.2.1.radical,
    coneDimension_of_dimDegree _ pr dg,affineDim,
    fixed] at b
  exact b

abbrev Piece (k : Type) [Field k] (n : ℕ) := Ideal (Poly k n) × ℕ × ℕ

def GoodPiece (S : Set (Vec k n)) (t : Piece k n) :=
  IsProjectiveIdeal t.1 ∧ 0 < t.2.2 ∧ DimDegree t.1 t.2.1 t.2.2 ∧
    (t.2.1 = 0 ∨ (t.2.1 = 1 ∧ 2 ≤ affineDim (S ∩ zeroLocus k t.1)))

end DimensionGrowth.SharpTest

