/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightHomSpectrum
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveDualTraceConjugationMultiset

/-! Positive Frobenius power traces of tensor products detect the product
of each pair of nonzero roots. -/
public noncomputable section
open Stacks.EtaleCohomology
namespace DimensionGrowth

private theorem pairPowerSum (A B : Multiset ℂ) (N : ℕ) :
    (((A ×ˢ B).map (fun p ↦ p.1 * p.2)).map (· ^ N)).sum =
      (A.map (· ^ N)).sum * (B.map (· ^ N)).sum := by
  induction A using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.cons_product,Multiset.map_add,Multiset.sum_add,Multiset.map_cons,
      Multiset.sum_cons,add_mul,ih]
    simp [Multiset.map_map,mul_pow,Multiset.sum_map_mul_left]

/-- If the positive power traces of C are the products of those of A and B,
each nonzero product of an A-root and a B-root is a C-root. -/
theorem mem_roots_of_powerSumProduct (A B C : Multiset ℂ)
    (eq : ∀ N : ℕ, 0 < N → (C.map (· ^ N)).sum = (A.map (· ^ N)).sum * (B.map (· ^ N)).sum)
    {a b : ℂ} (ha : a ∈ A) (hb : b ∈ B) (nz : a*b ≠ 0) : a*b ∈ C := by
  classical
  let D := (A ×ˢ B).map (fun p ↦ p.1 * p.2)
  have same := filter_ne_zero_eq_of_forall_sum_map_pow_eq (A := D) (B := C)
    (fun N pos ↦ (eq N pos).trans (pairPowerSum A B N).symm)
  have h : a*b ∈ D := Multiset.mem_map.mpr ⟨(a,b),Multiset.mem_product.mpr ⟨ha,hb⟩,rfl⟩
  exact (Multiset.mem_filter.mp (same ▸ Multiset.mem_filter.mpr ⟨h,nz⟩ : a*b ∈ C.filter (· ≠ 0))).1

end DimensionGrowth
