/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.MultiplicationMinors

/-! The proportionality of complementary minors before taking norms.
Cross multiplication yields an identity of integral ideals even over a
number field with nontrivial class group. -/

public noncomputable section
open Matrix
open scoped BigOperators Classical
namespace DimensionGrowth

variable {R k : Type} [CommRing R] [Field k]
variable {ι κ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

private theorem permuted_minorIdeal (X : Matrix ι ν R) (f : ι → ν) (hf : Function.Injective f) :
    rowMinorIdeal X = Ideal.span (Set.range (fun σ : Equiv.Perm ν ↦ rowMinor X (σ ∘ f))) := by
  apply le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨c,rfl⟩
    by_cases h : Function.Injective c
    · obtain ⟨σ,eq⟩ := Equiv.Perm.exists_extending_pair f c hf h
      have same : σ ∘ f = c := funext eq
      exact Ideal.subset_span ⟨σ,congrArg _ same⟩
    · obtain ⟨i,j,hit,ne⟩ := Function.not_injective_iff.mp h
      have zero : rowMinor X c = 0 := Matrix.det_zero_of_column_eq ne (fun t ↦ by simp [hit])
      rw [zero]; exact Ideal.zero_mem _
  · rintro _ ⟨σ,rfl⟩
    exact Ideal.subset_span (Set.mem_range_self _)

private theorem span_eq_of_sign {τ : Type} (x y : τ → R) (h : ∀ i, x i = y i ∨ x i = -y i) :
    Ideal.span (Set.range x) = Ideal.span (Set.range y) := by
  apply le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_) <;> rintro _ ⟨i,rfl⟩
  · rcases h i with eq | eq
    · rw [eq]; exact Ideal.subset_span (Set.mem_range_self _)
    · rw [eq]; apply (Ideal.span (Set.range y)).neg_mem; exact Ideal.subset_span ⟨i,rfl⟩
  · rcases h i with eq | eq
    · rw [← eq]; exact Ideal.subset_span (Set.mem_range_self _)
    · rw [← neg_eq_iff_eq_neg.mpr eq]; apply (Ideal.span (Set.range x)).neg_mem; exact Ideal.subset_span ⟨i,rfl⟩

/-- For complementary full row frames X and A after scalar extension,
one pair of complementary individual minors cross-multiplies their
original integral minor ideals. The individual minors can vanish. -/
theorem complementaryMinor_ideals (φ : R →+* k) (inj : Function.Injective φ)
    (X : Matrix ι ν R) (A : Matrix κ ν R) (e : ι ⊕ κ ≃ ν)
    (ker : LinearMap.ker (A.map φ).mulVecLin ≤ Submodule.span k (Set.range (X.map φ).row))
    (indep : LinearIndependent k (A.map φ).row) :
    Ideal.span {rowMinor A (e ∘ Sum.inr)} * rowMinorIdeal X =
      Ideal.span {rowMinor X (e ∘ Sum.inl)} * rowMinorIdeal A := by
  obtain ⟨d,sign⟩ := complementary_minor_identity (X.map φ) (A.map φ) ker indep e
  let left := e ∘ Sum.inl
  let right := e ∘ Sum.inr
  let x (σ : Equiv.Perm ν) := rowMinor X (σ ∘ left)
  let a (σ : Equiv.Perm ν) := rowMinor A (σ ∘ right)
  have eq (σ : Equiv.Perm ν) : φ (x σ) = d*φ (a σ) ∨ φ (x σ) = -(d*φ (a σ)) := by
    simpa only [x,a,left,right,Function.comp_assoc,rowMinor_map] using sign σ
  have cross (σ : Equiv.Perm ν) : a 1*x σ = x 1*a σ ∨ a 1*x σ = -(x 1*a σ) := by
    have lift (s t : R) (equal : φ s = φ t ∨ φ s = -(φ t)) : s = t ∨ s = -t :=
      equal.imp (@inj s t) (fun h ↦ inj (h.trans (map_neg φ t).symm))
    apply lift
    simp only [map_mul]
    rcases eq 1 with p | p <;> rcases eq σ with q | q <;> rw [p,q]
    · left; ring
    · right; ring
    · right; ring
    · left; ring
  rw [permuted_minorIdeal X left (e.injective.comp Sum.inl_injective),
      permuted_minorIdeal A right (e.injective.comp Sum.inr_injective),← span_scaled_family,← span_scaled_family]
  exact span_eq_of_sign _ _ cross

end DimensionGrowth
