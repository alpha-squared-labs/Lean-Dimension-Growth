/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveConstantTower
import Mathlib.LinearAlgebra.Trace

/-! Passage from the rational 2-adic trace formula, indexed by all
integer degrees, to the complex alternating sum for the point count. -/

@[expose] public noncomputable section
open CategoryTheory Module
namespace DimensionGrowth.Marmon
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "K" => ℚ_[2]
variable (ι : K →+* ℂ)

private theorem finiteComplexFibre (V : ModuleCat.{1} K) [Module.Finite K V] :
    Module.Finite ℂ ((ModuleCat.extendScalars.{0,0,1} ι).obj V) := by
  let := ι.toAlgebra
  have e : (inferInstance : Module K ℂ) = Module.compHom ℂ ι := Module.ext' _ _ (by intro a z; rfl)
  cases e
  exact Module.Finite.base_change K ℂ V

local notation "base" => ModuleCat.extendScalars.{0,0,1} ι

/-- Coordinates in the small universe for a geometric cohomology group
after extending its actual rational coefficients via the chosen embedding. -/
abbrev complexCoordinates (V : ModuleCat.{1} K) :=
  Fin (finrank ℂ ((base).obj V)) → ℂ

@[no_expose] def complexCoordinatesEquiv (V : ModuleCat.{1} K) [Module.Finite K V] :
    complexCoordinates ι V ≃ₗ[ℂ] (base).obj V := by
  have := finiteComplexFibre ι V
  exact (finBasis ℂ ((base).obj V)).equivFun.symm

def complexFrobenius {V : ModuleCat.{1} K} [Module.Finite K V] (F : V ⟶ V) :
    Module.End ℂ (complexCoordinates ι V) :=
  (complexCoordinatesEquiv ι V).symm.conj ((base).map F).hom

/-- The trace of this Frobenius in complex coordinates is the image
of the trace of the rational operator. -/
theorem complexFrobenius_trace {V : ModuleCat.{1} K} [Module.Finite K V] (F : V ⟶ V) :
    LinearMap.trace ℂ _ (complexFrobenius ι F) = ι (LinearMap.trace K V F.hom) := by
  rw [complexFrobenius, LinearMap.trace_conj']
  let := ι.toAlgebra
  exact LinearMap.trace_baseChange F.hom ℂ

variable (V : ℤ → ModuleCat.{1} K) (F : ∀ i, V i ⟶ V i)

/-- In the geometric range the integer-indexed finite sum of the
2-adic trace formula is exactly the ordinary alternating finite sum. -/
theorem rationalEulerTrace_eq_sum (d : ℕ) (range : ∀ i : ℤ, Nontrivial (V i) → 0 ≤ i ∧ i ≤ 2*(d : ℤ)) :
    (∑ᶠ i : ℤ, (if Even i then (1 : K) else -1) * LinearMap.trace K (V i) (F i).hom) =
      ∑ m ∈ Finset.range (2*d+1), (-1 : K)^m * LinearMap.trace K (V m) (F m).hom := by
  classical
  let t (i : ℤ) := (if Even i then (1 : K) else -1) * LinearMap.trace K (V i) (F i).hom
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  let I := (Finset.range (2*d+1)).map e
  have hs : Function.support t ⊆ (I : Set ℤ) := by
    intro i hi
    by_cases nontrivial : Nontrivial (V i)
    · obtain ⟨lo,up⟩ := range i nontrivial
      exact Finset.mem_map.mpr ⟨i.toNat,Finset.mem_range.mpr (by omega),Int.toNat_of_nonneg lo⟩
    · have := not_nontrivial_iff_subsingleton.mp nontrivial
      exact (hi (by simp [t, Subsingleton.elim (F i).hom 0])).elim
  change (∑ᶠ i, t i) = _
  rw [finsum_eq_sum_of_support_subset t hs, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro m _
  change (if Even (m : ℤ) then (1 : K) else -1) * _ = _
  by_cases even : Even m
  · simp [e, even, even.neg_one_pow]
  · simp [e, even, (Nat.not_even_iff_odd.mp even).neg_one_pow]

variable [∀ i, Module.Finite K (V i)]

/-- The point-count identity needed for a smooth fibre follows from
the rational trace identity and its actual range of support. -/
theorem arithmeticTrace_to_complex (d N : ℕ) (range : ∀ i : ℤ, Nontrivial (V i) → 0 ≤ i ∧ i ≤ 2*(d : ℤ))
    (trace : (N : K) = ∑ᶠ i : ℤ, (if Even i then (1 : K) else -1) * LinearMap.trace K (V i) (F i).hom) :
    (N : ℂ) = ∑ i ∈ Finset.range (2*d+1), (-1 : ℂ)^i *
      LinearMap.trace ℂ _ (complexFrobenius ι (F i)) := by
  rw [rationalEulerTrace_eq_sum V F d range] at trace
  simpa only [map_natCast, map_sum, map_mul, map_pow, map_neg, map_one, complexFrobenius_trace]
    using congrArg ι trace

end DimensionGrowth.Marmon
