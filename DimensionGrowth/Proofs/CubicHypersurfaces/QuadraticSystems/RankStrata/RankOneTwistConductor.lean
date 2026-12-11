/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RepresentationTheory.Invariants
import Mathlib.Tactic

/-! The Swan conductor inequality for a rank-one twist is obtained
at each wild ramification group. The formula only uses subgroup
invariants, so a common refinement of upper-numbering intervals works
even if neither tame inertia action has finite image. -/

@[expose] public noncomputable section
open Module Finset
open scoped Classical
namespace DimensionGrowth

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]

def inertiaFixedCodim (ρ : Representation K G V) (I : Subgroup G) : ℕ :=
  finrank K V - finrank K (Representation.invariants (ρ.comp I.subtype))

/-- On an interval where the character is trivial the two invariant
spaces are equal. Every other interval costs at most the full rank. -/
theorem inertiaFixedCodim_twist (ρ τ : Representation K G V) (χ : G →* Kˣ)
    (twist : ∀ g v, τ g v = (χ g : K) • ρ g v) (I : Subgroup G) :
    inertiaFixedCodim τ I ≤ inertiaFixedCodim ρ I + if I ≤ χ.ker then 0 else finrank K V := by
  by_cases trivial : I ≤ χ.ker
  · have equal : (Representation.invariants (τ.comp I.subtype)) = (Representation.invariants (ρ.comp I.subtype)) := by
      ext v
      change (∀ g : I, τ g v = v) ↔ ∀ g : I, ρ g v = v
      have same (g : I) : τ g v = ρ g v := by
        have one : χ g = 1 := trivial g.property
        rw [twist, one, Units.val_one, one_smul]
      simp only [same]
    have sameRank := congrArg (fun S : Submodule K V ↦ finrank K S) equal
    simp only [inertiaFixedCodim, trivial, ite_true, add_zero, sameRank, le_refl]
  · simp only [trivial, ite_false, inertiaFixedCodim]
    omega

/-- Weighted codimensions on a common partition of the positive upper
ramification filtration. The lengths may also be the lower-numbering
weights 1/[I₀:Iᵢ] in a finite Galois quotient. -/
def inertiaConductorSum {ι : Type*} (T : Finset ι) (I : ι → Subgroup G) (length : ι → ℚ)
    (ρ : Representation K G V) : ℚ :=
  ∑ i ∈ T, length i * inertiaFixedCodim ρ (I i)

theorem inertiaConductorSum_twist {ι : Type*} (T : Finset ι) (I : ι → Subgroup G)
    (length : ι → ℚ) (positive : ∀ i ∈ T, 0 ≤ length i)
    (ρ τ : Representation K G V) (χ : G →* Kˣ)
    (twist : ∀ g v, τ g v = (χ g : K) • ρ g v) :
    inertiaConductorSum T I length τ ≤ inertiaConductorSum T I length ρ +
      finrank K V * ∑ i ∈ T, (if I i ≤ χ.ker then 0 else length i) := by
  unfold inertiaConductorSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have cod := inertiaFixedCodim_twist ρ τ χ twist (I i)
  by_cases trivial : I i ≤ χ.ker
  · simp only [trivial, ite_true, add_zero] at cod
    simp only [trivial, ite_true, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cod) (positive i hi)
  · simp only [trivial, ite_false] at cod ⊢
    rw [mul_comm (finrank K V : ℚ), ← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast cod) (positive i hi)

end DimensionGrowth
