/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-! Hilbert 90 corrects a lift modulo the units of a finite Galois field:
when the differences of all conjugates lie in the embedded unit group,
subtracting a single unit gives an invariant lift. -/

@[expose] public noncomputable section
namespace DimensionGrowth.EtaleField

variable {K L M : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [AddCommGroup M]

/-- A lift can be made invariant without changing its image modulo the
units. The original action on the middle term is arbitrary. -/
theorem invariantLift_mod_units (act : (L ≃ₐ[K] L) → M →+ M)
    (comp : ∀ g h x, act (g*h) x = act g (act h x))
    (inc : Additive Lˣ →+ M) (inj : Function.Injective inc)
    (natural : ∀ (g : L ≃ₐ[K] L) (u : Lˣ), act g (inc (.ofMul u)) = inc (.ofMul (g • u)))
    (x : M) (stable : ∀ g, ∃ u, inc u = act g x - x) :
    ∃ u : Additive Lˣ, ∀ g, act g (x - inc u) = x - inc u := by
  choose c hc using stable
  let v (g : L ≃ₐ[K] L) := (c g).toMul
  have cocycle : groupCohomology.IsMulCocycle₁ v := by
    intro g h
    apply Additive.ofMul.injective
    apply inj
    change inc (c (g*h)) = inc (Additive.ofMul (g • v h) + c g)
    rw [map_add, ← natural, hc, hc, comp]
    change act g (act h x) - x = act g (inc (c h)) + (act g x - x)
    rw [hc, map_sub]
    abel
  obtain ⟨u,hu⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units v cocycle
  refine ⟨.ofMul u,fun g ↦ ?_⟩
  have eq : inc (.ofMul (g • u)) - inc (.ofMul u) = act g x - x := by
    rw [← map_sub]
    exact (congrArg (fun z ↦ inc (Additive.ofMul z)) (hu g)).trans (hc g)
  rw [map_sub,natural]
  calc
    _ = (act g x - x) - inc (.ofMul (g • u)) + x := by abel
    _ = _ := by rw [← eq]; abel

end DimensionGrowth.EtaleField
