/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldGaloisBrauer
import Mathlib.Tactic.Abel

/-! A one-cochain which is a cocycle modulo the embedded units can be
corrected by a unit-valued one-cochain over a geometric function field. -/

@[expose] public noncomputable section
namespace DimensionGrowth.EtaleField

/-- Correct a lift of a one-cocycle modulo the unit group of a finite Galois
extension of a geometric function field, preserving its image modulo units. -/
theorem cocycleLift_mod_units (k : Type*) [Field k] [IsAlgClosed k]
    {K L M : Type*} [Field K] [Algebra (RatFunc k) K] [FiniteDimensional (RatFunc k) K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [AddCommGroup M]
    (act : (L ≃ₐ[K] L) → M →+ M)
    (comp : ∀ g h x, act (g*h) x = act g (act h x))
    (inc : Additive Lˣ →+ M) (inj : Function.Injective inc)
    (natural : ∀ (g : L ≃ₐ[K] L) (u : Lˣ), act g (inc (.ofMul u)) = inc (.ofMul (g • u)))
    (b : (L ≃ₐ[K] L) → M)
    (defect : ∀ g h, ∃ u : Additive Lˣ, inc u = act g (b h) - b (g*h) + b g) :
    ∃ t : (L ≃ₐ[K] L) → Additive Lˣ, ∀ g h,
      b (g*h) - inc (t (g*h)) = act g (b h - inc (t h)) + (b g - inc (t g)) := by
  choose c hc using defect
  let f (p : (L ≃ₐ[K] L) × (L ≃ₐ[K] L)) := (c p.1 p.2).toMul
  have coc : groupCohomology.IsMulCocycle₂ f := by
    intro g h j
    apply Additive.ofMul.injective
    apply inj
    change inc (c (g*h) j + c g h) = inc (.ofMul (g • (c h j).toMul) + c g (h*j))
    rw [map_add, map_add, ← natural]
    simp only [ofMul_toMul, hc, map_add, map_sub, comp, mul_assoc]
    abel
  obtain ⟨t, ht⟩ := FunctionFieldTsen.finiteGalois_coboundary k K L f coc
  refine ⟨fun g ↦ .ofMul (t g), fun g h ↦ ?_⟩
  have d := (congrArg (fun z ↦ inc (Additive.ofMul z)) (ht g h)).trans (hc g h)
  change inc (.ofMul (g • t h) - .ofMul (t (g*h)) + .ofMul (t g)) = _ at d
  rw [map_add, map_sub, ← natural] at d
  rw [map_sub]
  calc
    _ = act g (b h) + b g - (act g (b h) - b (g*h) + b g) - inc (.ofMul (t (g*h))) := by abel
    _ = _ := by rw [← d]; abel

end DimensionGrowth.EtaleField
