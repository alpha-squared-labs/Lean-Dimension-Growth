/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleFrobenius
public import Mathlib.LinearAlgebra.Charpoly.Basic

/-! The weight-zero input to Weil II for an arbitrary affine
Artin–Schreier phase. Over each finite extension compute the whole
characteristic polynomial on the geometric stalk with its multiplicity. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial

namespace DimensionGrowth.ArtinSchreierTwist

set_option quotPrecheck false
variable {k A F Ω Λ : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
  [Field F] [Fintype F] [Algebra k F] [Field Ω] [IsSepClosed Ω]
  [Algebra F Ω] [Algebra k Ω] [IsScalarTower k F Ω] [Algebra.IsAlgebraic F Ω] [Field Λ]
  (r : A) (et : Algebra.Etale A (Cover k r)) (ψ : AddChar k Λ)
  (f : A →+* F) (over : ∀ c : k, f (algebraMap k A c) = algebraMap k F c)

local notation "Φ" => AffineEtaleStalk.geometricPoint (Ω := Ω) f
local notation "M" => ((Φ).sheafFiber (A := ModuleCat Λ)).obj (characterSheaf r et ψ)
local notation "Fr" => (AffineEtaleStalk.pointMap f (FiniteField.frobeniusAlgEquivOfAlgebraic F Ω)⁻¹).sheafFiber.app (characterSheaf r et ψ)
local notation "α" => ψ (Algebra.trace k F (f r))

include over in
omit [Fintype F] [Algebra.IsAlgebraic F Ω] in
theorem characterSheaf_stalk_finrank : Module.finrank Λ M = 1 := by
  obtain ⟨z,root⟩ := exists_root k Ω (algebraMap F Ω (f r))
  let e := characterStalkEvaluation r et ψ ((algebraMap F Ω).comp f) (geometricBase_compatible f over) ⟨z,root⟩
  exact e.finrank_eq.trans (Module.finrank_self Λ)

/-- The actual characteristic polynomial has a single root of multiplicity
one. Its image under every complex embedding has weight zero, including
for the trivial additive character. -/
theorem characterSheaf_closedPoint_weights (ι : Λ →+* ℂ) :
    letI : FiniteDimensional Λ M := Module.finite_of_finrank_pos
      ((characterSheaf_stalk_finrank (Ω := Ω) r et ψ f over).symm ▸ Nat.one_pos)
    ((Fr).hom.charpoly = X - C α) ∧ TauCeti.IsIotaPure ι (Fintype.card F) 0 α := by
  let : FiniteDimensional Λ M := Module.finite_of_finrank_pos
    ((characterSheaf_stalk_finrank (Ω := Ω) r et ψ f over).symm ▸ Nat.one_pos)
  constructor
  · have act : (Fr).hom = α • (1 : Module.End Λ M) := LinearMap.ext fun v ↦
      characterSheaf_frobenius_smul (Ω := Ω) r et ψ f over v
    rw [act, show α • (1 : Module.End Λ M) = 0 - (-α) • 1 by simp,
      LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero,
      characterSheaf_stalk_finrank (Ω := Ω) r et ψ f over]
    simp [sub_eq_add_neg]
  · apply TauCeti.isIotaPure_zero_of_pow_eq_one (ι := ι) (n := Fintype.card k) Fintype.card_ne_zero
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]

end DimensionGrowth.ArtinSchreierTwist
