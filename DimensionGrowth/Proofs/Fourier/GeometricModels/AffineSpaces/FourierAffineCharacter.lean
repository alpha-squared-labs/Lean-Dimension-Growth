/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierTwistCharacter
public import Mathlib.Algebra.Group.AddChar

/-! Changing the slope and translating an Artin–Schreier phase on the same
function field. The formula is on the actual Galois group at its chosen generic
point and uses the geometric Frobenius convention of the project. -/

public noncomputable section
open DimensionGrowth.ArtinSchreierTwist
namespace DimensionGrowth.Fourier

variable {k F Ω S : Type*} [Field k] [Fintype k] [Field F] [Field Ω]
  [Algebra k F] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω] [CommMonoid S]

/-- A phase with slope a and translation c^q-c has the coordinate
character with additive character x ↦ ψ(ax). Both sides act on the same
geometric generic point, for any choices of roots. -/
theorem character_affine_phase (ψ : AddChar k S) (a : k) (c : F) {b x : F} (hc : c ^ Fintype.card k - c = b) {u v : Ω}
    (hu : u ^ Fintype.card k - u = algebraMap F Ω x)
    (hv : v ^ Fintype.card k - v =
      algebraMap F Ω (algebraMap k F a * x + b)) :
    character ψ hv = character (ψ.mulShift a) hu := by
  let A := algebraMap k Ω a
  let C := algebraMap F Ω c
  have constant : A ^ Fintype.card k = A := (FiniteField.frobeniusAlgHom k Ω).commutes a
  have candidate : (A * u + C) ^ Fintype.card k - (A * u + C) =
      algebraMap F Ω (algebraMap k F a * x + b) := by
    change FiniteField.frobeniusAlgHom k Ω (A * u + C) - _ = _
    rw [map_add, map_mul]
    change A ^ Fintype.card k * u ^ Fintype.card k + C ^ Fintype.card k - _ = _
    rw [← hc, constant, map_add, map_mul, map_sub, map_pow,
      ← IsScalarTower.algebraMap_apply k F Ω, ← hu]
    change A * _ + C ^ _ - (A * u + C) = A * _ + (C ^ _ - C)
    ring
  apply MonoidHom.ext
  intro g
  rw [character, character, MonoidHom.inv_apply, MonoidHom.inv_apply, inv_inj]
  apply Units.ext
  change ψ (translation hv g).toAdd = ψ (a * (translation hu g).toAdd)
  apply congrArg ψ
  apply (algebraMap k Ω).injective
  rw [translation_independent hv candidate, translation_spec, map_mul,
    translation_spec, map_add, map_mul]
  have fixed : g A = A := by
    change g (algebraMap k Ω a) = algebraMap k Ω a
    rw [IsScalarTower.algebraMap_apply k F Ω, g.commutes]
  rw [fixed, show g C = C from g.commutes c]
  change A * g u + C - (A * u + C) = A * (g u - u)
  ring

end DimensionGrowth.Fourier
