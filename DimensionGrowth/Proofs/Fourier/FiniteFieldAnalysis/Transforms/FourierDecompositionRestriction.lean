/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.FieldTheory.Normal.Basic
import TauCeti.RingTheory.Valuation.Galois

/-! Restriction of decomposition groups at a chosen prolongation in a
finite Galois tower, including nonhenselian base valuations. -/

@[expose] public noncomputable section

namespace DimensionGrowth.Fourier
open scoped Pointwise

variable (K E L : Type*) [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L] [Normal K E]
    (O : ValuationSubring L)

local notation "restrictAut" => (AlgEquiv.restrictNormalHom E : Gal(L/K) →* Gal(E/K))
local notation "place" => O.comap (algebraMap E L)

/-- Taking the restriction of a conjugate valuation commutes with the
restriction of the field automorphism. -/
theorem valuationRestriction_smul (g : Gal(L/K)) :
    (g • O).comap (algebraMap E L) = (restrictAut g) • (place) := by
  ext x
  change algebraMap E L x ∈ g • O ↔ x ∈ (restrictAut g) • (place)
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
  change (g⁻¹ : Gal(L/K)) (algebraMap E L x) ∈ O ↔ algebraMap E L ((g⁻¹).restrictNormal E x) ∈ O
  rw [(g⁻¹).restrictNormal_commutes E x]

/-- The homomorphism on the decomposition groups of the original
valuation and its restriction. -/
def decompositionRestriction : O.decompositionSubgroup K →* (place).decompositionSubgroup K where
  toFun g := ⟨restrictAut (g : Gal(L/K)), by
    change restrictAut (g : Gal(L/K)) • (place) = (place)
    rw [← valuationRestriction_smul K E L O]
    exact congrArg (fun v : ValuationSubring L => v.comap (algebraMap E L)) g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- An automorphism preserving the lower place lifts to an automorphism
preserving the upper place. Its first lift carries the upper place to
another prolongation, which is conjugate over the intermediate field. -/
theorem decompositionRestriction_surjective [Normal K L] [Normal E L] [Finite Gal(L/E)] :
    Function.Surjective (decompositionRestriction K E L O) := by
  intro s
  obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (E := L) (K₁ := E) s.val
  have common : (g • O).comap (algebraMap E L) = (place) := by
    rw [valuationRestriction_smul K E L O, hg]
    exact s.property
  obtain ⟨h, hh⟩ := ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq common
  let t : Gal(L/K) := h.restrictScalars K * g
  have stabilizes : t • O = O := by
    change (h.restrictScalars K * g) • O = O
    exact (mul_smul (h.restrictScalars K) g O).trans hh
  have fixes : restrictAut (h.restrictScalars K) = 1 := by
    ext x
    apply (algebraMap E L).injective
    exact ((h.restrictScalars K).restrictNormal_commutes E x).trans (h.commutes x)
  refine ⟨⟨t, stabilizes⟩, Subtype.ext ?_⟩
  change restrictAut (h.restrictScalars K * g) = s.val
  rw [map_mul, fixes, one_mul, hg]

end DimensionGrowth.Fourier
