/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricDeckTwist
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The two-root arithmetic cover on the open chart where the quadratic
parameter is invertible. Both the degree and the étale property hold over
the original coordinate ring, including its nilpotents. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Deligne
variable (k : Type) [Field k] [Fintype k] {R : Type} [CommRing R] [Nontrivial R]
    [Algebra k R] (r s : R) (unit : IsUnit s) (two : IsUnit (2 : R))
local notation "T" => ArtinSchreierTwist.Cover k r
local notation "A" => deckPairRing k r s

include unit two

theorem unitDeckCover_etaleBasis :
    Algebra.Etale R (A) ∧ Nonempty (Module.Basis (Fin (Fintype.card k) × Fin 2) R (A)) := by
  obtain ⟨e,⟨b⟩⟩ := ArtinSchreierTwist.finiteEtale_fibre k R r
  change Algebra.Etale R (T) at e
  change Module.Basis (Fin (Fintype.card k)) R (T) at b
  let : Nontrivial (T) := b.repr.toEquiv.nontrivial
  obtain ⟨e',⟨c⟩⟩ := KummerSign.cover_finiteEtale (algebraMap R (T) s) (unit.map _)
    (by simpa only [map_ofNat] using two.map (algebraMap R (T)))
  change Algebra.Etale (T) (A) at e'
  change Module.Basis (Fin 2) (T) (A) at c
  exact ⟨Algebra.Etale.comp R (T) (A),⟨b.smulTower c⟩⟩

theorem unitDeckCover_finiteEtale :
    IsFinite (Spec.algebraMap R (A)) ∧ Etale (Spec.algebraMap R (A)) := by
  obtain ⟨et,⟨b⟩⟩ := unitDeckCover_etaleBasis k r s unit two
  exact ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (Module.Finite.of_basis b)),
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr et)⟩

end DimensionGrowth.Deligne
