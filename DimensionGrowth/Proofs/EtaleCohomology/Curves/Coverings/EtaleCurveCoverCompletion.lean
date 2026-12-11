/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverNormalization
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveFiniteNormalization
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Completion of an integral component of a finite étale curve cover by
relative normalization, with its original open immersion and finite boundary. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V U C : Scheme.{0}} (h : V ⟶ U) [IsFinite h]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j]


theorem finiteCoverNormalization_open : IsOpenImmersion (h ≫ j).toNormalization :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (finiteCoverNormalization_isPullback h j).flip inferInstance

/-- If the completion is finite, the points missing upstairs lie in the
finite union of the actual fibres over the missing points downstairs. -/
theorem finiteCoverNormalization_finiteBoundary [IsFinite (h ≫ j).fromNormalization]
    [Finite {x : C // x ∉ Set.range j}] :
    Finite {z : (h ≫ j).normalization // z ∉ Set.range (h ≫ j).toNormalization} := by
  have downstairs : (Set.range j)ᶜ.Finite := Set.finite_coe_iff.mp inferInstance
  have upstairs := (h ≫ j).fromNormalization.finite_preimage downstairs
  convert! upstairs.to_subtype using 1
  congr 1
  ext z
  exact finiteCoverNormalization_boundary h j z

variable [IsIntegral V] [IsIntegral C] [IsLocallyNoetherian C] [d : IsDominant (h ≫ j)] [Etale h]
  (normal : ∀ x : C, IsIntegrallyClosed (C.presheaf.stalk x))

include d normal in
/-- The completion of a dominant integral finite étale cover of a dense
open in a normal base is finite over the original base. -/
theorem finiteEtaleComponentCompletion_finite : IsFinite (h ≫ j).fromNormalization :=
  etaleCover_finiteNormalization (V := V) (C := C) (h ≫ j) normal

variable {k : Type} [Field k] (f : C ⟶ Spec (.of k)) [IsProper f]

include d normal in
/-- The canonical compactification is proper over the ground field and
its boundary is finite when the base curve has finitely many punctures. -/
theorem finiteEtaleComponentCompletion_proper [Finite {x : C // x ∉ Set.range j}] :
    IsProper ((h ≫ j).fromNormalization ≫ f) ∧
    Finite {z : (h ≫ j).normalization // z ∉ Set.range (h ≫ j).toNormalization} := by
  have := finiteEtaleComponentCompletion_finite h j normal
  exact ⟨inferInstance,finiteCoverNormalization_finiteBoundary h j⟩

end DimensionGrowth.EtaleCompactSections
