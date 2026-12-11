/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseSmoothImageTruncation
public import DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerverseSurfaceImages

/-! Geometric inputs for affine-space truncations after the unconditional
surface alteration and smooth direct-image theorems. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [IsAlgClosed k] (m ℓ : ℕ) [Fact ℓ.Prime] (hi : IsUnit (ℓ : k))
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "p" => fourierVectorBase k m

include hi in
/-- Lipman's theorem supplies all models of dimensions zero, one and two.
Only smooth sources in dimensions 3 through m require finite-cover data. -/
theorem hasVectorPerverseTruncations_of_smoothFiniteModels_aboveSurfaces
    (models : ∀ {S : Scheme.{0}} [IsIntegral S] [IsNoetherian S] (f : S ⟶ (V)) [IsSeparated f]
      (n : ℕ) [SmoothOfRelativeDimension n (f ≫ (p))], 3 ≤ n → n ≤ m → HasSmoothProperFiniteModel k (p) f m)
    (a : ℕ) : HasVectorPerverseTruncations k m (ZMod (ℓ^(a+1))) := by
  have : LocallyOfFiniteType (p) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  apply hasVectorPerverseTruncations_of_smoothProperFiniteModels k m ℓ hi _ a
  intro S _ _ f _ n _ hn
  by_cases above : 3 ≤ n
  · exact models f n above hn
  · have : Smooth (f ≫ (p)) := SmoothOfRelativeDimension.smooth n _
    have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f (p)
    have dim := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field n (f ≫ (p))
    apply hasSmoothProperFiniteModel_of_dimension_le_two k (p) f m
    · rw [dim]; exact_mod_cast hn
    · rw [dim]; exact_mod_cast (show n ≤ 2 by omega)

include hi in
/-- It suffices to give a single proper compactification admitting regular
alteration for each smooth source of dimension 3 through m, over the same
affine base as its original morphism. -/
theorem hasVectorPerverseTruncations_of_compactificationAlterations_aboveSurfaces
    (models : ∀ {S : Scheme.{0}} [IsIntegral S] [IsNoetherian S] (f : S ⟶ (V)) [IsSeparated f]
      (n : ℕ) [SmoothOfRelativeDimension n (f ≫ (p))], 3 ≤ n → n ≤ m →
      ∃ (Y : Scheme.{0}) (j : S ⟶ Y) (π : Y ⟶ (V)), IsOpenImmersion j ∧ IsProper π ∧
        j ≫ π = f ∧ HasRegularAlteration Y)
    (a : ℕ) : HasVectorPerverseTruncations k m (ZMod (ℓ^(a+1))) := by
  have : LocallyOfFiniteType (p) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  apply hasVectorPerverseTruncations_of_smoothFiniteModels_aboveSurfaces k m ℓ hi _ a
  intro S _ _ f _ n _ three hn
  obtain ⟨Y,j,π,op,pr,eq,alt⟩ := models f n three hn
  apply hasSmoothProperFiniteModel_of_compactification k (p) f j π eq m _ alt
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field n (f ≫ (p))]
  exact_mod_cast hn

include hi in
/-- A uniform regular-alteration input on normal integral proper models only
enters in dimensions strictly greater than two and at most m. -/
theorem hasVectorPerverseTruncations_of_regularAlterations_aboveSurfaces
    (alt : ∀ {X : Scheme.{0}} [IsIntegral X] [IsNormal X] [IsNoetherian X] (π : X ⟶ (V))
      [IsProper π], 2 < topologicalKrullDim X → topologicalKrullDim X ≤ m → HasRegularAlteration X)
    (a : ℕ) : HasVectorPerverseTruncations k m (ZMod (ℓ^(a+1))) := by
  have : LocallyOfFiniteType (p) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact hasVectorPerverseTruncations_of_smoothImageDegrees k m ℓ hi
    (fun q _ _ ↦ smoothResidueImageDegree_of_regularAlterations k (p) ℓ hi m alt q) a

include hi in
/-- In affine three-space the uniform alteration input is confined to actual
threefolds proper over that affine space. -/
theorem hasThreeSpacePerverseTruncations_of_regularProperThreefolds
    (alt : ∀ {X : Scheme.{0}} [IsIntegral X] [IsNormal X] [IsNoetherian X]
      (π : X ⟶ Spec (.of (MvPolynomial (Fin 3) k))) [IsProper π],
      topologicalKrullDim X = 3 → HasRegularAlteration X)
    (a : ℕ) : HasVectorPerverseTruncations k 3 (ZMod (ℓ^(a+1))) := by
  apply hasVectorPerverseTruncations_of_regularAlterations_aboveSurfaces k 3 ℓ hi _ a
  intro X _ _ _ π _ high low
  exact alt π (le_antisymm low (ENat.WithBot.add_one_le_iff.mpr high))

end DimensionGrowth.Fourier
