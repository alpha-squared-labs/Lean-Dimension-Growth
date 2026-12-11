/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightCompositeParameterOpen

/-! Apply compact composition after restricting the target to an open,
using the two inverse-image opens as canonical cartesian charts. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
attribute [local instance] qsNoetherian

variable {k K : Type} [Field k] [Fintype k] [Field K] [Finite K]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) {X W Y : Scheme.{0}}
  [IsNoetherian X] [IsNoetherian W] [IsNoetherian Y]
  (p : X ⟶ W) [LocallyOfFiniteType p] [IsSeparated p]
  (g : W ⟶ Y) [LocallyOfFiniteType g] [IsSeparated g]
  (L : CompactificationOf (Over.mk p)) (J : CompactificationOf (Over.mk g))
  (M : CompactificationOf (Over.mk (p ≫ g)))
  (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X)
  (ht : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (D.obj t) = 0)
  (U : Y.Opens) [IrreducibleSpace U.toScheme] (unib : IsGeometricallyUnibranch U.toScheme)
  (x : GeometricPoint U.toScheme) (f : U.toScheme ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local notation "O" => ↥(characterOrder ι ψ)
local notation "row" g:arg J:arg q:arg => lowerShriekHomology (O) (g) (J) (q)
local notation "pull" j:arg => etaleModuleInverseImage.{0,0} (O) (j)
local notation "lf" T:arg => FiniteLissePrecisionAt ι ψ x (T)
local notation "real" T:arg => isRealizableCharacterTower ι ψ x f (T)
local notation "rows" a:arg b:arg => ((D ⋙ row p L b) ⋙ row g J a) ⋙ pull U.ι
local notation "total" i:arg => (D ⋙ row (p ≫ g) M i) ⋙ pull U.ι

include ht unib in
/-- The two intermediate opens and their compactifications can be chosen
canonically for any prescribed open on the target. -/
theorem characterComposite_onOpen (i : ℕ)
    (l : ∀ b : ℕ, b ≤ i → ∀ a : ℤ, lf (rows a b))
    (r : ∀ b : ℕ, b ≤ i → real (rows ((i:ℤ)-b) b)) :
    lf (total i) ∧ real (total i) := by
  let V := g ⁻¹ᵁ U
  let H := p ⁻¹ᵁ V
  have : IsLocallyNoetherian Y := @IsNoetherian.toIsLocallyNoetherian Y inferInstance
  have : IsLocallyNoetherian W := @IsNoetherian.toIsLocallyNoetherian W inferInstance
  have : IsLocallyNoetherian X := @IsNoetherian.toIsLocallyNoetherian X inferInstance
  have : TopologicalSpace.NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have : IsNoetherian U.toScheme := { __ := isLocallyNoetherian_of_isOpenImmersion U.ι }
  have : TopologicalSpace.NoetherianSpace V.toScheme := V.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have : IsNoetherian V.toScheme := { __ := isLocallyNoetherian_of_isOpenImmersion V.ι }
  have : TopologicalSpace.NoetherianSpace H.toScheme := H.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have : IsNoetherian H.toScheme := { __ := isLocallyNoetherian_of_isOpenImmersion H.ι }
  have sq := (isPullback_morphismRestrict p V).flip
  have sq' := (isPullback_morphismRestrict g U).flip
  exact characterComposite_onParameter ι ψ unib x f sq sq' L J M
    (L.baseChange sq) (J.baseChange sq') (M.baseChange (sq.paste_vert sq')) D ht i l r

end DimensionGrowth.Deligne
