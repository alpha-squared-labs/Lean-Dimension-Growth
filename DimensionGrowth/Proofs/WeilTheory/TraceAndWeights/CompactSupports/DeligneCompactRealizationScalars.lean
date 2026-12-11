/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneOrderPermutationTower
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneOrderPermutationTower
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactModuleDiagram

/-! The full compact realization of order-valued systems carries an
integral coefficient to its image in the finite character field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EtaleLinearHom EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {A : Type} [CommRing A] {F : Type} [Field F] {f : Spec (.of A) ⟶ Spec (.of F)}
    (C : TauCeti.Compactification f) (n : ℕ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "q" => orderToCharacterField ι ψ
local notation "X" => Spec (.of A)
local notation "S" => ModSheaf (X) (O)
local notation "big" => EtaleModules.{0,0} (O) (X)
local notation "up" => sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
local notation "j" => EndpointOrthogonality.stacksCompactification C
local notation "Q" => compactlySupportedCohomologyGroup.{0,0} F f (j) (O) (n : ℤ)
local notation "H" => EndpointOrthogonality.liftedSingle (O) (X) ⋙ (Q)
local notation "E" => ModuleCat.extendScalars.{0,0,1} (q)
local notation "real" => orderCompactRealization ι ψ C n
local instance : HasLimitsOfShape ℕᵒᵖ (ModuleCat.{1} (O)) :=
  (ModuleCat.hasLimitsOfSize.{0,0,1,0} (R := (O))).has_limits_of_shape _

theorem compactRealization_additive : (real).Additive := orderCompactRealization_additive ι ψ C n

private theorem smallCompactScalar (M : S) (a : O) : (H).map (a • 𝟙 M) = a • 𝟙 ((H).obj M) := by
  let G := DerivedCategory.Plus.singleFunctor (big) 0 ⋙ (Q)
  have lift : (up).map (a • 𝟙 M) = a • 𝟙 ((up).obj M) := by
    apply Sheaf.hom_ext
    ext U z
    rfl
  change G.map ((up).map _) = _
  rw [lift]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact EndpointOrthogonality.derivedCompact_smul (O) F f (j) n ((up).obj M) a

private theorem diagramLimitScalar (D : ℕᵒᵖ ⥤ ModuleCat.{1} (O)) (a : O) :
    lim.map (a • 𝟙 D) = a • 𝟙 (limit D) := by
  apply limit.hom_ext
  intro i
  change limMap _ ≫ limit.π D i = _
  rw [limMap_π]
  change limit.π D i ≫ (a • 𝟙 _) = (a • 𝟙 _) ≫ limit.π D i
  rw [Linear.comp_smul,Linear.smul_comp,Category.comp_id,Category.id_comp]

private theorem fieldExtensionScalar (M : ModuleCat.{1} (O)) (a : O) :
    (E).map (a • 𝟙 M) = (q) a • 𝟙 _ := by
  let := (q).toAlgebra
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change (1 : Kχ) ⊗ₜ[O] (a • x) = ((q) a * 1) ⊗ₜ[O] x
  exact (TensorProduct.smul_tmul (R := (O)) a (1 : Kχ) x).symm

/-- Compact cohomology, inverse limit, and extension to the field carry
every scalar multiple of a diagram morphism to the same scalar multiple. -/
theorem compactRealization_map_smul {D G : ℕᵒᵖ ⥤ S} (m : D ⟶ G) (a : O) :
    (real).map (a • m) = (q) a • (real).map m := by
  have act : Functor.whiskerRight (a • 𝟙 D) (H) = a • 𝟙 (D ⋙ (H)) := by
    apply NatTrans.ext
    funext i
    exact smallCompactScalar ι ψ C n (D.obj i) a
  have h : (real).map (a • 𝟙 D) = (q) a • 𝟙 _ := by
    change (E).map (lim.map (Functor.whiskerRight _ (H))) = _
    rw [act,diagramLimitScalar]
    exact fieldExtensionScalar ι ψ _ a
  rw [← Category.id_comp m,← Linear.smul_comp,Functor.map_comp,h,Linear.smul_comp,Category.id_comp,Category.id_comp]
end DimensionGrowth.Deligne
