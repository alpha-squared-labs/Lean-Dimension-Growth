/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleCoverLimit
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleUniversalAverage
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneCharacterTensorAverage

/-! Character specialization sends integral scalar multiples of every
arithmetic compact tower map to the prescribed coefficient scalars. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier BettiPhaseGraph EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {k F Ω A : Type} [Field k] [Fintype k] [Field F] [Field Ω] [Algebra F Ω] [CommRing A]
    (f : Spec (.of A) ⟶ Spec (.of F)) (J : CompactificationOf (Over.mk f)) (d : ℤ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ₀" => Integral k
local notation "Sh" => ModSheaf (Spec (.of A)) (Λ₀)
local notation "X" => Spec (.of A)
local notation "lift" => sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ₀))
local notation "hc" => compactSupportSheafCohomology (Λ₀) f J Ω d
local notation "H" => stacksTowerRealization (Ω := Ω) f J d ι ψ
local notation "S₀" => specialize k ι ψ
local notation "ext₁" => ModuleCat.extendScalars.{0,0,1} (S₀)

theorem stacksTowerRealization_map_smul {D G : ℕᵒᵖ ⥤ Sh} (m : D ⟶ G) (a : Λ₀) :
    (H).map (a • m) = (S₀) a • (H).map m := by
  have := compactSupportSheafCohomology_linear (Λ₀) f J Ω d
  have level : Functor.whiskerRight (a • 𝟙 D) ((lift) ⋙ (hc)) = a • 𝟙 (D ⋙ (lift) ⋙ (hc)) := by
    apply NatTrans.ext
    funext i
    have up : (lift).map (a • 𝟙 (D.obj i)) = a • 𝟙 _ := by
      apply Sheaf.hom_ext
      ext U x
      rfl
    change (hc).map ((lift).map (a • 𝟙 (D.obj i))) = _
    rw [up,Functor.map_smul,(hc).map_id]
    rfl
  let P := D ⋙ (lift) ⋙ (hc)
  have limScalar : lim.map (a • 𝟙 P) = a • 𝟙 (limit P) := by
    apply limit.hom_ext
    intro i
    change limMap _ ≫ limit.π P i = _
    rw [limMap_π]
    change limit.π P i ≫ (a • 𝟙 _) = (a • 𝟙 _) ≫ limit.π P i
    rw [Linear.comp_smul,Linear.smul_comp,Category.comp_id,Category.id_comp]
  have scalar : (H).map (a • 𝟙 D) = (S₀) a • 𝟙 _ := by
    change (ext₁).map (lim.map (Functor.whiskerRight _ ((lift) ⋙ (hc)))) = _
    rw [level,limScalar]
    let := (S₀).toAlgebra
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    change (1:Coeff) ⊗ₜ[Λ₀] (a • x) = ((S₀) a * 1) ⊗ₜ[Λ₀] x
    exact (TensorProduct.smul_tmul (R := Λ₀) a (1:Coeff) x).symm
  rw [← Category.id_comp m,← Linear.smul_comp,Functor.map_comp,scalar,Linear.smul_comp,Category.id_comp,Category.id_comp]

variable [Nontrivial A] [Algebra k A] (r : A) (odd : ringChar k ≠ 2)
local notation "V" => siteObject k r (finiteEtale_fibre k A r).1
local notation "T" => EndpointOrthogonality.regularCoefficientDiagram k
local notation "τ" z:arg => Functor.whiskerLeft (T) (permutationValueDeck (Λ := Λ₀) (V) (siteDeck k r (finiteEtale_fibre k A r).1 z))
local notation "e" => universalPermutationValuesIso (k := k) r
local notation "pr" => universalCharacterTowerRetract (k := k) r odd
variable (G : ModSheaf (Spec (.of A)) (Integral k))
local notation "tw" => tensorCoefficientRight G
local notation "W" => (Functor.whiskeringRight ℕᵒᵖ (Sh) (Sh)).obj (tw)

/-- The weighted translation sum and the normalized additive projection
intertwine on the actual compact groups for any quadratic tensor factor. -/
theorem stacksTranslationAverage_intertwines :
    (∑ z : k, twoAdicLift ι ψ z • (H).map ((W).map (τ z))) ≫ (H).map ((W).map (e).hom) =
      (H).map ((W).map (e).hom) ≫ ((Fintype.card k : Coeff) • (H).map ((W).map ((pr).r ≫ (pr).i))) := by
  let := tensorCoefficientRight_linear G
  let Fw := W
  have lin : Fw.Linear (Λ₀) := ⟨fun m a ↦ NatTrans.ext (funext fun j ↦ (tw).map_smul a (m.app j))⟩
  have h := ((Fw ⋙ (H)).congr_map (universalTranslationAverage_intertwines r odd))
  change (H).map (Fw.map (_ ≫ _)) = (H).map (Fw.map (_ ≫ _)) at h
  rw [(W).map_comp,(H).map_comp]
  simpa only [Fw.map_comp,(H).map_comp,Fw.map_sum,Fw.map_smul,(H).map_sum,stacksTowerRealization_map_smul,
    specialize_universal,map_natCast] using h

end DimensionGrowth.Deligne
