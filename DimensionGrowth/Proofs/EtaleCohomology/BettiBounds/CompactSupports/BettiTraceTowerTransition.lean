/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiTraceCharacterComparison
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralLevelDiagram

/-! The comparison across the field of definition commutes with change
of coefficient ring on actual character sheaves. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.BettiPhaseGraph
open ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k L : Type} [Field k] [Fintype k] [Field L] [Fintype L] [Algebra k L]
    {A R T : Type} [CommRing A] [Algebra k A] [Algebra L A] [IsScalarTower k L A] [CommRing R] [CommRing T]
    (r : A) (et : Algebra.Etale A (Cover k r)) (etL : Algebra.Etale A (Cover L r))
    (ψ : AddChar k R) (χ : AddChar L R) (tr : ∀ a, χ a = ψ (Algebra.trace k L a))
    (ψ' : AddChar k T) (χ' : AddChar L T) (tr' : ∀ a, χ' a = ψ' (Algebra.trace k L a))
    (h : R →+* T) (c : ∀ a, h (ψ a) = ψ' a) (c' : ∀ a, h (χ a) = χ' a)
local notation "J" => (Spec (.of A)).smallEtaleTopology
local notation "p" => siteTraceCover k L r et etL
local notation "res" => ModuleCat.restrictScalars.{0} h
local notation "g" => image.map (traceCharacterSquare r et etL ψ χ tr)
local notation "g'" => image.map (traceCharacterSquare r et etL ψ' χ' tr')
local notation "d₀" => weightedImageChange h r et ψ ψ' c
local notation "d₁" => weightedImageChange h r etL χ χ' c'
local notation "v₀" => changeCharacterSheaf h r et ψ ψ' c
local notation "v₁" => changeCharacterSheaf h r etL χ χ' c'
local notation "a₀" => traceCharacterMorphism r et etL ψ χ tr
local notation "a₁" => traceCharacterMorphism r et etL ψ' χ' tr'

omit [Algebra L A] [IsScalarTower k L A] in
private theorem freeTrace_change :
    (freeSections R _).map (p) ≫ changeFreeSections h (siteObject k r et) =
      changeFreeSections h (siteObject L r etL) ≫ Functor.whiskerRight ((freeSections T _).map (p)) (res) := by
  apply NatTrans.ext
  funext X
  exact (freeCoefficientChange h).naturality ((shrinkYoneda.map (p)).app X)

private theorem imageTrace_change : (g) ≫ (d₀) = (d₁) ≫ Functor.whiskerRight (g') (res) := by
  apply (cancel_mono (Functor.whiskerRight (image.ι (normEnd r et ψ')) (res))).mp
  have inc : (g) ≫ image.ι (normEnd r et ψ) = image.ι (normEnd r etL χ) ≫ (freeSections R _).map (p) :=
    image.map_ι (traceCharacterSquare r et etL ψ χ tr)
  have inc' : (g') ≫ image.ι (normEnd r et ψ') = image.ι (normEnd r etL χ') ≫ (freeSections T _).map (p) :=
    image.map_ι (traceCharacterSquare r et etL ψ' χ' tr')
  rw [Category.assoc,weightedImageChange_inclusion,← Category.assoc,inc,Category.assoc,freeTrace_change]
  rw [Category.assoc (d₁),← Functor.whiskerRight_comp,inc',Functor.whiskerRight_comp,
    ← Category.assoc (d₁),weightedImageChange_inclusion,Category.assoc]

theorem traceCharacter_changeCoefficients :
    (a₀) ≫ (v₀) = (v₁) ≫ (sheafCompose (J) (res)).map (a₁) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (J) _ _ ((sheafCompose (J) (res)).obj (characterSheaf r et ψ')).property
  change toSheafify (J) _ ≫ sheafifyMap (J) (g) ≫ (v₀).hom =
    toSheafify (J) _ ≫ (v₁).hom ≫ Functor.whiskerRight (sheafifyMap (J) (g')) (res)
  have η : toSheafify (J) _ ≫ sheafifyMap (J) (g) = (g) ≫ toSheafify (J) (image (normEnd r et ψ)) :=
    (toSheafify_naturality (J) (g)).symm
  have η' : (g') ≫ toSheafify (J) (image (normEnd r et ψ')) =
      toSheafify (J) _ ≫ sheafifyMap (J) (g') := toSheafify_naturality (J) (g')
  rw [← Category.assoc,η,Category.assoc,changeCharacterSheaf_unit h r et ψ ψ' c,
    ← Category.assoc,imageTrace_change r et etL ψ χ tr ψ' χ' tr' h c c',Category.assoc,← Functor.whiskerRight_comp,η',
    Functor.whiskerRight_comp,← Category.assoc]
  rw [← Category.assoc (toSheafify (J) (image (normEnd r etL χ)))]
  exact congrArg (· ≫ Functor.whiskerRight (sheafifyMap (J) (g')) (res))
    (changeCharacterSheaf_unit h r etL χ χ' c').symm

end DimensionGrowth.BettiPhaseGraph
