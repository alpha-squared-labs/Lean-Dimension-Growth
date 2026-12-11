/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseTensorAction
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseTensorAction

/-! Descent for the tensor unit and the pulled-back input on the punctured
Artin–Schreier cover can be compared before the finite direct image. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

section Deck
variable (Λ : Type) [CommRing Λ] {X Y : Scheme.{0}} (π : X ⟶ Y) [IsFinite π]
  (d : X ≅ X) (hd : d.hom ≫ π = π)
local notation "P" => etaleModuleDerivedInverseImage.{0,0} Λ d.hom
local notation "G" => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ π
local notation "op" M:arg u:arg => finiteDerivedDeckAction Λ π d hd M u
local notation "β" => etaleModuleDerivedBaseChangeGeneral.{0,0} Λ π (𝟙 Y) d.hom π
  (hd.trans (Category.comp_id π).symm)

/-- Equivariant upstairs morphisms intertwine the geometric actions on
the finite derived direct image. -/
theorem finiteDerivedDeckAction_naturality {M N : DerivedCategory (EtaleModules.{0,0} Λ X)}
    (j : M ⟶ N) (u : (P).obj M ⟶ M) (v : (P).obj N ⟶ N)
    (square : u ≫ j = (P).map j ≫ v) : op M u ≫ (G).map j = (G).map j ≫ op N v := by
  let I := deckDerivedId Λ Y
  have hM := finiteDerivedDeckAction_baseChange Λ π d hd M u
  have hN := finiteDerivedDeckAction_baseChange Λ π d hd N v
  have hn := (β).naturality j
  change _ = (β).app M ≫ (G).map ((P).map j) at hn
  have hi := I.hom.naturality ((G).map j)
  apply (cancel_epi (I.app ((G).obj M)).hom).mp
  change I.hom.app _ ≫ op M u ≫ (G).map j = I.hom.app _ ≫ (G).map j ≫ op N v
  rw [← Category.assoc,← hM,Category.assoc,← (G).map_comp,square,(G).map_comp,
    ← Category.assoc]
  change ((β).app M ≫ _ ) ≫ (G).map v = _
  rw [← hn,Category.assoc,hN]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ op N v) hi).trans (Category.assoc _ _ _))
end Deck

open ArtinSchreierTwist EtaleCompactSections
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A] [Nontrivial A] (r : A)
    (Λ : Type) [CommRing Λ]
local notation "et" => (finiteEtale_fibre k A r).1
local notation "V" => siteObject k r (et)
local notation "X" => (V).left
local notation "Y" => Spec (.of A)
local notation "π" => (V).hom
local notation "M₀" => ModuleCat.{0} Λ
local notation "L" S:arg => sheafCompose (Scheme.smallEtaleTopology S) (ModuleCat.uliftFunctor.{1,0} Λ)
local notation "C₀" => (constantSheaf (X).smallEtaleTopology (M₀)).obj (ModuleCat.of Λ Λ)
local notation "C₁" => (L (X)).obj (C₀)
local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "s" S:arg => DerivedCategory.singleFunctor (sh S) 0
local notation "E" => (s (X)).obj (C₁)
local notation "F" => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ (π)
local notation "P" f:arg => etaleModuleDerivedInverseImage.{0,0} Λ f
local notation "T" S:arg => etaleDerivedTensor.{0,0} Λ S
local notation "d" a:arg => coverDeckSchemeIso (V) (siteDeckIso r (et) a).symm
local notation "hd" a:arg => MorphismProperty.Over.w (siteDeckIso r (et) a).inv

variable (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (.of A))))
local notation "J" => ((T (X)).obj (E)).obj ((P (π)).obj K)

/-- Equivariance of an isomorphism on the cover transports the observed
action on its target to the actual tensor descent. -/
theorem phaseUpperTensorAction_fixed {N : DerivedCategory (sh (X))} (e : (J) ≅ N) (a : k)
    (u : (P (d a).hom).obj N ⟶ N)
    (square : deckProjectionTensorDescent Λ (π) (d a) (hd a) (E) K (phaseTensorUnitDescent r Λ a) ≫ e.hom =
      (P (d a).hom).map e.hom ≫ u)
    {D : Type*} [Category* D] (O : DerivedCategory (sh (Y)) ⥤ D)
    (fixed : letI := phaseDerivedCoverFinite (k := k) r
      O.map (finiteDerivedDeckAction Λ (π) (d a) (hd a) N u) = 𝟙 _) :
    O.map (phaseUpperTensorAction r Λ K a) = 𝟙 _ := by
  let := phaseDerivedCoverFinite (k := k) r
  let c := (F).mapIso e
  have move : phaseUpperTensorAction r Λ K a ≫ c.hom =
      c.hom ≫ finiteDerivedDeckAction Λ (π) (d a) (hd a) N u :=
    finiteDerivedDeckAction_naturality Λ (π) (d a) (hd a) e.hom _ u square
  apply (cancel_mono (O.mapIso c).hom).mp
  change O.map _ ≫ O.map c.hom = 𝟙 _ ≫ O.map c.hom
  rw [← O.map_comp,move,O.map_comp,fixed]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end DimensionGrowth.Fourier
