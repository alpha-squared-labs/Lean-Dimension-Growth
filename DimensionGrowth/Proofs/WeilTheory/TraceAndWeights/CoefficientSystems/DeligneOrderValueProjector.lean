/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneFiniteFreeCompactComparison

/-! The closed fibre arithmetic projector on absolute compact groups of
the direct image with coefficients in the successive character-order quotients. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {Ω A : Type} [Field Ω] [IsSepClosed Ω] [CommRing A] [Algebra k A] [Algebra Ω A] (r s : A)
    (C : CompactificationOf (Over.mk (Spec.algebraMap Ω A))) (n : ℕ)
local notation "f" => Spec.algebraMap Ω A
local notation "π" => Spec.algebraMap A (deckPairRing k r s)
local notation "X" => Spec (.of A)
local notation "Y" => Spec (.of (deckPairRing k r s))
local notation "up" R:arg => ModuleCat.uliftFunctor.{1,0} R
local notation "P" R:arg => locallyConstantCoefficient R (Y) ⋙ etaleModuleDirectImage.{0,0} R (π)
local notation "H" R:arg => DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} R (X)) 0 ⋙
  compactlySupportedCohomologyGroup.{0,0} Ω (f) C R (n : ℤ)
local notation "Φ" R:arg => ((up R) ⋙ (P R)) ⋙ (H R)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "Z₂" => ℤ_[2]
local notation "ρ" => algebraMap (Z₂) (O)
local notation "E₀" => ModuleCat.extendScalars.{0,0,0} (ρ)
local notation "E₁" => ModuleCat.extendScalars.{0,0,1} (ρ)
local notation "T" => EtaleSpecialization.coefficientTower 2
local notation "positive" => positiveOrderQuotients ι ψ
local notation "deck" R:arg g:arg => Functor.whiskerRight (Functor.whiskerLeft (up R) (coefficientFunctionDeckMap R r s g)) (H R)
local notation "rat" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} (O)) ⥤ _) ⋙
  ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)
local notation "vec" => (positive) ⋙ (Φ (O))
local notation "act" g:arg => Functor.whiskerLeft (positive) (deck (O) g)
local notation "old" => (T) ⋙ (Φ (Z₂))
local notation "oldAct" g:arg => absoluteCompactDeckMap n r s C g
local notation "changeDiagram" => (Functor.whiskeringRight ℕᵒᵖ _ _).obj (E₁)
local notation "c" => signedCharacterValue ι ψ

private def orderCompactBaseChange : (Φ (Z₂)) ⋙ (E₁) ≅ (E₀) ⋙ (Φ (O)) := by
  classical
  let := Katz.ProjectivePencil.characterOrder_dyadicFree ι ψ
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex (Z₂) (O))
  exact compactCoefficientExtensionIso (k := k) r s C n (Module.Free.chooseBasis (Z₂) (O))

private theorem orderCompactBaseChange_deck (g : PhaseDeck k) :
    Functor.whiskerRight (deck (Z₂) g) (E₁) ≫ (orderCompactBaseChange ι ψ (k := k) r s C n).hom =
      (orderCompactBaseChange ι ψ (k := k) r s C n).hom ≫ Functor.whiskerLeft (E₀) (deck (O) g) := by
  classical
  let := Katz.ProjectivePencil.characterOrder_dyadicFree ι ψ
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex (Z₂) (O))
  let b := Module.Free.chooseBasis (Z₂) (O)
  have eq : (orderCompactBaseChange ι ψ (k := k) r s C n).hom = compactCoefficientExtension (k := k) r s C n (ρ) :=
    compactCoefficientExtensionIso_hom r s C n b
  rw [eq]
  exact compactCoefficientExtension_deck r s C n (ρ) g

/-- The two actual diagrams with their transition maps before the inverse limit. -/
@[no_expose] def orderCompactCoverTowerIso : (changeDiagram).obj (old) ≅ vec :=
  CoefficientSquare.diagramExtension (v := Φ (Z₂)) (v' := Φ (O)) (D := T) (D' := positive)
    (orderCompactBaseChange ι ψ (k := k) r s C n) (arithmeticCoefficientOrderIso ι ψ).symm

theorem orderCompactCoverTowerIso_deck (g : PhaseDeck k) :
    (changeDiagram).map (oldAct g) ≫ (orderCompactCoverTowerIso ι ψ r s C n).hom =
      (orderCompactCoverTowerIso ι ψ r s C n).hom ≫ (act g) := by
  let h := CoefficientSquare.diagramExtension_map (v := Φ (Z₂)) (v' := Φ (O)) (D := T) (D' := positive)
    (orderCompactBaseChange ι ψ (k := k) r s C n) (arithmeticCoefficientOrderIso ι ψ).symm
    (deck (Z₂) g) (deck (O) g) (orderCompactBaseChange_deck ι ψ r s C n g)
  apply NatTrans.ext
  funext j
  exact NatTrans.congr_app h j

/-- Average the actual deck operations over the finite field of character
values, after absolute compact cohomology with character-order coefficients. -/
def orderValueProjector : Module.End (Kχ) ((rat).obj (vec)) :=
  (Fintype.card (PhaseDeck k) : Kχ)⁻¹ • ∑ g : PhaseDeck k, c g • ((rat).map (act g)).hom

theorem orderValueProjector_transport (x : (rat).obj ((changeDiagram).obj (old))) :
    ((rat).mapIso (orderCompactCoverTowerIso ι ψ r s C n)).toLinearEquiv (absoluteOrderProjector n r s C ι ψ x) =
      orderValueProjector ι ψ r s C n (((rat).mapIso (orderCompactCoverTowerIso ι ψ r s C n)).toLinearEquiv x) := by
  let e := ((rat).mapIso (orderCompactCoverTowerIso ι ψ r s C n)).toLinearEquiv
  let u := (orderCompactCoverTowerIso ι ψ r s C n).hom
  have commute (g : PhaseDeck k) : e (((rat).map ((changeDiagram).map (oldAct g))) x) = ((rat).map (act g)) (e x) :=
    ConcreteCategory.congr_hom (((rat).map_comp _ u).symm.trans
      ((congrArg (rat).map (orderCompactCoverTowerIso_deck ι ψ r s C n g)).trans ((rat).map_comp u _))) x
  change e (((Fintype.card (PhaseDeck k) : Kχ)⁻¹ • ∑ g : PhaseDeck k, c g • ((rat).map ((changeDiagram).map (oldAct g))).hom) x) =
    ((Fintype.card (PhaseDeck k) : Kχ)⁻¹ • ∑ g : PhaseDeck k, c g • ((rat).map (act g)).hom) (e x)
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
  apply congrArg
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (c g • ·) (commute g)

/-- Intertwining endomorphisms through a linear equivalence identifies their image ranks. -/
theorem projectorRank_eq_of_intertwining {F : Type} [Field F] {V W : ModuleCat.{1} F}
    (e : V ≃ₗ[F] W) (p : Module.End F V) (q : Module.End F W)
    (h : ∀ x, e (p x) = q (e x)) : Module.finrank F p.range = Module.finrank F q.range := by
  apply LinearEquiv.finrank_eq (e.ofSubmodules p.range q.range ?_)
  rw [← LinearMap.range_comp,show e.toLinearMap.comp p = q.comp e.toLinearMap from LinearMap.ext h]
  exact LinearMap.range_comp_of_range_eq_top q e.range

theorem absoluteOrderRank_eq_valueProjector :
    Module.finrank (Kχ) (LinearMap.range (absoluteOrderProjector n r s C ι ψ)) =
      Module.finrank (Kχ) (LinearMap.range (orderValueProjector ι ψ r s C n)) :=
  projectorRank_eq_of_intertwining (F := Kχ) (V := (rat).obj ((changeDiagram).obj (old))) (W := (rat).obj (vec))
    (((rat).mapIso (orderCompactCoverTowerIso ι ψ r s C n)).toLinearEquiv)
    (absoluteOrderProjector n r s C ι ψ) (orderValueProjector ι ψ r s C n)
    (orderValueProjector_transport ι ψ r s C n)

end DimensionGrowth.Deligne
