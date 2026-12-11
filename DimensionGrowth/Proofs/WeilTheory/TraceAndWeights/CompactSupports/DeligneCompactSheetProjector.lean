/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Coverings.DeligneSheetArithmeticComparison

/-! Compute the arithmetic signed projector on the geometric permutation
tower of the simultaneous cover at positive order precisions. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
section Compact
open BettiPhaseGraph EllipticArtinSchreier
variable {k A Ω : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Field Ω] [Algebra Ω A] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r s : A)
    (unit : IsUnit s) (two : IsUnit (2 : A))
    (C : CompactificationOf (Over.mk (Spec.algebraMap Ω A))) (n : ℕ)
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "f" => Spec.algebraMap Ω A
local notation "X" => Spec (.of A)
local notation "Z" => deckPairRing k r s
local notation "π" => Spec.algebraMap A (Z)
local notation "et" => (unitDeckCover_etaleBasis k r s unit two).1
local notation "coverObj" => AffineEtaleStalk.siteObject A (Z) (et)
local notation "up" => ModuleCat.uliftFunctor.{1,0} (O)
local notation "liftSh" => sheafCompose (X).smallEtaleTopology (up)
local notation "sheet" => permutationValueSheaf (Λ := (O)) (coverObj)
local notation "values" => (up) ⋙ locallyConstantCoefficient (O) (Spec (.of (Z))) ⋙ Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} (O) (π)
local notation "H" => DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} (O) (X)) 0 ⋙ compactlySupportedCohomologyGroup.{0,0} Ω (f) C (O) (n : ℤ)
local notation "T" => positiveOrderQuotients ι ψ
local notation "rat" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} (O)) ⥤ _) ⋙ ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)
local notation "deck" g:arg => (arithmeticDeckSiteIso r s unit two g).symm
local notation "σ" g:arg => Functor.whiskerRight (permutationValueDeck (Λ := (O)) (coverObj) (deck g).hom) (liftSh)
local notation "τ" g:arg => Functor.whiskerLeft (up) (coefficientFunctionDeckMap (O) r s g)
local notation "d₁" g:arg => Functor.whiskerLeft (T) (Functor.whiskerRight (σ g) (H))
local notation "d₂" g:arg => Functor.whiskerLeft (T) (Functor.whiskerRight (τ g) (H))
local notation "coh" => (T) ⋙ (((sheet) ⋙ (liftSh)) ⋙ (H))
local notation "vec" => (T) ⋙ ((values) ⋙ (H))
local notation "c" => signedCharacterValue ι ψ

/-- On the two-root chart the arithmetic character projector can be computed
by inverse permutations of individual sheets on the geometric coefficient tower. -/
def orderSheetProjector : Module.End (Kχ) ((rat).obj (coh)) :=
  (Fintype.card (PhaseDeck k) : Kχ)⁻¹ • ∑ g : PhaseDeck k, c g • ((rat).map (d₁ g)).hom

@[no_expose] def compactCoverSheetIso : coh ≅ vec :=
  Functor.isoWhiskerLeft (T) (Functor.isoWhiskerRight (arithmeticCoverSheetIso (k := k) r s unit two (O)) (H))

theorem compactCoverSheetIso_deck (g : PhaseDeck k) :
    (d₁ g) ≫ (compactCoverSheetIso ι ψ r s unit two C n).hom =
      (compactCoverSheetIso ι ψ r s unit two C n).hom ≫ (d₂ g) := by
  apply NatTrans.ext
  funext j
  let M := (T).obj j
  let e := (arithmeticCoverSheetIso (k := k) r s unit two (O)).hom.app M
  have w := NatTrans.congr_app (arithmeticCoverSheetIso_deck r s unit two (O) g) M
  change (H).map ((σ g).app M) ≫ (H).map e = (H).map e ≫ (H).map ((τ g).app M)
  exact ((H).map_comp _ _).symm.trans (((H).congr_map w).trans ((H).map_comp _ _))

theorem orderSheetProjector_transport (x : (rat).obj (coh)) :
    ((rat).mapIso (compactCoverSheetIso ι ψ r s unit two C n)).toLinearEquiv (orderSheetProjector ι ψ r s unit two C n x) =
      orderValueProjector ι ψ r s C n (((rat).mapIso (compactCoverSheetIso ι ψ r s unit two C n)).toLinearEquiv x) := by
  let e := ((rat).mapIso (compactCoverSheetIso ι ψ r s unit two C n)).toLinearEquiv
  let u := (compactCoverSheetIso ι ψ r s unit two C n).hom
  have w (g : PhaseDeck k) : e (((rat).map (d₁ g)) x) = ((rat).map (d₂ g)) (e x) :=
    ConcreteCategory.congr_hom (((rat).map_comp _ u).symm.trans
      ((congrArg (rat).map (compactCoverSheetIso_deck ι ψ r s unit two C n g)).trans ((rat).map_comp u _))) x
  change e (((Fintype.card (PhaseDeck k) : Kχ)⁻¹ • ∑ g : PhaseDeck k, c g • ((rat).map (d₁ g)).hom) x) =
    ((Fintype.card (PhaseDeck k) : Kχ)⁻¹ • ∑ g : PhaseDeck k, c g • ((rat).map (d₂ g)).hom) (e x)
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
  apply congrArg
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (c g • ·) (w g)

theorem orderSheetRank_eq_valueProjector :
    Module.finrank (Kχ) (LinearMap.range (orderSheetProjector ι ψ r s unit two C n)) =
      Module.finrank (Kχ) (LinearMap.range (orderValueProjector ι ψ r s C n)) :=
  projectorRank_eq_of_intertwining (F := Kχ) (V := (rat).obj (coh)) (W := (rat).obj (vec))
    (((rat).mapIso (compactCoverSheetIso ι ψ r s unit two C n)).toLinearEquiv)
    (orderSheetProjector ι ψ r s unit two C n) (orderValueProjector ι ψ r s C n)
    (orderSheetProjector_transport ι ψ r s unit two C n)
end Compact

end DimensionGrowth.Deligne
