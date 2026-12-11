/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleCoverTower
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleSheetDeck
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleStacksProjector

/-! Rational compact cohomology of the dyadic cover and the full arithmetic
permutation tower have isomorphic Frobenius after character specialization. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier BettiPhaseGraph EtaleLinearHom
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ₀" => Integral k
local notation "Z₂" => ℤ_[2]
local notation "ext₁" => ModuleCat.extendScalars.{0,0,1} (algebraMap Z₂ (Λ₀))
local notation "sp" => stacksCharacterLimit ι ψ
local notation "embed" => ModuleCat.extendScalars.{0,0,1} (algebraMap ℚ_[2] Coeff)
local notation "rat" => rationalLim.{1} (ℓ := 2)

/-- Compatibility with specialization only uses that the integral group ring
is finite free over the dyadic integers. -/
@[no_expose] def universalCoverLimitIso : (rat) ⋙ (embed) ≅
    (Functor.whiskeringRight ℕᵒᵖ _ _).obj (ext₁) ⋙ (sp) := by
  let := finiteBasisExtension_preservesTower (MonoidAlgebra.basis (Multiplicative k) Z₂)
  have eq : (algebraMap ℚ_[2] Coeff).comp (algebraMap Z₂ ℚ_[2]) =
      (specialize k ι ψ).comp (algebraMap Z₂ (Λ₀)) := by
    ext z
    exact (IsScalarTower.algebraMap_apply Z₂ ℚ_[2] Coeff z).symm.trans
      ((MonoidAlgebra.lift Z₂ Coeff (Multiplicative k) (twoAdicLift ι ψ).toMonoidHom).commutes z).symm
  let sq := (ModuleCat.extendScalarsComp (algebraMap Z₂ ℚ_[2]) (algebraMap ℚ_[2] Coeff)).symm ≪≫
    eqToIso (congrArg ModuleCat.extendScalars.{0,0,1} eq) ≪≫
    ModuleCat.extendScalarsComp (algebraMap Z₂ (Λ₀)) (specialize k ι ψ)
  exact Functor.isoWhiskerLeft lim sq ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (preservesLimitNatIso (J := ℕᵒᵖ) (ext₁)) _ ≪≫ Functor.associator _ _ _

private theorem map_commuteIso {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {X Y : C} {a : X ⟶ X} {b : Y ⟶ Y} (e : X ≅ Y) (he : a ≫ e.hom = e.hom ≫ b) :
    G.map a ≫ (G.mapIso e).hom = (G.mapIso e).hom ≫ G.map b :=
  (G.map_comp _ _).symm.trans ((congrArg G.map he).trans (G.map_comp _ _))

private theorem compose_commuteIso {C : Type*} [Category* C] {X Y Z : C}
    {a : X ⟶ X} {b : Y ⟶ Y} {c : Z ⟶ Z} (e : X ≅ Y) (t : Y ≅ Z)
    (h : a ≫ e.hom = e.hom ≫ b) (j : b ≫ t.hom = t.hom ≫ c) :
    a ≫ (e ≪≫ t).hom = (e ≪≫ t).hom ≫ c := by
  rw [Iso.trans_hom,← Category.assoc,h,Category.assoc,j,Category.assoc]

variable {F Ω A : Type} [Field F] [Fintype F] [Field Ω] [Algebra F Ω]
    [CommRing A] [Nontrivial A] [Algebra k A] (r s : A) (unit : IsUnit s) (two : IsUnit (2:A))
    (f : Spec (.of A) ⟶ Spec (.of F)) (J : CompactificationOf (Over.mk f)) (d : ℤ)
local notation "X" => Spec (.of A)
local notation "Y" => Spec (.of (deckPairRing k r s))
local notation "π" => Spec.algebraMap A (deckPairRing k r s)
local notation "fn" R:arg => ModuleCat.uliftFunctor.{1,0} R ⋙ locallyConstantCoefficient R (Y) ⋙ etaleModuleDirectImage.{0,0} R (π)
local notation "H" R:arg => compactSupportSheafCohomology R f J Ω d
local notation "D₀" => EtaleSpecialization.coefficientTower 2 ⋙ (fn Z₂) ⋙ (H Z₂)
local notation "D₁" => EndpointOrthogonality.regularCoefficientDiagram k ⋙ (fn Λ₀) ⋙ (H Λ₀)
local notation "quad" => KummerSign.permutationSheaf s (KummerSign.cover_finiteEtale s unit two).1 (Λ₀)
local notation "T" => universalPermutationTower (k := k) r ⋙ tensorCoefficientRight (quad)
local notation "lift" => sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (Λ₀))
local notation "E₁" => stacksTowerRealization (Ω := Ω) f J d ι ψ
local notation "a" => ArithmeticCoverValue.universalArithmeticTowerIso (Ω := Ω) (k := k) r s f J d
local notation "b₁" => Functor.isoWhiskerRight (universalSheetFunctionsIso (k := k) r s unit two).symm (H Λ₀)
local notation "cs" => ModuleCat.extendScalars.{0,0,1} (specialize k ι ψ)
local notation "u" => Functor.isoWhiskerRight (Functor.Initial.limIso (E := ModuleCat.{1} (Λ₀)) positivePrecision) (cs)

@[no_expose] def universalCoverFrobeniusIso : ((rat) ⋙ (embed)).obj (D₀) ≅ (E₁).obj (T) :=
  (universalCoverLimitIso ι ψ).app (D₀) ≪≫ (sp).mapIso (a) ≪≫ (u).app (D₁) ≪≫ (sp).mapIso (b₁)

variable (p q : ℕ) [Fact p.Prime] [CharP F p] (card : Fintype.card F = p^q)
local notation "Fr" R:arg => compactSupportSheafFrobenius R f J Ω p q card d
local notation "fr₀" => Functor.whiskerLeft (EtaleSpecialization.coefficientTower 2 ⋙ (fn Z₂)) (Fr Z₂)
local notation "fr₁" => Functor.whiskerLeft (EndpointOrthogonality.regularCoefficientDiagram k ⋙ (fn Λ₀)) (Fr Λ₀)
local notation "fr₂" => Functor.whiskerLeft ((T) ⋙ (lift)) (Fr Λ₀)
local notation "w" => stacksTowerFrobenius (Ω := Ω) f J d ι ψ p q card
local notation "e" => universalCoverFrobeniusIso (Ω := Ω) ι ψ r s unit two f J d

/-- The isomorphism compares the two specified Frobenius endomorphisms. -/
theorem universalCoverFrobeniusIso_commutes :
    ((rat) ⋙ (embed)).map (fr₀) ≫ (e).hom = (e).hom ≫ (w).app (T) := by
  apply compose_commuteIso
  · exact (universalCoverLimitIso ι ψ).hom.naturality (fr₀)
  apply compose_commuteIso
  · exact map_commuteIso (sp) (a) (ArithmeticCoverValue.universalArithmeticTowerIso_frobenius
      (Ω := Ω) (k := k) r s f J d p q card)
  apply compose_commuteIso
  · exact (u).hom.naturality (fr₁)
  apply map_commuteIso (sp) (b₁) (b := fr₂)
  apply NatTrans.ext
  funext n
  exact ((Fr Λ₀).naturality ((universalSheetFunctionsIso (k := k) r s unit two).inv.app n)).symm

section Deck
variable (g : PhaseDeck k)
local notation "u₀" R:arg => Functor.whiskerLeft (ModuleCat.uliftFunctor.{1,0} R) (coefficientFunctionDeckMap R r s g)
local notation "deck₀" => Functor.whiskerLeft (EtaleSpecialization.coefficientTower 2) (Functor.whiskerRight (u₀ Z₂) (H Z₂))
local notation "deck₁" => Functor.whiskerLeft (EndpointOrthogonality.regularCoefficientDiagram k) (Functor.whiskerRight (u₀ Λ₀) (H Λ₀))
local notation "deck₂" => universalJointDeck (k := k) r s unit two g

/-- The same rational isomorphism used for Frobenius intertwines every
arithmetic deck pullback on compact groups. -/
theorem universalCoverFrobeniusIso_deck :
    ((rat) ⋙ (embed)).map (deck₀) ≫ (e).hom = (e).hom ≫ (E₁).map (deck₂) := by
  apply compose_commuteIso
  · exact (universalCoverLimitIso ι ψ).hom.naturality (deck₀)
  apply compose_commuteIso
  · exact map_commuteIso (sp) (a) (ArithmeticCoverValue.universalArithmeticTowerIso_deck (Ω := Ω) r s f J d g)
  apply compose_commuteIso
  · exact (u).hom.naturality (deck₁)
  apply map_commuteIso (sp) (b₁) (b := Functor.whiskerRight (deck₂) ((lift) ⋙ (H Λ₀)))
  apply NatTrans.ext
  funext n
  let j := (universalSheetFunctionsIso (k := k) r s unit two).app n
  let t := (lift).map ((deck₂).app n)
  let m := (u₀ Λ₀).app ((EndpointOrthogonality.regularCoefficientDiagram k).obj n)
  have h : t ≫ j.hom = j.hom ≫ m := NatTrans.congr_app (universalSheetFunctionsIso_deck r s unit two g) n
  have v : m ≫ j.inv = j.inv ≫ t := by
    apply (cancel_epi j.hom).mp
    rw [← Category.assoc,← h,Category.assoc,Iso.hom_inv_id,Category.comp_id,Iso.hom_inv_id_assoc]
  exact ((H Λ₀).map_comp _ _).symm.trans (((H Λ₀).congr_map v).trans ((H Λ₀).map_comp _ _))
end Deck

end DimensionGrowth.Deligne
