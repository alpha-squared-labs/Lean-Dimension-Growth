/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticOrderLimit
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactCohomologyNaturality
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CompactSupportExtNaturality
public import StacksFrontier.CategoryTheory.Abelian.RightDerivedTransport

/-! On a chart over the geometric field, realize the simultaneous cover
and its deck endomorphisms by absolute compact cohomology on that chart. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (Λ : Type) [CommRing Λ]

/-- Cohomology on the source of a scheme isomorphism agrees with
cohomology on its target, naturally in all coefficient morphisms. -/
@[no_expose] def inverseImageDerivedSectionsIso {Y Z : Scheme.{0}} (e : Y ≅ Z) (n : ℕ) :
    etaleModuleInverseImage.{0,0} Λ e.hom ⋙ (etaleModuleGlobalSections.{0,0} Λ Y).rightDerived n ≅
      (etaleModuleGlobalSections.{0,0} Λ Z).rightDerived n := by
  let d := etaleModuleDirectImage.{0,0} Λ e.hom
  let v := etaleModuleInverseImage.{0,0} Λ e.hom
  let Γ := etaleModuleGlobalSections.{0,0} Λ Z
  have : d.IsEquivalence := isEquivalence_smallEtalePushforward_hom e (ModuleCat.{1} Λ)
  have : v.IsEquivalence := (etaleModuleInverseImageAdj Λ e.hom).isEquivalence_left_of_isEquivalence_right
  let adj : v ⊣ d := etaleModuleInverseImageAdj Λ e.hom
  exact Functor.isoWhiskerLeft v (Functor.rightDerivedIsoOfNatIso (etaleModuleGlobalSectionsDirectImageIso e.hom Λ).symm n ≪≫
    d.compRightDerivedIso Γ n) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso adj.unit).symm (Γ.rightDerived n) ≪≫ Functor.leftUnitor _

variable {Ω : Type} [Field Ω] {X : Scheme.{0}} (f : X ⟶ Spec (.of Ω))
    (K : CompactificationOf (Over.mk f)) (n : ℕ)
local notation "Γ" Y:arg => etaleModuleGlobalSections.{0,0} Λ Y
local notation "pre" => fieldBaseChangeProj (Over.mk K.toBase) Ω
local notation "pull" => etaleModuleInverseImage.{0,0} Λ (pre)
local notation "zeroExt" => etaleModuleExtensionByZero.{0,0} Λ K.immersion
local notation "base" => fieldBaseChange (Over.mk K.toBase) Ω
local notation "single" => DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ X) 0

/-- If the chart is already over the chosen geometric field, the
Frobenius compact group functor is absolute compact cohomology. This
comparison uses the same compactification and every coefficient map. -/
@[no_expose] def geometricCompactAbsoluteIso :
    compactSupportSheafCohomology Λ f K Ω (n : ℤ) ≅
      (single) ⋙ compactlySupportedCohomologyGroup.{0,0} Ω f K Λ (n : ℤ) := by
  have idBase : specAlgebraMap Ω Ω = 𝟙 _ := Spec.map_id (CommRingCat.of Ω)
  have : IsIso (specAlgebraMap Ω Ω) := idBase ▸ inferInstance
  have : IsIso (pre) := inferInstanceAs (IsIso (pullback.fst K.toBase (specAlgebraMap Ω Ω)))
  let a : compactSupportSheafCohomology Λ f K Ω (n : ℤ) ≅ (zeroExt) ⋙ (pull) ⋙ (Γ (base)).rightDerivedPlus (n : ℤ) :=
    NatIso.ofComponents (fun M ↦ compactSupportFrobeniusSingleIso Λ f K Ω M (n : ℤ))
      (fun h ↦ compactSupportFrobeniusSingleIso_hom_naturality Λ f Ω K h (n : ℤ))
  let b := Functor.isoWhiskerLeft (pull) (Stacks.DerivedIndexing.rightDerivedIso (Γ (base)) n).symm ≪≫
    inverseImageDerivedSectionsIso Λ (asIso (pre)) n
  exact a ≪≫ Functor.isoWhiskerLeft (zeroExt) b ≪≫ (EndpointOrthogonality.compactDerivedSections Λ Ω f K n).symm

section Deck
variable {k R : Type} [Field k] [Fintype k] [CommRing R] [Algebra k R] (r s : R)
local notation "π" => Spec.algebraMap R (deckPairRing k r s)
local notation "P" Λ:arg => locallyConstantCoefficient Λ (Spec (.of (deckPairRing k r s))) ⋙
  etaleModuleDirectImage.{0,0} Λ (π)

/-- Pullback of coefficient functions by a deck transformation commutes
with every map of coefficient modules on the simultaneous cover. -/
def coefficientFunctionDeckMap (g : PhaseDeck k) : P Λ ⟶ P Λ where
  app M := (arithmeticDeckSheafAction r s Λ M g).asHom
  naturality _ _ h := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    rfl

variable [Algebra Ω R] (C : CompactificationOf (Over.mk (Spec.algebraMap Ω R)))
local notation "Z₂" => ℤ_[2]
local notation "T" => EtaleSpecialization.coefficientTower 2 ⋙ ModuleCat.uliftFunctor.{1,0} (Z₂)
local notation "F" => Spec.algebraMap Ω R
local notation "Geo" => compactSupportSheafCohomology (Z₂) (F) C Ω (n : ℤ)
local notation "H" => DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} (Z₂) (Spec (.of R))) 0 ⋙
  compactlySupportedCohomologyGroup.{0,0} Ω (F) C (Z₂) (n : ℤ)
local notation "oldTower" => (T) ⋙ (P (Z₂)) ⋙ (Geo)
local notation "smallTower" => EtaleSpecialization.coefficientTower 2
local notation "up" => ModuleCat.uliftFunctor.{1,0} (Z₂)
local notation "absTower" => (smallTower) ⋙ (((up) ⋙ (P (Z₂))) ⋙ (H))

def absoluteCompactDeckMap (g : PhaseDeck k) : absTower ⟶ absTower :=
  Functor.whiskerLeft (smallTower) (Functor.whiskerRight
    (Functor.whiskerLeft (up) (coefficientFunctionDeckMap (Z₂) r s g)) (H))

/-- Comparison on all positive coefficient precisions at once. -/
@[no_expose] def compactPermutationTowerAbsoluteIso : oldTower ≅ absTower :=
  Functor.isoWhiskerLeft (T) (Functor.isoWhiskerLeft (P (Z₂)) (geometricCompactAbsoluteIso (Z₂) (F) C n))

theorem compactPermutationTowerAbsoluteIso_deck (g : PhaseDeck k) :
    (arithmeticDeckTowerAction r s C Ω 2 (n : ℤ) g).asHom ≫ (compactPermutationTowerAbsoluteIso (k := k) n r s C).hom =
      (compactPermutationTowerAbsoluteIso (k := k) n r s C).hom ≫ absoluteCompactDeckMap n r s C g := by
  apply NatTrans.ext
  funext a
  exact (geometricCompactAbsoluteIso (Z₂) (F) C n).hom.naturality
    (arithmeticDeckSheafAction r s (Z₂) ((T).obj a) g).asHom

variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "orderExt" => ModuleCat.extendScalars.{0,0,1} (algebraMap (Z₂) (O))
local notation "toField" => ModuleCat.extendScalars.{0,0,1} (orderToCharacterField ι ψ)
local notation "B" => (Functor.whiskeringRight ℕᵒᵖ _ _).obj (orderExt) ⋙ lim ⋙ (toField)
local notation "c" => signedCharacterValue ι ψ
local notation "oldMap" g:arg => (arithmeticDeckTowerAction r s C Ω 2 (n : ℤ) g).asHom
local notation "absMap" g:arg => absoluteCompactDeckMap n r s C g

/-- The signed projector formed directly on absolute compact cohomology
of coefficient functions on the simultaneous cover. -/
def absoluteOrderProjector : Module.End (Kχ) ((B).obj (absTower)) :=
  (Fintype.card (PhaseDeck k) : Kχ)⁻¹ • ∑ g : PhaseDeck k, c g • ((B).map (absMap g)).hom

theorem absoluteOrderProjector_transport (x : (B).obj (oldTower)) :
    ((B).mapIso (compactPermutationTowerAbsoluteIso (k := k) n r s C)).toLinearEquiv
        (arithmeticOrderProjector ι ψ r s C (n : ℤ) x) =
      absoluteOrderProjector n r s C ι ψ (((B).mapIso (compactPermutationTowerAbsoluteIso (k := k) n r s C)).toLinearEquiv x) := by
  let e := ((B).mapIso (compactPermutationTowerAbsoluteIso (k := k) n r s C)).toLinearEquiv
  let u := (compactPermutationTowerAbsoluteIso (k := k) n r s C).hom
  have commute (g : PhaseDeck k) : e (((B).map (oldMap g)) x) = ((B).map (absMap g)) (e x) :=
    ConcreteCategory.congr_hom (((B).map_comp (oldMap g) u).symm.trans
      ((congrArg (B).map (compactPermutationTowerAbsoluteIso_deck n r s C g)).trans ((B).map_comp u (absMap g)))) x
  rw [arithmeticOrderProjector_apply]
  change e (((Fintype.card (PhaseDeck k) : Kχ)⁻¹ • ∑ g : PhaseDeck k, c g • ((B).map (oldMap g)).hom) x) =
    ((Fintype.card (PhaseDeck k) : Kχ)⁻¹ • ∑ g : PhaseDeck k, c g • ((B).map (absMap g)).hom) (e x)
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
  apply congrArg
  apply Finset.sum_congr rfl
  intro g _
  exact congrArg (c g • ·) (commute g)

theorem arithmeticOrderRank_eq_absoluteProjector :
    Module.finrank (Kχ) (LinearMap.range (arithmeticOrderProjector ι ψ r s C (n : ℤ))) =
      Module.finrank (Kχ) (LinearMap.range (absoluteOrderProjector n r s C ι ψ)) := by
  let e := ((B).mapIso (compactPermutationTowerAbsoluteIso (k := k) n r s C)).toLinearEquiv
  let A := arithmeticOrderProjector ι ψ r s C (n : ℤ)
  let D := absoluteOrderProjector n r s C ι ψ
  apply LinearEquiv.finrank_eq (e.ofSubmodules A.range D.range ?_)
  rw [← LinearMap.range_comp,show e.toLinearMap.comp A = D.comp e.toLinearMap from
    LinearMap.ext (absoluteOrderProjector_transport n r s C ι ψ)]
  exact LinearMap.range_comp_of_range_eq_top D e.range

end Deck
end DimensionGrowth.Deligne
