/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseConstantDescent
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckTensorProjection
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhasePunctureBoundary
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseDirectProjector
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseKernelProjector

/-! For the original Fourier kernel, equality of the observed upstairs
translations suffices to kill the character summand. The comparison on
the identity of the base is independent of the translation. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open ArtinSchreierTwist EtaleCompactSections EtaleSiteComparison
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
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
local notation "ρ" a:arg => moduleRestrictionIso Λ (d a).hom (d a) (Iso.refl _)
local notation "v₁" a:arg => (L (X)).map (inv (isoRestrictionConstant (d a) (M₀) (ModuleCat.of Λ Λ)))

/-- Zero translation in the original character projector. -/
theorem phaseInverseDeck_zero : phaseInverseDeck (k := k) r Λ 0 = 𝟙 _ := by
  apply (cancel_epi (directIso (k := k) r Λ).hom).mp
  have h := directIso_deck (k := k) r Λ 0
  rw [siteDeck_zero] at h
  let G := ArtinSchreierTwist.freeSections Λ (Y)
  let H := presheafToSheaf (Y).smallEtaleTopology (M₀)
  have eq : H.map (G.map (𝟙 (V))) = 𝟙 _ :=
    (congrArg H.map (G.map_id (V))).trans (H.map_id (G.obj (V)))
  exact h.symm.trans ((congrArg (· ≫ (directIso (k := k) r Λ).hom) eq).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- Coefficient descent of the actual inverse site translation on the
constant unit, in the coefficient universe of the Fourier kernel. -/
def phaseTensorUnitDescent (a : k) : (P (d a).hom).obj (E) ⟶ (E) :=
  ((etaleModuleInverseImage.{0,0} Λ (d a).hom).mapDerivedCategorySingleFunctor 0).hom.app (C₁) ≫
    (s (X)).map ((ρ a).hom.app (C₁) ≫ (v₁ a))

attribute [local instance] Deligne.smallEtaleModuleLift_preservesSheafification in

/-- In the standard coefficient universe, descent on the lifted phase unit
is the canonical inverse image of the constant complex. -/
theorem phaseTensorUnitDescent_constant (a : k) :
    let c := (constantCommuteCompose (X).smallEtaleTopology
      (ModuleCat.uliftFunctor.{1,0} Λ)).app (ModuleCat.of Λ Λ)
    phaseTensorUnitDescent r Λ a ≫ (s (X)).map c.hom =
      (P (d a).hom).map ((s (X)).map c.hom) ≫
        (etaleDerivedInverseImageSingleConstantIso Λ (d a).hom).hom := by
  exact phaseCoefficientLift_derivedUnit Λ (d a)

variable (K : DerivedCategory (EtaleModules.{0,0} Λ (Spec (.of A))))
local notation "J" => ((T (X)).obj (E)).obj ((P (π)).obj K)

/-- The upstairs finite action on the tensor of the lifted unit with the
pulled-back input, using the descent map appearing in the projection formula. -/
def phaseUpperTensorAction (a : k) : (F).obj (J) ⟶ (F).obj (J) :=
  letI := phaseDerivedCoverFinite (k := k) r
  finiteDerivedDeckAction Λ (π) (d a) (hd a) (J)
    (deckProjectionTensorDescent Λ (π) (d a) (hd a) (E) K (phaseTensorUnitDescent r Λ a))

private theorem sameThroughIso {C D : Type*} [Category* C] [Category* D] (O : C ⥤ D)
    {X₁ Y₁ Z₁ : C} (c : X₁ ≅ Y₁) (p : X₁ ≅ Z₁) (b : X₁ ≅ X₁)
    (t t₀ : X₁ ⟶ X₁) (r r₀ : Y₁ ⟶ Y₁) (u u₀ : Z₁ ⟶ Z₁)
    (ht : t ≫ c.hom = c.hom ≫ r) (ht₀ : t₀ ≫ c.hom = c.hom ≫ r₀)
    (hp : b.hom ≫ t ≫ p.hom = p.hom ≫ u) (hp₀ : b.hom ≫ t₀ ≫ p.hom = p.hom ≫ u₀)
    (h : O.map u = O.map u₀) : O.map r = O.map r₀ := by
  have h₁ := congrArg O.map hp
  have h₂ := congrArg O.map hp₀
  simp only [Functor.map_comp] at h₁ h₂
  rw [h] at h₁
  have ht' := (cancel_epi (O.mapIso b).hom).mp (h₁.trans h₂.symm)
  have ht'' := (cancel_mono (O.mapIso p).hom).mp ht'
  apply (cancel_epi (O.mapIso c).hom).mp
  change O.map c.hom ≫ O.map r = O.map c.hom ≫ O.map r₀
  rw [← O.map_comp,← O.map_comp,← ht,← ht₀,O.map_comp,O.map_comp,ht'']

/-- At any observation of the base derived category, if the upstairs
translations agree with the zero translation, then all original inverse
translations act as the identity after tensoring with the Fourier input. -/
theorem phaseTensor_fixed_of_upper (tors : IsAddTorsion Λ) {D : Type*} [Category* D]
    (O : DerivedCategory (sh (Y)) ⥤ D) (a : k)
    (h : O.map (phaseUpperTensorAction r Λ K a) = O.map (phaseUpperTensorAction r Λ K 0)) :
    O.map (((s (Y)) ⋙ (T (Y)).flip.obj K).map ((L (Y)).map (phaseInverseDeck r Λ a))) = 𝟙 _ := by
  have := phaseDerivedCoverFinite (k := k) r
  let tensor := (T (Y)).flip.obj K
  let c := (finiteDerivedDirectImageSingleIso Λ (π) 0).app (C₁)
  let p := etalePushforwardProjectionMap.{0,0} Λ (π) (E) K
  have : IsIso p := isIso_etalePushforwardProjectionMap_of_isProper Λ tors (π) (E) K
  let b := deckProjectionBaseIso Λ ((F).obj (E)) K
  let t := fun a : k => tensor.map (finiteDerivedDeckAction Λ (π) (d a) (hd a) (E) (phaseTensorUnitDescent r Λ a))
  let raw := fun a : k => ((s (Y)) ⋙ tensor).map ((L (Y)).map (phaseInverseDeck r Λ a))
  have hc (a : k) : t a ≫ (tensor.mapIso c).hom = (tensor.mapIso c).hom ≫ raw a := by
    exact ((tensor.map_comp _ _).symm.trans (congrArg tensor.map (phaseInverseDeck_derivedSingle r Λ a))).trans (tensor.map_comp _ _)
  have hp (a : k) : b.hom ≫ t a ≫ p = p ≫ phaseUpperTensorAction r Λ K a :=
    finiteDeck_tensorProjection Λ (π) (d a) (hd a) (E) K _
  have eq := sameThroughIso O (tensor.mapIso c) (asIso p) b (t a) (t 0) (raw a) (raw 0)
    _ _ (hc a) (hc 0) (hp a) (hp 0) h
  change O.map (raw a) = 𝟙 _
  rw [eq]
  dsimp only [raw]
  rw [phaseInverseDeck_zero]
  exact ((L (Y)) ⋙ ((s (Y)) ⋙ tensor) ⋙ O).map_id _

section Boundary
variable [Finite Λ] [IsIntegral (Spec (CommRingCat.of A))] [IsNormal (Spec (CommRingCat.of A))]
  {S : Scheme.{0}} (j : Spec (CommRingCat.of A) ⟶ S) [IsOpenImmersion j]
  (z : GeometricPoint S) (n : ℤ) (ψ : AddChar k Λ) (order : IsUnit (Fintype.card k : Λ))
  (zero : ∑ a : k, ψ a = 0) (site : BigEtaleSite.{0}) (small : schemeSizeBelow site.cutoff (Spec (CommRingCat.of A)))
  (x : GeometricPoint (Spec (CommRingCat.of A)))
local notation "Rj" => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ j
local notation "H" => DerivedCategory.homologyFunctor (sh S) n
local notation "pt" => (Scheme.pointSmallEtale z.hom).sheafFiber (A := ModuleCat.{1} Λ)
local notation "obs" => (Rj) ⋙ (H) ⋙ (pt)
include order zero in
/-- The boundary stalk of the actual phase vanishes as soon as the
upstairs tensor translations give the same observed endomorphism as the
zero translation. There is no hypothesis on the downstairs tensorator. -/
theorem phaseBoundary_zero_of_upperTensor
    (o : (finiteEtaleFiberFunctor x).obj (Stacks.ArtinSchreier.cover k A r))
    (eq : ∀ a : k, (obs).map (phaseUpperTensorAction r Λ K a) = (obs).map (phaseUpperTensorAction r Λ K 0)) :
    IsZero ((pt).obj ((H).obj ((Rj).obj (((T (Y)).obj ((s (Y)).obj
      (Stacks.ArtinSchreier.artinSchreierLevelSheaf k A r Λ ψ site small x o))).obj K)))) := by
  apply phaseBoundaryStalk_zero_of_fixed r Λ ψ order zero site small x o j K z n
  intro a
  unfold phaseBoundaryStalk
  exact phaseTensor_fixed_of_upper r Λ K isAddTorsion_of_finite (obs) a (eq a)
end Boundary

end DimensionGrowth.Fourier
