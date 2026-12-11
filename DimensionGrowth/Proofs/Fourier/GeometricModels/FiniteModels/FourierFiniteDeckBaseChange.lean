/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierDeckSquareSheaf
import all DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteDerivedDeck
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierExactDeckAction
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseFiniteProjection

/-! The base change square of a deck map on a finite morphism induces
the original action on the unbounded derived direct image. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleSiteComparison Stacks.DerivedCategoryComparisons
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits comp_preservesFiniteLimits comp_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ]
local notation "sh" S:arg => EtaleModules.{0,0} Λ S
local notation "P" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "pb" f:arg => etaleModuleDerivedInverseImageGeneral.{0,0} Λ f
local notation "Q" => DerivedCategory.Q
local notation "cx" F:arg => (F).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "deg" τ:arg => NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)
local notation "qF" F:arg => (F).mapDerivedCategoryFactors
local notation "ID" S:arg => etaleModuleInverseImageIdIso.{0,0} Λ S

/-- Trivialize inverse image along the identity by the exact lift of the
ordinary identity comparison. -/
def deckDerivedId (S : Scheme.{0}) : (pb (𝟙 S)) ≅ 𝟭 _ :=
  mapDerivedCategoryIsoOfNatIso (P (𝟙 S)) (𝟭 _) (ID S) ≪≫ Functor.mapDerivedCategoryIdIso _

/-- The degreewise comparison from identity pullback to the original complex. -/
@[expose] def deckIdentityComplex (S : Scheme.{0}) (K : CochainComplex (sh S) ℤ) : (cx (P (𝟙 S))).obj K ⟶ K :=
  ((deg (ID S).hom).app K) ≫ (Functor.mapHomologicalComplexIdIso (sh S) (ComplexShape.up ℤ)).hom.app K

/-- The derived identity comparison on the localization of a complex. -/
theorem deckDerivedId_factors (S : Scheme.{0}) (K : CochainComplex (sh S) ℤ) :
    (qF (P (𝟙 S))).inv.app K ≫ (deckDerivedId Λ S).hom.app (DerivedCategory.Q.obj K) = DerivedCategory.Q.map (deckIdentityComplex Λ S K) := by
  change _ ≫ ((mapDerivedCategoryIsoOfNatIso (P (𝟙 S)) (𝟭 _) (ID S)).hom.app _ ≫
    (Functor.mapDerivedCategoryIdIso _).hom.app _) = _
  rw [mapDerivedCategoryIsoOfNatIso_hom_app_Q,Functor.mapDerivedCategoryIdIso_hom_app]
  simp only [Category.assoc,Iso.inv_hom_id_app_assoc,← Functor.map_comp]
  rfl

variable {X Y : Scheme.{0}} (π : X ⟶ Y) [IsFinite π] (d : X ≅ X) (hd : d.hom ≫ π = π)
local notation "M" => ModuleCat.{1} Λ
local notation "F" => Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} Λ π
local notation "G" => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ π
local notation "η" => etaleModuleDerivedDirectImageUnboundedUnit.{0,0} Λ π
local notation "P₀" => P (𝟙 Y)
local notation "P₁" => P d.hom
local notation "ρ" => moduleRestrictionIso Λ d.hom d (Iso.refl _)
local notation "e" => directImageDeckComparison π d hd (M) ≪≫ Functor.isoWhiskerRight (ρ).symm (F)
local notation "c" => finiteDerivedDirectImageIso Λ π
local notation "l₁" => mapDerivedCategoryIsoOfNatIso (F) ((P₁) ⋙ (F)) (e)
local notation "l₂" => Stacks.DerivedCategoryComparisons.mapDerivedCategoryCompIso (P₁) (F)
local notation "w" => hd.trans (Category.comp_id π).symm
local notation "BC" => etaleModuleDerivedBaseChangeGeneral.{0,0} Λ π (𝟙 Y) d.hom π (w)
local notation "B" => etaleModuleBaseChangeGeneral.{0,0} Λ π (𝟙 Y) d.hom π (w)

private theorem finiteFactors (K : CochainComplex (sh X) ℤ) :
    (η).app K ≫ (c).hom.app (DerivedCategory.Q.obj K) = (qF (F)).inv.app K := by
  have := Functor.isRightDerivedFunctor_of_inverts (HomologicalComplex.quasiIso (sh X) (ComplexShape.up ℤ)) _ (F).mapDerivedCategoryFactors
  have h := Functor.rightDerivedNatTrans_app (G) (F).mapDerivedCategory (η) (qF (F)).inv
    (HomologicalComplex.quasiIso (sh X) (ComplexShape.up ℤ)) (𝟙 _) K
  exact h.trans (Category.id_comp _)

private theorem finiteFactorsInv (K : CochainComplex (sh X) ℤ) :
    (qF (F)).inv.app K ≫ (c).inv.app (DerivedCategory.Q.obj K) = (η).app K := by
  rw [← finiteFactors,Category.assoc,(c).hom_inv_id_app]
  exact Category.comp_id _

omit [IsFinite π] in
private theorem coefficientComplex (K : CochainComplex (sh X) ℤ) :
    deckIdentityComplex Λ Y ((cx (F)).obj K) ≫ (deg (e).hom).app K = (deg (B)).app K := by
  ext n : 1
  change ((ID Y).hom.app ((F).obj (K.X n)) ≫ 𝟙 _) ≫
    ((directImageDeckComparison π d hd (M)).hom.app (K.X n) ≫ (F).map ((ρ).inv.app (K.X n))) = (B).app (K.X n)
  rw [Category.comp_id]
  exact (deckBaseChange_sheaf π d hd Λ (K.X n)).symm

/-- The geometric covering comparison on the finite derived direct image
before applying descent on its coefficient object. -/
def finiteDerivedDeckIso : (G) ≅ (pb d.hom) ⋙ (G) :=
  (c) ≪≫ (l₁) ≪≫ (l₂) ≪≫ Functor.isoWhiskerLeft (pb d.hom) (c).symm

private theorem deckFactors (K : CochainComplex (sh X) ℤ) :
    (η).app K ≫ (finiteDerivedDeckIso Λ π d hd).hom.app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map ((deg (e).hom).app K) ≫ (η).app ((cx (P₁)).obj K) ≫
        (G).map ((qF (P₁)).inv.app K) := by
  let K' := (cx (P₁)).obj K
  let a := (qF (P₁)).inv.app K
  have nat : (F).mapDerivedCategory.map a ≫ (c).inv.app _ = (c).inv.app (DerivedCategory.Q.obj K') ≫ (G).map a :=
    (c).inv.naturality a
  change (η).app K ≫ (c).hom.app _ ≫ (l₁).hom.app _ ≫ (l₂).hom.app _ ≫ (c).inv.app _ = _
  rw [mapDerivedCategoryIsoOfNatIso_hom_app_Q,mapDerivedCategoryCompIso_hom_app_Q,
    ← Category.assoc,finiteFactors]
  simp only [Category.assoc,Iso.inv_hom_id_app_assoc]
  change DerivedCategory.Q.map ((deg (e).hom).app K) ≫ (qF (F)).inv.app K' ≫ (F).mapDerivedCategory.map a ≫ (c).inv.app _ = _
  rw [nat,← Category.assoc ((qF (F)).inv.app K'),finiteFactorsInv]

/-- The actual derived base change arrow for a deck square is the finite
derived geometric covering comparison, after removing pullback by the
identity on the base. -/
theorem finiteDeck_baseChange :
    (BC) = Functor.whiskerLeft (G) (deckDerivedId Λ Y).hom ≫ (finiteDerivedDeckIso Λ π d hd).hom := by
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso (sh X) (ComplexShape.up ℤ))
  intro K
  let FK := (cx (F)).obj K
  let a := (qF (P₀)).inv.app FK
  let b := (η).app K
  have bIso : IsIso b := by
    change IsIso ((η).app K)
    rw [← finiteFactorsInv]
    infer_instance
  let T := pb (𝟙 Y)
  let x := ((deckDerivedId Λ Y).hom.app ((G).obj (DerivedCategory.Q.obj K)))
  have nat : T.map b ≫ x = (deckDerivedId Λ Y).hom.app (DerivedCategory.Q.obj FK) ≫ b :=
    (deckDerivedId Λ Y).hom.naturality b
  let pre := a ≫ T.map b
  have : IsIso pre := by dsimp only [pre,a]; infer_instance
  apply (cancel_epi pre).mp
  change (a ≫ T.map b) ≫ (BC).app (DerivedCategory.Q.obj K) = (a ≫ T.map b) ≫ x ≫ (finiteDerivedDeckIso Λ π d hd).hom.app _
  rw [Category.assoc,etaleModuleDerivedBaseChange_fac_general]
  rw [Category.assoc,← Category.assoc (T.map b),nat,Category.assoc,deckFactors,
    ← Category.assoc a,deckDerivedId_factors]
  have q := congrArg DerivedCategory.Q.map (coefficientComplex Λ π d hd K)
  rw [Functor.map_comp] at q
  rw [← q,Category.assoc]

/-- Apply the exact base-change comparison to the same descent used in
the original phase and in the Cartesian boundary calculation. -/
theorem finiteDerivedDeckAction_baseChange (E : DerivedCategory (sh X)) (u : (pb d.hom).obj E ⟶ E) :
    (BC).app E ≫ (G).map u =
      (deckDerivedId Λ Y).hom.app ((G).obj E) ≫ finiteDerivedDeckAction Λ π d hd E u := by
  rw [finiteDeck_baseChange]
  have nat := (c).inv.naturality u
  change (((deckDerivedId Λ Y).hom.app _ ≫ (c).hom.app E ≫ (l₁).hom.app E ≫ (l₂).hom.app E ≫ (c).inv.app _) ≫ (G).map u) =
    _ ≫ (c).hom.app E ≫ (l₁).hom.app E ≫ (l₂).hom.app E ≫ (F).mapDerivedCategory.map u ≫ (c).inv.app E
  simp only [Category.assoc, nat]

end DimensionGrowth.Fourier
