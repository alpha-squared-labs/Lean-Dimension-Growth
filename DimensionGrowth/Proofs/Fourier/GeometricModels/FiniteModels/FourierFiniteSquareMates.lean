/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierTensorSquareCoordinates
import all DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteDeckBaseChange
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseFiniteProjection
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierExactDeckAction
import all DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteDerivedDeck

/-! Comparing the projection-formula mate and the geometric finite
base-change square at exactly the same étale derived object. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits additive_etaleModulesEquivalence
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
variable (Λ : Type) [CommRing Λ]
local notation "P" m:arg => etaleModuleDerivedInverseImageGeneral.{0,0} Λ m
local notation "F" m:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ m
local notation "p" m:arg => etaleModuleInverseImage.{0,0} Λ m
local notation "q" m:arg => etaleModuleDirectImage.{0,0} Λ m
local notation "η" m:arg => etaleModuleDerivedDirectImageUnboundedUnit.{0,0} Λ m
local notation "cx" F₀:arg => (F₀).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "Q" => DerivedCategory.Q
local notation "pc" m:arg => (p m).mapDerivedCategoryFactors
variable {X Y X' Y' : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] (g : Y' ⟶ Y) (f' : X' ⟶ Y') [IsFinite f']
    (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g)
local notation "bc₁" => etaleModuleDerivedBaseChangeGeneral.{0,0} Λ f g g' f' w
local notation "B₀" => etaleModuleBaseChangeGeneral.{0,0} Λ f g g' f' w
variable (J : CochainComplex (EtaleModules.{0,0} Λ X) ℤ)

/-- The unit of the exact finite pushforward on the original étale
category, made into an isomorphism before taking stalks. -/
def finiteEtalePushUnitIso : (Q).obj ((cx (q f)).obj J) ≅ (F f).obj ((Q).obj J) := by
  have : IsIso ((η f).app J) := by rw [← finiteFactorsInv Λ f J]; infer_instance
  exact asIso ((η f).app J)

def phaseGeometricSquareSource :
    (P g).obj ((F f).obj ((Q).obj J)) ≅ (Q).obj ((cx (p g)).obj ((cx (q f)).obj J)) :=
  ((P g).mapIso (finiteEtalePushUnitIso Λ f J)).symm ≪≫ (pc g).app _

def phaseGeometricSquareTarget :
    (F f').obj ((P g').obj ((Q).obj J)) ≅ (Q).obj ((cx (q f')).obj ((cx (p g')).obj J)) :=
  (F f').mapIso ((pc g').app J) ≪≫ (finiteEtalePushUnitIso Λ f' _).symm

private theorem factorSquare {C : Type*} [Category* C] {A B S T H L : C}
    (a : S ≅ H) (b : H ≅ A) (c : T ≅ L) (d : L ≅ B) (u : A ⟶ B) (v : S ⟶ T)
    (h : a.hom ≫ b.hom ≫ u = v ≫ c.hom ≫ d.hom) :
    u ≫ (d.symm ≪≫ c.symm).hom = (b.symm ≪≫ a.symm).hom ≫ v := by
  apply (cancel_epi (a ≪≫ b).hom).mp
  apply (cancel_mono (c ≪≫ d).hom).mp
  simpa only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id_assoc,
    Iso.inv_hom_id,Category.comp_id] using h

/-- The exact finite square acts by the same ordinary cochain map as the
tensor square, with its own derived-functor endpoint identifications. -/
theorem phaseGeometricSquare_cochains :
    (bc₁).app ((Q).obj J) ≫ (phaseGeometricSquareTarget Λ f' g' J).hom =
      (phaseGeometricSquareSource Λ f g J).hom ≫ (Q).map ((NatTrans.mapHomologicalComplex (B₀) (ComplexShape.up ℤ)).app J) := by
  exact factorSquare ((pc g).app _).symm ((P g).mapIso (finiteEtalePushUnitIso Λ f J))
    (finiteEtalePushUnitIso Λ f' _) ((F f').mapIso ((pc g').app J)).symm _ _
    (etaleModuleDerivedBaseChange_fac_general Λ f g g' f' w J)

variable (I : CochainComplex (SheafOfModules.{1} (Stacks.SheafOfModules.Tensor.ringSheaf (RingedSite.ringedTopos.{1,1,1} (etaleRingedSite.{0,0} Λ X)).O)) ℤ)
local notation "J₀" => (cx (etaleRingedForget.{0,0} Λ X)).obj I
local notation "K₀" => (Q).obj (J₀)
local notation "e₀" => (phaseForgetLocalizedIso Λ X).app I
local notation "S₀" => (F f) ⋙ (P g)
local notation "T₀" => (P g') ⋙ (F f')
local notation "b₀" M:arg => etaleModuleDerivedSquareBaseChange Λ f g f' g' w M

/-- Endomorphism comparing the two explicit source identifications at
the same Fourier input. -/
def phaseFiniteMateSource :
    (S₀).obj (K₀) ≅ (S₀).obj (K₀) :=
  (S₀).mapIso (e₀).symm ≪≫ phaseTensorSquareSource Λ f g I ≪≫ (phaseGeometricSquareSource Λ f g (J₀)).symm

def phaseFiniteMateTarget :
    (T₀).obj (K₀) ≅ (T₀).obj (K₀) :=
  (T₀).mapIso (e₀).symm ≪≫ phaseTensorSquareTarget Λ f' g' I ≪≫ (phaseGeometricSquareTarget Λ f' g' (J₀)).symm

private theorem compareCoordinates {C : Type*} [Category* C] {A B A' B' S T : C}
    (a : A ≅ A') (b : B ≅ B') (p₁ : A' ≅ S) (q₁ : B' ≅ T) (p₂ : A ≅ S) (q₂ : B ≅ T)
    (u : A ⟶ B) (v : A' ⟶ B') (t : A ⟶ B) (m : S ⟶ T)
    (h : a.hom ≫ v = u ≫ b.hom) (hv : v ≫ q₁.hom = p₁.hom ≫ m) (ht : t ≫ q₂.hom = p₂.hom ≫ m) :
    u ≫ (b ≪≫ q₁ ≪≫ q₂.symm).hom = (a ≪≫ p₁ ≪≫ p₂.symm).hom ≫ t := by
  apply (cancel_mono q₂.hom).mp
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id,Category.comp_id,ht,Iso.inv_hom_id_assoc]
  rw [← Category.assoc,← h,Category.assoc,hv]

/-- Comparison for the actual projection mate and the geometric unbounded
base change on one and the same input. The remaining normalization is
entirely in the two displayed endpoint automorphisms. -/
theorem phaseFiniteMate_comparison :
    (b₀ (K₀)) ≫ (phaseFiniteMateTarget Λ f' g' I).hom =
      (phaseFiniteMateSource Λ f g I).hom ≫ (bc₁).app (K₀) := by
  let β := Stacks.CategoryTheory.BaseChange.twoSquare (etaleModuleDerivedInverseImageAdj.{0,0} Λ f)
    (etaleModuleDerivedInverseImageAdj.{0,0} Λ f') (etaleModuleDerivedInverseImageSquareIso Λ f g f' g' w) (Iso.refl _)
  exact compareCoordinates ((S₀).mapIso (e₀).symm) ((T₀).mapIso (e₀).symm) (phaseTensorSquareSource Λ f g I)
    (phaseTensorSquareTarget Λ f' g' I) (phaseGeometricSquareSource Λ f g (J₀)) (phaseGeometricSquareTarget Λ f' g' (J₀))
    _ _ _ _ (β.naturality (e₀).inv) (phaseTensorSquare_geometric Λ f g f' g' w I) (phaseGeometricSquare_cochains Λ f g f' g' w (J₀))

end DimensionGrowth.Fourier
