/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierProjectionBaseChange
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteDeckBaseChange
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperProjectionFormula.RingedBaseChangeComplex

/-! The unbounded square of constant ringed topoi on finite vertical maps
can be computed on every complex. Its source and target comparison maps
are fixed by the units of the two derived functors. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.Cohomology.DerivedPullbackOfToposHom Stacks.Cohomology.DerivedPushforward
open Stacks.Cohomology.ProjectionFormulaOfToposHom
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
attribute [local instance] HasDerivedCategory.standard RingedSite.hasSheafCompose_forget₂_ringCat
  Stacks.EtaleCohomology.additive_etaleModulesEquivalence etaleRingedPullback_additive
  etaleRingedToposHom_pushforwardModules_additive etaleRingedPullbackOnHomotopy_hasLeftDerivedFunctor
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal instHasSheafifyCRingedToposEtaleRingedSiteJType
variable (Λ : Type) [CommRing Λ]
local notation "rf" h:arg => etaleRingedToposHom.{0,0} Λ h
local notation "rsh" S:arg => SheafOfModules.{1} (Stacks.SheafOfModules.Tensor.ringSheaf (RingedSite.ringedTopos.{1,1,1} (etaleRingedSite.{0,0} Λ S)).O)
local notation "η" h:arg => etaleRingedDerivedPushforwardUnit.{0,0} Λ h
local notation "δ" h:arg => derivedPullbackComparison.{1,1,1,1,1,1} (rf h)
local notation "LP" h:arg => etaleRingedDerivedPullback.{0,0} Λ h
local notation "RF" h:arg => etaleRingedDerivedPushforward.{0,0} Λ h
local notation "cx" F:arg => (F).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "ht" => HomotopyCategory.quotient _ (ComplexShape.up ℤ)

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
/-- Exactness of the actual direct image on the constant ringed topos of
a finite map, obtained from exactness on étale module sheaves. -/
theorem finiteRingedPush_colimits : PreservesFiniteColimits (rf f).pushforwardModules :=
  preservesFiniteColimits_of_natIso (etaleRingedPushforwardModulesIso.{0,0} Λ f).symm

/-- Its right-derived unit is invertible on every unbounded complex. -/
theorem finiteRingedPush_unit : IsIso (η f) := by
  let F := (rf f).pushforwardModules
  have : PreservesFiniteColimits F := finiteRingedPush_colimits Λ f
  have : PreservesFiniteLimits F := preservesFiniteLimits_of_natIso (etaleRingedPushforwardModulesIso.{0,0} Λ f).symm
  exact Functor.isIso_of_isRightDerivedFunctor_of_inverts (RF f) (η f)
    (Stacks.DerivedFunctor.HigherDerivedOfExact.mapHomotopyCategory_inverts_quasiIso F)

variable {X' Y' : Scheme.{0}} (g : Y' ⟶ Y) (f' : X' ⟶ Y') [IsFinite f'] (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g)
local notation "s" => etaleRingedToposHomSquareTwoIso.{0,0} Λ f g f' g' w
variable (I : CochainComplex (SheafOfModules.{1} (Stacks.SheafOfModules.Tensor.ringSheaf (RingedSite.ringedTopos.{1,1,1} (etaleRingedSite.{0,0} Λ X)).O)) ℤ)
local notation "Ih" => (ht).obj I
local notation "K" => DerivedCategory.Qh.obj (Ih)
local notation "J" => ((rf g').toModulesHom.pullbackModules.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
local notation "IhF" => (pushforwardMapHomotopy (rf f)).obj (Ih)

/-- Source identification for the base-change map on the localized
complex, with pullback and finite pushforward compared degreewise. -/
def finiteRingedSquareSourceIso :
    (LP g).obj ((RF f).obj (K)) ≅ DerivedCategory.Qh.obj ((ht).obj ((cx (rf g).toModulesHom.pullbackModules).obj ((cx (rf f).pushforwardModules).obj I))) := by
  have := finiteRingedPush_unit Λ f
  have := isIso_etaleRingedDerivedPullbackComparison_app.{0,0} Λ g (IhF)
  exact ((LP g).mapIso (asIso ((η f).app (Ih)))).symm ≪≫ asIso ((δ g).app (IhF))

/-- Target identification with the finite pushforward of the degreewise
pullback, in the same direction as the source identification. -/
def finiteRingedSquareTargetIso :
    (RF f').obj ((LP g').obj (K)) ≅ DerivedCategory.Qh.obj ((ht).obj ((cx (rf f').pushforwardModules).obj (J))) := by
  have := finiteRingedPush_unit Λ f'
  have := isIso_etaleRingedDerivedPullbackComparison_app.{0,0} Λ g' (Ih)
  exact (RF f').mapIso (asIso ((δ g').app (Ih))) ≪≫ (asIso ((η f').app ((ht).obj (J)))).symm

private theorem changeSquare {C : Type*} [Category* C] {X Y U V M N : C}
    (a : X ≅ Y) (b : U ≅ V) (c : X ≅ M) (d : N ≅ V) (u : Y ⟶ N) (v : M ⟶ U)
    (eq : a.hom ≫ u ≫ d.hom = c.hom ≫ v ≫ b.hom) :
    u ≫ (d ≪≫ b.symm).hom = (a.symm ≪≫ c).hom ≫ v := by
  apply (cancel_epi a.hom).mp
  apply (cancel_mono b.hom).mp
  simpa only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc,
    Iso.inv_hom_id,Category.comp_id,Iso.hom_inv_id_assoc] using eq

include w in
/-- Read through these two identifications, the derived mate used by the
projection formula is the localization of its ordinary module square. -/
theorem finiteRingedSquare_localized :
    squareBaseChangeMap.{1} (s) (K) ≫ (finiteRingedSquareTargetIso Λ f' g' I).hom =
      (finiteRingedSquareSourceIso Λ f g I).hom ≫
        DerivedCategory.Qh.map ((ht).map (RingedToposHom.TwoIso.moduleBaseChangeComplex (s) I)) := by
  have := finiteRingedPush_unit Λ f
  have := finiteRingedPush_unit Λ f'
  have := isIso_etaleRingedDerivedPullbackComparison_app.{0,0} Λ g (IhF)
  have := isIso_etaleRingedDerivedPullbackComparison_app.{0,0} Λ g' (Ih)
  exact changeSquare ((LP g).mapIso (asIso ((η f).app (Ih)))) (asIso ((η f').app ((ht).obj (J))))
    (asIso ((δ g).app (IhF))) ((RF f').mapIso (asIso ((δ g').app (Ih)))) _ _
    (RingedToposHom.TwoIso.derivedBaseChange_fac (s) I)

end DimensionGrowth.Fourier
