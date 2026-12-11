/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRingedDeckLocalization
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedTensorHom.InverseImageBaseChangeSquare

/-! The map entering the Fourier tensor projection, written on the same
localized geometric cochains as the exact finite action. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
open Stacks.Cohomology.ProjectionFormulaOfToposHom Stacks.CategoryTheory.ProjectionMapTransport
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
attribute [local instance] HasDerivedCategory.standard RingedSite.hasSheafCompose_forget₂_ringCat
  additive_etaleModulesEquivalence etaleRingedPullback_additive etaleRingedPullbackOnHomotopy_hasLeftDerivedFunctor
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal instHasSheafifyCRingedToposEtaleRingedSiteJType
variable (Λ : Type) [CommRing Λ] {X Y X' Y' : Scheme.{0}} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (w : g' ≫ f = f' ≫ g)
local notation "P" m:arg => etaleModuleDerivedInverseImage.{0,0} Λ m
local notation "F" m:arg => etaleModuleDerivedDirectImageUnbounded.{0,0} Λ m
local notation "LP" m:arg => etaleRingedDerivedPullback.{0,0} Λ m
local notation "RF" m:arg => etaleRingedDerivedPushforward.{0,0} Λ m
local notation "E" S:arg => etaleDerivedEquivalence.{0,0} Λ S
local notation "κ" m:arg => etaleRingedDerivedPullbackIso.{0,0} Λ m
local notation "ρ" m:arg => transportedPushforwardIso (E _) (E _) (etaleDerivedPushforwardIsoConj.{0,0} Λ m)
local notation "s" => etaleRingedToposHomSquareTwoIso.{0,0} Λ f g f' g' w
local notation "b" M:arg => etaleModuleDerivedSquareBaseChange Λ f g f' g' w M
local notation "β" M:arg => squareBaseChangeMap.{1} (s) M
local notation "src" M:arg => ((κ g).app ((F f).obj M)).symm ≪≫ (LP g).mapIso ((ρ f).app M)
local notation "tgt" M:arg => (ρ f').app ((P g').obj M) ≪≫ (RF f').mapIso ((κ g').app M).symm

private theorem squareOfConjugate {C : Type*} [Category* C] {A B S T : C} (i : A ≅ S) (j : B ≅ T)
    (u : A ⟶ B) (v : S ⟶ T) (h : u = i.hom ≫ v ≫ j.inv) : u ≫ j.hom = i.hom ≫ v := by
  rw [h]; simp

/-- The base change in the tensor projection is the ringed derived mate,
transported by the pullback and right-derived pushforward comparison isomorphisms. -/
theorem phaseTensorSquare_ringed (M : DerivedCategory (EtaleModules.{0,0} Λ X)) :
    (E Y').functor.map (b M) ≫ (tgt M).hom = (src M).hom ≫ (β ((E X).functor.obj M)) := by
  have h := map_baseChangeMap_transportSquareIso (E Y) (E X) (E Y') (E X') (κ f) (κ f') (κ g) (κ g')
    (Stacks.Cohomology.DerivedPullbackOfToposHom.derivedAdjunction.{1} (etaleRingedToposHom.{0,0} Λ f))
    (Stacks.Cohomology.DerivedPullbackOfToposHom.derivedAdjunction.{1} (etaleRingedToposHom.{0,0} Λ f'))
    (etaleDerivedPushforwardIsoConj.{0,0} Λ f) (etaleDerivedPushforwardIsoConj.{0,0} Λ f')
    (RingedToposHom.TwoIso.derivedPullbackSquareIso.{1} (s)) (Iso.refl _) M
  apply squareOfConjugate
  simpa only [etaleModuleDerivedSquareBaseChange,etaleModuleDerivedInverseImageSquareIso,
    etaleModuleDerivedInverseImageAdj,transportedAdjunction,squareBaseChangeMap,Iso.app_hom,Iso.app_inv,Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,Iso.symm_inv,Functor.mapIso_hom,
    Functor.mapIso_inv,Category.assoc] using h

local notation "rsh" S:arg => SheafOfModules.{1} (Stacks.SheafOfModules.Tensor.ringSheaf (RingedSite.ringedTopos.{1,1,1} (etaleRingedSite.{0,0} Λ S)).O)
local notation "Ψ" S:arg => etaleRingedForget.{0,0} Λ S
local notation "cx" F₀:arg => (F₀).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "Q" => DerivedCategory.Q
local notation "ht" => HomotopyCategory.quotient _ (ComplexShape.up ℤ)
variable [IsFinite f] [IsFinite f']
variable (I : CochainComplex (SheafOfModules.{1} (Stacks.SheafOfModules.Tensor.ringSheaf (RingedSite.ringedTopos.{1,1,1} (etaleRingedSite.{0,0} Λ X)).O)) ℤ)
local notation "K" => DerivedCategory.Qh.obj ((ht).obj I)
local notation "M₀" => (E X).inverse.obj (K)
local notation "J" => (cx (Ψ X)).obj I
local notation "p" m:arg => etaleModuleInverseImage.{0,0} Λ m
local notation "q" m:arg => etaleModuleDirectImage.{0,0} Λ m
local notation "SR" => (RF f) ⋙ (LP g)
local notation "TR" => (LP g') ⋙ (RF f')
local notation "rs" => (src (M₀)) ≪≫ (SR).mapIso ((E X).counitIso.app (K))
local notation "rt" => (tgt (M₀)) ≪≫ (TR).mapIso ((E X).counitIso.app (K))
local notation "D" => (E Y').inverse

/-- The source chart for the actual tensor base change on an arbitrary
ringed complex read as an étale input. -/
def phaseTensorSquareSource : (P g).obj ((F f).obj (M₀)) ≅ (Q).obj ((cx (p g)).obj ((cx (q f)).obj (J))) :=
  (E Y').unitIso.app _ ≪≫ (D).mapIso (rs) ≪≫ phaseFiniteSquareSource Λ f g I

def phaseTensorSquareTarget : (F f').obj ((P g').obj (M₀)) ≅ (Q).obj ((cx (q f')).obj ((cx (p g')).obj (J))) :=
  (E Y').unitIso.app _ ≪≫ (D).mapIso (rt) ≪≫ phaseFiniteSquareTarget Λ f' g' I

private theorem transposeTransport {C C' : Type*} [Category* C] [Category* C'] (e : C ≌ C')
    {A B S T : C} {U V : C'} (a : e.functor.obj A ≅ U) (b₁ : e.functor.obj B ≅ V)
    (s₁ : e.inverse.obj U ≅ S) (t₁ : e.inverse.obj V ≅ T)
    (u : A ⟶ B) (v : U ⟶ V) (q₁ : S ⟶ T)
    (h : e.functor.map u ≫ b₁.hom = a.hom ≫ v)
    (k : e.inverse.map v ≫ t₁.hom = s₁.hom ≫ q₁) :
    u ≫ (e.unitIso.app B ≪≫ e.inverse.mapIso b₁ ≪≫ t₁).hom =
      (e.unitIso.app A ≪≫ e.inverse.mapIso a ≪≫ s₁).hom ≫ q₁ := by
  have n := e.unitIso.hom.naturality u
  change u ≫ _ = _ ≫ e.inverse.map (e.functor.map u) at n
  simp only [Iso.trans_hom,Functor.mapIso_hom,Iso.app_hom,Category.assoc]
  rw [reassoc_of% n,← e.inverse.map_comp_assoc,h,e.inverse.map_comp,Category.assoc,k]

set_option maxHeartbeats 650000 in
/-- For the morphism used by the tensor projection formula itself, its
matrix in the finite cochain identifications is the geometric étale
base change. -/
theorem phaseTensorSquare_geometric :
    (b (M₀)) ≫ (phaseTensorSquareTarget Λ f' g' I).hom =
      (phaseTensorSquareSource Λ f g I).hom ≫ (Q).map
        ((NatTrans.mapHomologicalComplex (etaleModuleBaseChangeGeneral.{0,0} Λ f g g' f' w) (ComplexShape.up ℤ)).app (J)) := by
  let sqNat := Stacks.CategoryTheory.BaseChange.twoSquare
    (Stacks.Cohomology.DerivedPullbackOfToposHom.derivedAdjunction.{1} (etaleRingedToposHom.{0,0} Λ f))
    (Stacks.Cohomology.DerivedPullbackOfToposHom.derivedAdjunction.{1} (etaleRingedToposHom.{0,0} Λ f'))
    (RingedToposHom.TwoIso.derivedPullbackSquareIso.{1} (s)) (Iso.refl _)
  have nat := sqNat.naturality ((E X).counitIso.hom.app (K))
  have nat' : (SR).map ((E X).counitIso.hom.app (K)) ≫ (β (K)) =
      (β ((E X).functor.obj (M₀))) ≫ (TR).map ((E X).counitIso.hom.app (K)) := nat
  have ringed := phaseTensorSquare_ringed Λ f g f' g' w (M₀)
  have first : (E Y').functor.map (b (M₀)) ≫ (rt).hom = (rs).hom ≫ (β (K)) := by
    change _ ≫ (tgt (M₀)).hom ≫ _ = ((src (M₀)).hom ≫ _) ≫ _
    rw [← Category.assoc,ringed,Category.assoc]
    exact (congrArg ((src (M₀)).hom ≫ ·) nat'.symm).trans (Category.assoc _ _ _).symm
  exact transposeTransport (E Y') (rs) (rt) (phaseFiniteSquareSource Λ f g I) (phaseFiniteSquareTarget Λ f' g' I)
    _ (β (K)) _ first (phaseFiniteSquare_geometric Λ f g f' g' w I)

end DimensionGrowth.Fourier
