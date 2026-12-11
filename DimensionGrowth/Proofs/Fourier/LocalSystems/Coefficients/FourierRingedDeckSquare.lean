/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteDeckBaseChange
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierProjectionBaseChange
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperProjectionFormula.RingedBaseChangeComparison

/-! Comparison of the two étale base-change conventions at sheaf level for
the square used by the finite projection formula. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ]
local notation "M" => ModuleCat.{1} Λ
local notation "P" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "F" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "A" f:arg => etaleModuleInverseImageAdj.{0,0} Λ f
local notation "PC" f:arg g:arg => etaleModuleInverseImageCompIso.{0,0} Λ f g
local notation "FC" f:arg g:arg => etaleModuleDirectImageCompIso.{0,0} Λ f g

private theorem directComp {S T U : Scheme.{0}} (a : S ⟶ T) (b : T ⟶ U) (ab : S ⟶ U) (h : ab = a ≫ b) :
    smallEtalePushforwardComp' a b ab h (M) = (FC a b) ≪≫ eqToIso (congrArg (fun m => (F m)) h.symm) := by
  subst ab
  simp [smallEtalePushforwardComp', smallEtaleBaseChangeComp',etaleModuleDirectImageCompIso]

private theorem conjugate_of_unit {C D : Type*} [Category* C] [Category* D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂)
    (α : L₂ ⟶ L₁) (β : R₁ ⟶ R₂)
    (unit : ∀ X, a₂.unit.app X ≫ R₂.map (α.app X) = a₁.unit.app X ≫ β.app (L₁.obj X)) :
    conjugateEquiv a₁ a₂ α = β := by
  apply (conjugateEquiv a₁ a₂).eq_symm_apply.mp
  ext X
  apply (a₂.homEquiv X _).injective
  simpa only [Adjunction.homEquiv_unit,unit] using (unit_conjugateEquiv_symm a₁ a₂ β X)

variable {X Y X' Y' : Scheme.{0}} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
    (w : g' ≫ f = f' ≫ g)
local notation "e₁" => (PC f' g).symm
local notation "e₂" => (PC g' f).symm ≪≫ eqToIso (congrArg (fun m => (P m)) w)
local notation "β" => (FC g' f).hom ≫ eqToHom (congrArg (fun m => (F m)) w) ≫ (FC f' g).inv

/-- The base-change mate defined from the two vertical pullbacks is
exactly the mate defined from horizontal direct images, for every square. -/
theorem phaseSheafBaseChange_eq : etaleModuleBaseChange.{0,0} Λ f f' g g' w.symm =
    etaleModuleBaseChangeGeneral.{0,0} Λ f g g' f' w := by
  have conj : conjugateEquiv ((A f).comp (A g')) ((A g).comp (A f'))
      (Stacks.CategoryTheory.BaseChange.pullbackComparison (e₁) (e₂)) = (β) := by
    apply conjugate_of_unit
    intro K
    simpa only [Adjunction.comp_unit_app,Functor.comp_map,Functor.comp_obj,Category.assoc,Stacks.CategoryTheory.BaseChange.pullbackComparison,TwoSquare.mk,Iso.trans_hom,Iso.symm_hom] using
      unit_etaleModuleSquareInverseImageIso.{0,0} Λ f g f' g' w K
  unfold etaleModuleBaseChange etaleModuleBaseChangeGeneral
  apply (mateEquiv (A g') (A g)).eq_symm_apply.mpr
  unfold Stacks.CategoryTheory.BaseChange.twoSquare
  rw [iterated_mateEquiv_conjugateEquiv,conj]
  unfold smallEtaleDirectImageSquare
  rw [directComp Λ g' f _ rfl,directComp Λ f' g _ w]
  simp only [eqToIso_refl,Iso.trans_refl,Iso.trans_inv]
  rfl

local notation "rsh" S:arg => SheafOfModules.{1} (Stacks.SheafOfModules.Tensor.ringSheaf (RingedSite.ringedTopos.{1,1,1} (etaleRingedSite.{0,0} Λ S)).O)
local notation "Ψ" S:arg => etaleRingedForget.{0,0} Λ S
local notation "rf" m:arg => etaleRingedToposHom.{0,0} Λ m
local notation "Rβ" => RingedToposHom.TwoIso.moduleBaseChange (etaleRingedToposHomSquareTwoIso.{0,0} Λ f g f' g' w)
local notation "pc" m:arg => etaleRingedPullbackComparison.{0,0} Λ m
local notation "fc" m:arg => etaleRingedPushforwardComparison.{0,0} Λ m
local notation "B" => etaleModuleBaseChangeGeneral.{0,0} Λ f g g' f' w
attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat
attribute [local instance] Stacks.EtaleCohomology.additive_etaleModulesEquivalence
  Stacks.EtaleCohomology.etaleRingedPullback_additive Stacks.EtaleCohomology.etaleRingedToposHom_pushforwardModules_additive
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal Stacks.EtaleCohomology.instHasSheafifyCRingedToposEtaleRingedSiteJType

set_option maxHeartbeats 650000 in
/-- On modules over the constant ringed topos, forgetting the ringed
structure takes the base-change map to the geometric étale square. -/
theorem phaseRingedSquare_sheaf (I : rsh X) :
    (P g).map ((fc f).hom.app I) ≫ (B).app ((Ψ X).obj I) ≫ (F f').map ((pc g').hom.app I) =
      (pc g).hom.app ((rf f).pushforwardModules.obj I) ≫ (Ψ Y').map ((Rβ).app I) ≫
      (fc f').hom.app ((rf g').toModulesHom.pullbackModules.obj I) := by
  rw [← phaseSheafBaseChange_eq, Stacks.Cohomology.ProjectionFormulaOfToposHom.moduleBaseChange_app_eq_map (etaleRingedToposHomSquareTwoIso.{0,0} Λ f g f' g' w) I]
  exact etaleModuleBaseChange_etaleRingedForget.{0,0} Λ f g f' g' w I

local notation "cx" F₀:arg => (F₀).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "deg" τ:arg => NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)
local notation "rs" => etaleRingedToposHomSquareTwoIso.{0,0} Λ f g f' g' w

set_option maxHeartbeats 650000 in
/-- The comparison for the precise cochain arrow that computes the
unbounded derived base change of ringed topoi, before localization. -/
theorem phaseRingedSquare_complex (I : CochainComplex (rsh X) ℤ) :
    (cx (P g)).map ((deg (fc f).hom).app I) ≫ (deg (B)).app ((cx (Ψ X)).obj I) ≫
      (cx (F f')).map ((deg (pc g').hom).app I) =
    (deg (pc g).hom).app ((cx (rf f).pushforwardModules).obj I) ≫
      (cx (Ψ Y')).map (RingedToposHom.TwoIso.moduleBaseChangeComplex (rs) I) ≫
        (deg (fc f').hom).app ((cx (rf g').toModulesHom.pullbackModules).obj I) := by
  ext n : 1
  exact phaseRingedSquare_sheaf Λ f g f' g' w (I.X n)

end DimensionGrowth.Fourier
