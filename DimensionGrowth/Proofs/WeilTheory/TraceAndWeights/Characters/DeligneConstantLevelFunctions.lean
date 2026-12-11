/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneAdicDeckCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.ConstantSystem
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ConstantLevelExtComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExamplesSheaves.ConstantModuleSheafSections

/-! Normalize the finite-level realization of the arithmetic constant system
as locally constant functions by prescribing the image of its generator. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable (B : BigEtaleSite.{0}) (X : B.Scheme) (R : Type) [CommRing R]
local notation "U" => SmallEtale.final B X.obj X.property
local notation "T" => (toEtaleSite B X.obj X.property).obj (U)
local notation "J" => X.obj.smallEtaleTopology
local notation "M" => ModuleCat.of R (ULift.{1} R)
local notation "E" => sheafEquiv B X.obj X.property (ModuleCat.{1} R)
local notation "P" => moduleShriekConstant.{0,0,0} B X R (U)
local notation "S" => (E).functor.obj (P)
local notation "C" => smallEtaleLocallyConstantMapsModuleSheaf.{0,0} R X.obj (M)
local notation "unitFn" => (LocallyConstant.const (T).left (ULift.up (1 : R)) : (C).obj.obj (op (T)))

def shriekFinalEvaluation (F : EtaleModules.{0,0} R X.obj) :
    ((S) ⟶ F) ≃ F.obj.obj (op (T)) :=
  ((E).toAdjunction.homEquiv (P) F).trans
    (moduleShriekConstantSectionEquiv.{0,0,0} B X R (U) ((E).inverse.obj F))

theorem shriekFinalEvaluation_comp {F G : EtaleModules.{0,0} R X.obj} (a : (S) ⟶ F) (b : F ⟶ G) :
    shriekFinalEvaluation B X R G (a ≫ b) = (b.hom.app (op (T))).hom (shriekFinalEvaluation B X R F a) := by
  simp only [shriekFinalEvaluation,Equiv.trans_apply,Adjunction.homEquiv_naturality_right]
  let q := (E).toAdjunction.homEquiv (P) F a
  have h₁ := moduleShriekConstantSectionEquiv_apply B X R (U) ((E).inverse.obj G) (q ≫ (E).inverse.map b)
  have h₂ := moduleShriekConstantSectionEquiv_apply B X R (U) ((E).inverse.obj F) q
  exact h₁.trans (congrArg (b.hom.app (op (T))).hom h₂.symm)

def constantFunctionsEvaluation (F : EtaleModules.{0,0} R X.obj) :
    ((C) ⟶ F) ≃ F.obj.obj (op (T)) :=
  ((smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0,0} R X.obj (M)).symm.homCongr
    (Iso.refl F)).trans
    (((constantSheafAdj (J) (ModuleCat.{1} R) (isTerminal_toEtaleSite_final B X.obj X.property)).homEquiv (M) F).trans
      (((ModuleCat.coyonedaULiftSelfIso.{0,1} R).app (F.obj.obj (op (T)))).toEquiv))

theorem constantFunctionsEvaluation_apply {F : EtaleModules.{0,0} R X.obj} (a : (C) ⟶ F) :
    constantFunctionsEvaluation B X R F a = (a.hom.app (op (T))).hom (unitFn) := by
  let e := smallEtaleConstantSheafIsoLocallyConstantMapsModule.{0,0} R X.obj (M)
  change ((constantSheafAdj (J) (ModuleCat.{1} R) _).homEquiv (M) F (e.hom ≫ a ≫ 𝟙 F)).hom
    (ULift.up 1) = _
  rw [Category.comp_id,Stacks.ConstantSheaf.constantSheafAdj_homEquiv_apply_eq]
  exact congrArg (a.hom.app (op (T))).hom
    (constantSheafToSmallEtaleLocallyConstantMapsModule_unit R X.obj (M) (op (T)) (ULift.up 1))

def constantLevelFunctionsIso : (S) ≅ (C) where
  hom := (shriekFinalEvaluation B X R (C)).symm (unitFn)
  inv := (constantFunctionsEvaluation B X R (S)).symm (shriekFinalEvaluation B X R (S) (𝟙 _))
  hom_inv_id := by
    apply (shriekFinalEvaluation B X R (S)).injective
    rw [shriekFinalEvaluation_comp,Equiv.apply_symm_apply,← constantFunctionsEvaluation_apply,Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (constantFunctionsEvaluation B X R (C)).injective
    rw [constantFunctionsEvaluation_apply,constantFunctionsEvaluation_apply]
    let f := (shriekFinalEvaluation B X R (C)).symm (unitFn)
    let g := (constantFunctionsEvaluation B X R (S)).symm (shriekFinalEvaluation B X R (S) (𝟙 _))
    change (f.hom.app (op (T))).hom ((g.hom.app (op (T))).hom (unitFn)) = (unitFn)
    rw [← constantFunctionsEvaluation_apply,show constantFunctionsEvaluation B X R (S) g = _ from
      Equiv.apply_symm_apply _ _,← shriekFinalEvaluation_comp,Category.id_comp]
    exact Equiv.apply_symm_apply _ _

theorem constantLevelFunctionsIso_generator :
    shriekFinalEvaluation B X R (C) (constantLevelFunctionsIso B X R).hom = (unitFn) :=
  Equiv.apply_symm_apply _ _

/-- On the bounded site the same normalization is a map directly out of
the sheaf used in the definition of each arithmetic coefficient level. -/
def boundedLevelFunctionsIso : (P) ≅ (E).inverse.obj (C) :=
  (E).unitIso.app (P) ≪≫ (E).inverse.mapIso (constantLevelFunctionsIso B X R)

theorem boundedLevelFunctionsIso_generator :
    ((boundedLevelFunctionsIso B X R).hom.hom.app (op (U))).hom
      (moduleShriekConstantGenerator B X R (U)) = (unitFn) := by
  let g := (E).toAdjunction.homEquiv (P) (C) (constantLevelFunctionsIso B X R).hom
  exact (moduleShriekConstantSectionEquiv_apply B X R (U) ((E).inverse.obj (C)) g).symm.trans
    (constantLevelFunctionsIso_generator B X R)

end DimensionGrowth.Deligne
