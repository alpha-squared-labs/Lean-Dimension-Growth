/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzCyclicOrderComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.HigherDirectImageExtendScalars

/-! Generators of a finite coefficient module induce generators of its
higher direct image after extension of scalars. The decomposition takes
place before applying the additive higher direct image. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {B A : Type} [CommRing B] [CommRing A] (φ : B →+* A)
    {X Y : Scheme.{0}} (f : X ⟶ Y) (q : ℕ)
local notation "res" => ModuleCat.restrictScalars.{1} φ
local notation "resY" => etaleModuleRestrictScalars φ Y
local notation "A₁" => ModuleCat.of A (ULift.{1} A)
local notation "cB" => constantSheaf X.smallEtaleTopology (ModuleCat.{1} B)
local notation "cA" => constantSheaf X.smallEtaleTopology (ModuleCat.{1} A)
local notation "RB" => (Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} B f).rightDerived q
local notation "RA" => (Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} A f).rightDerived q
local notation "F" => (cB) ⋙ (RB)
local notation "H" => rightDerivedConstantUnit f q A

def unitScalarMap (a : A) : (A₁) ⟶ (A₁) :=
  ModuleCat.ofHom (a • (LinearMap.id : ULift.{1} A →ₗ[A] ULift.{1} A))

private def restrictedConstantRow : ((F).obj ((res).obj (A₁))) ≅ (resY).obj (H) :=
  (RB).mapIso ((etaleModuleRestrictScalarsConstantIso φ X).app (A₁)).symm ≪≫
    ((etaleModuleRightDerivedDirectImageRestrictScalarsNatIso φ f q).app ((cA).obj (A₁))).symm

private theorem restrictedConstantRow_smul (a : A) :
    (F).map ((res).map (unitScalarMap a)) ≫ (restrictedConstantRow φ f q).hom =
      (restrictedConstantRow φ f q).hom ≫ (resY).map ((etaleModuleSMul Y a).app (H)) := by
  let e := (etaleModuleRestrictScalarsConstantIso φ X).app (A₁)
  let h := (etaleModuleRightDerivedDirectImageRestrictScalarsNatIso φ f q).app ((cA).obj (A₁))
  let m := unitScalarMap a
  have h₁ : (cB).map ((res).map m) ≫ e.inv = e.inv ≫ (etaleModuleRestrictScalars φ X).map ((cA).map m) :=
    (etaleModuleRestrictScalarsConstantIso φ X).inv.naturality m
  have h₂ : (RB).map ((etaleModuleRestrictScalars φ X).map ((cA).map m)) ≫ h.inv =
      h.inv ≫ (resY).map ((RA).map ((cA).map m)) :=
    (etaleModuleRightDerivedDirectImageRestrictScalarsNatIso φ f q).inv.naturality _
  have sm : (RA).map ((cA).map m) = (etaleModuleSMul Y a).app (H) := by
    change (RA).map ((cA).map (ModuleCat.ofHom (a • LinearMap.id))) = _
    rw [← etaleModuleSMul_app_constantSheaf X a (A₁)]
    exact rightDerived_etaleModuleDirectImage_map_etaleModuleSMul f a q _
  change (RB).map ((cB).map ((res).map m)) ≫ (RB).map e.inv ≫ h.inv =
    ((RB).map e.inv ≫ h.inv) ≫ _
  rw [← Functor.map_comp_assoc,h₁,Functor.map_comp,Category.assoc,h₂,sm,Category.assoc]

/-- If scalar multiples of one coefficient map split-generate the restricted
unit module, the adjoint map onto its proper row is epic in every degree. -/
theorem constantRow_hasQuotient (M : ModuleCat.{1} B)
    (inc : M ⟶ (res).obj (A₁)) {I : Type} [Fintype I]
    (p : I → ((res).obj (A₁) ⟶ M)) (b : I → A)
    (gen : ∑ i, p i ≫ inc ≫ (res).map (unitScalarMap (b i)) = 𝟙 _) :
    ∃ a : (etaleModuleExtendScalars φ Y).obj ((F).obj M) ⟶ (H), Epi a := by
  classical
  let adj := etaleModuleExtendScalarsAdj φ Y
  let e := restrictedConstantRow φ f q
  let g := (F).map inc ≫ e.hom
  let a := (adj.homEquiv _ _).symm g
  refine ⟨a,⟨?_⟩⟩
  intro Z u w eq
  have h := congrArg (adj.homEquiv _ Z) eq
  rw [adj.homEquiv_naturality_right,adj.homEquiv_naturality_right] at h
  change (adj.homEquiv _ _ a) ≫ _ = (adj.homEquiv _ _ a) ≫ _ at h
  rw [show adj.homEquiv _ _ a = g from Equiv.apply_symm_apply ..] at h
  have cg : (cB).Additive := (constantSheafAdj _ _ terminalIsTerminal).left_adjoint_additive
  have rg : (RB).Additive := (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives _).additive q
  have eq' (i : I) (v : (H) ⟶ Z) :
      (F).map (p i ≫ inc ≫ (res).map (unitScalarMap (b i))) ≫ e.hom ≫ (resY).map v =
       (F).map (p i) ≫ g ≫ (resY).map v ≫ (resY).map ((etaleModuleSMul Y (b i)).app Z) := by
    have nat := (etaleModuleSMul Y (b i)).naturality v
    simp only [Functor.id_map] at nat
    simp only [Functor.map_comp,Category.assoc]
    rw [← Category.assoc ((F).map ((res).map _)) e.hom,restrictedConstantRow_smul,
      Category.assoc,← Functor.map_comp,← nat,Functor.map_comp]
    simp only [g,Category.assoc]
    rfl
  apply (resY).map_injective
  apply (cancel_epi e.hom).mp
  have steps (v : (H) ⟶ Z) : e.hom ≫ (resY).map v =
      ∑ i, (F).map (p i ≫ inc ≫ (res).map (unitScalarMap (b i))) ≫ e.hom ≫ (resY).map v := by
    rw [← Preadditive.sum_comp,← Functor.map_sum,gen,(F).map_id,Category.id_comp]
  rw [steps u,steps w]
  apply Finset.sum_congr rfl
  intro i _
  rw [eq' i u,eq' i w,← Category.assoc g,← Category.assoc g,h]

end DimensionGrowth.Katz.ProjectivePencil
