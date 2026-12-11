/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.Specialization
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesCtf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.CoefficientsGerm
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.SpecializationFiniteTypeLocallyConstantModule

/-! Stacks 0GJ6 with coefficients. The comparison on stalks of inverse images
identifies specialization on a chart with specialization on the base. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
universe u v w r
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

private theorem germ_square {A : Type v} [Category.{w} A] {E P X Y X' Y' : A}
    (i : X ≅ Y) (a : X ⟶ X') (b : Y ⟶ Y') (k : X' ⟶ Y')
    (t : E ⟶ P) (x : P ⟶ X) (x' : P ⟶ X') (y : E ⟶ Y) (y' : E ⟶ Y')
    (source : t ≫ x ≫ i.hom = y) (target : t ≫ x' ≫ k = y')
    (up : x ≫ a = x') (down : y ≫ b = y') :
    y ≫ i.inv ≫ a ≫ k = y ≫ b := by
  rw [down, ← source, ← target]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc x a k, up]

variable (B : BigEtaleSite.{u}) {S S' : B.Scheme} (g : S' ⟶ S) (s' : GeometricPoint S'.obj)
    (σ : GeometricSpecialization B S'.obj S'.property s')
    (h : strictHenselization B S'.obj S'.property s' ⟶
      strictHenselization B S.obj S.property (s'.map (B.inclusion.map g)))
    (hbase : h ≫ strictHenselizationToBase B S.obj S.property (s'.map (B.inclusion.map g)) =
      strictHenselizationToBase B S'.obj S'.property s' ≫ B.inclusion.map g)
    (hpoint : geometricPointToStrictHenselization B S'.obj S'.property s' ≫ h =
      geometricPointToStrictHenselization B S.obj S.property (s'.map (B.inclusion.map g)))

include hpoint in
/-- Stacks 0GJ6 for sheaves with coefficients in any category admitting the
small étale inverse image, products and colimits in the indicated sizes. -/
theorem specializationMapOnStalks_pullbackCoefficients
    (A : Type v) [Category.{w} A] [HasColimitsOfSize.{u,u} A] [HasProducts.{u} A]
    [((smallEtaleBaseChange B g).sheafPushforwardContinuous A
      (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B S'.obj S'.property)).IsRightAdjoint]
    (F : Sheaf (SmallEtale.topology B S.obj S.property) A) :
    specializationMapOnStalks σ (((smallEtaleBaseChange B g).sheafPullback A
        (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B S'.obj S'.property)).obj F).obj ≫
        (smallEtalePullbackSheafFiberIso B g σ.target A).hom.app F =
      (smallEtalePullbackSheafFiberIso B g s' A).hom.app F ≫
        specializationMapOnStalks (σ.map g h hbase) F.obj := by
  have := preservesPullbacks_bigEtaleSiteInclusion B
  let I := (smallEtalePullbackSheafFiberIso B g s' A).app F
  let K := (smallEtalePullbackSheafFiberIso B g σ.target A).app F
  let P := (((smallEtaleBaseChange B g).sheafPullback A
    (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B S'.obj S'.property)).obj F).obj
  change specializationMapOnStalks σ P ≫ K.hom = I.hom ≫ _
  apply (cancel_epi I.inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply colimit.hom_ext
  rintro ⟨@⟨V, v⟩⟩
  let hp := (IsPullback.of_hasPullback V.obj.hom g).map B.inclusion
  let u : (geometricPointFiber B S'.obj S'.property s').obj ((smallEtaleBaseChange B g).obj V) :=
    ⟨hp.lift v.val s'.hom v.property, hp.lift_snd _ _ _⟩
  let U := (geometricPointFiber B S'.obj S'.property s').elementsMk
    ((smallEtaleBaseChange B g).obj V) u
  let W := (geometricPointFiber B S.obj S.property (s'.map (B.inclusion.map g))).elementsMk V v
  have hu : u.val ≫ B.inclusion.map (pullback.fst V.obj.hom g) = v.val := hp.lift_fst _ _ _
  have hU : U.val.val ≫ (SmallEtale.toScheme B S'.obj S'.property).map (𝟙 U.obj) ≫
      B.inclusion.map (pullback.fst W.obj.obj.hom g) = W.val.val := by
    simpa only [CategoryTheory.Functor.map_id, Category.id_comp] using hu
  let Uσ := (NatTrans.mapElements (specializationFiberHom σ)).obj U
  let Wσ := (NatTrans.mapElements (specializationFiberHom (σ.map g h hbase))).obj W
  have hσ : Uσ.val.val ≫ (SmallEtale.toScheme B S'.obj S'.property).map (𝟙 Uσ.obj) ≫
      B.inclusion.map (pullback.fst Wσ.obj.obj.hom g) = Wσ.val.val := by
    change ((specializationFiberHom σ).app ((smallEtaleBaseChange B g).obj V) u).val ≫
      (SmallEtale.toScheme B S'.obj S'.property).map (𝟙 ((smallEtaleBaseChange B g).obj V)) ≫
        B.inclusion.map (pullback.fst V.obj.hom g) = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact AlgebraicGeometry.specializationFiberHom_baseChange_val g s' σ h hbase hpoint V v u hu
  exact germ_square I _ _ K.hom _ _ _ _ _
    (smallEtalePullbackSheafFiberIso_germ B g s' A F U W (𝟙 _) hU)
    (smallEtalePullbackSheafFiberIso_germ B g σ.target A F Uσ Wσ (𝟙 _) hσ)
    (ι_comp_specializationMapOnStalks σ P U)
    (ι_comp_specializationMapOnStalks (σ.map g h hbase) F.obj W)

attribute [local instance] Stacks.EtaleCohomology.moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (Λ : Type r) [CommRing Λ]
    (F : Sheaf (SmallEtale.topology B S.obj S.property) (ModuleCat.{max (u+1) r} Λ))

local notation "pullₘ" => ((smallEtaleBaseChange B g).sheafPullback _
    (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B S'.obj S'.property)).obj F

/-- Finite generation at the image point follows from the finite-type locally constant
inverse image at its geometric lift. -/
theorem isFG_stalk_of_locallyConstantPullback
    (hF : IsFiniteTypeLocallyConstantModuleSheaf.{u,u+1,r}
      (SmallEtale.topology B S'.obj S'.property) Λ (pullₘ)) :
    ModuleCat.isFG Λ (etaleStalk B S.obj S.property (s'.map (B.inclusion.map g)) F.obj) := by
  have fg := isFG_etaleStalk_of_isFiniteTypeLocallyConstantModuleSheaf
    B S'.obj S'.property Λ (pullₘ) hF s'
  rw [ModuleCat.isFG_iff] at fg ⊢
  have := fg
  exact Module.Finite.equiv (etaleStalkSmallEtalePullObjIso B g s' _ F).toLinearEquiv

include hpoint in
/-- A specialization with a geometric lift acts bijectively on the original module
stalks if the pullback sheaf on the source of the chart is finite-type locally constant. -/
theorem bijective_specialization_of_locallyConstantPullback
    (hF : IsFiniteTypeLocallyConstantModuleSheaf.{u,u+1,r}
      (SmallEtale.topology B S'.obj S'.property) Λ (pullₘ)) :
    Function.Bijective (specializationMapOnStalks (σ.map g h hbase) F.obj) := by
  let I := (smallEtalePullbackSheafFiberIso B g s' _).app F
  let K := (smallEtalePullbackSheafFiberIso B g σ.target _).app F
  let a := specializationMapOnStalks σ (pullₘ).obj
  let b := specializationMapOnStalks (σ.map g h hbase) F.obj
  have square : a ≫ K.hom = I.hom ≫ b :=
    specializationMapOnStalks_pullbackCoefficients B g s' σ h hbase hpoint _ F
  have : IsIso a := (ConcreteCategory.isIso_iff_bijective a).mpr
    (bijective_specializationMapOnStalks_of_isFiniteTypeLocallyConstantModuleSheaf
      B S'.obj S'.property Λ (pullₘ) hF s' σ)
  have eqn : b = I.inv ≫ a ≫ K.hom := by rw [square, Iso.inv_hom_id_assoc]
  change Function.Bijective b
  rw [eqn]
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

end DimensionGrowth.Deligne
