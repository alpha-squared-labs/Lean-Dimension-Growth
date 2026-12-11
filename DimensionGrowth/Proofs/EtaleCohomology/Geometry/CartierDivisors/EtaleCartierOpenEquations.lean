/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierCycleCoordinates

/-! Restriction to an open chart carries the germ of a rational Cartier
equation to the germ of the same equation on that chart. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ U)
local notation "Ab" => AddCommGrpCat.{0}
local notation "Φ" => Scheme.pointSmallEtale p
local notation "Ψ" => Scheme.pointSmallEtale (p ≫ j)
local notation "B" => etaleBaseChange j
local notation "res" => (openSite j).sheafPushforwardContinuous Ab U.smallEtaleTopology X.smallEtaleTopology

/-- Restriction of the germ of a terminal section to an open neighbourhood. -/
theorem cartierOpenRestriction_baseGerm (F : Sheaf X.smallEtaleTopology Ab)
    (s : F.obj.obj (op (baseObject X))) :
    (Φ).sheafFiber.map ((arithmeticPullbackOpenRestriction Ab j).hom.app F)
      ((arithmeticPullbackStalk j Ab p).inv.app F
        ((Ψ).toPresheafFiber (baseObject X) (Over.homMk (p ≫ j) (Category.comp_id _)) F.obj s)) =
      (Φ).toPresheafFiber (baseObject U) (Over.homMk p (Category.comp_id _)) ((res).obj F).obj
        (F.obj.map (toBase ((openSite j).obj (baseObject U))).op s) := by
  let V := baseObject X
  let b : (Ψ).fiber.obj V := Over.homMk (p ≫ j) (Category.comp_id _)
  let e : (B) ⋙ (Φ).fiber ≅ (Ψ).fiber :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (MorphismProperty.Over.pullbackCompForgetIso (P := @Etale) (Q := ⊤) j) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (Scheme.Etale.forget X)
        ((Over.mapPullbackAdj j).compCoyonedaIso.app (op (Over.mk p))).symm
  let y := e.inv.app V b
  let W := (B).obj V
  let a := (arithmeticPullbackOpenRestriction Ab j).hom.app F
  let adj := (B).sheafAdjunctionContinuous Ab X.smallEtaleTopology U.smallEtaleTopology
  have germ := ConcreteCategory.congr_hom
    ((Φ).toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app (B) e Ab F V b) s
  let adj₀ : openSite j ⊣ (B) := MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ j inferInstance trivial
  have unit : (adj.unit.app F).hom.app (op V) ≫ a.hom.app (op W) =
      F.obj.map (toBase ((openSite j).obj W)).op := by
    have h := congrArg (fun m : F ⟶ _ ↦ m.hom.app (op V))
      (adj₀.unit_sheafPullbackIso_hom_app Ab U.smallEtaleTopology X.smallEtaleTopology F)
    change _ = F.obj.map (adj₀.counit.app V).op at h
    exact h.trans (congrArg (fun g : (openSite j).obj W ⟶ baseObject X ↦ F.obj.map g.op) (eq_toBase (adj₀.counit.app V)))
  let u := toBase W
  have mapu : (Φ).fiber.map u y = Over.homMk p (Category.comp_id _) := Over.OverMorphism.ext (Over.w y)
  have comp : (openSite j).map u ≫ toBase ((openSite j).obj (baseObject U)) =
      toBase ((openSite j).obj W) := eq_toBase _
  change (Φ).presheafFiber.map a.hom ((arithmeticPullbackStalk j Ab p).inv.app F
    ((Ψ).toPresheafFiber V b F.obj s)) = _
  change (arithmeticPullbackStalk j Ab p).inv.app F ((Ψ).toPresheafFiber V b F.obj s) =
    (Φ).toPresheafFiber W y ((arithmeticPullback j Ab).obj F).obj ((adj.unit.app F).hom.app (op V) s) at germ
  rw [germ, (Φ).toPresheafFiber_naturality_apply]
  have value : a.hom.app (op W) ((adj.unit.app F).hom.app (op V) s) =
      F.obj.map (toBase ((openSite j).obj W)).op s := ConcreteCategory.congr_hom unit s
  rw [value, ← comp, op_comp, F.obj.map_comp_apply]
  exact ((Φ).toPresheafFiber_w_apply u y ((res).obj F).obj _).trans
    (congrArg (fun z ↦ (Φ).toPresheafFiber (baseObject U) z ((res).obj F).obj _) mapu)

variable [IsIntegral U] [IsIntegral X]
local notation "DX" => etaleCartierSequence X
local notation "DU" => etaleCartierSequence U

/-- The cokernel isomorphism on an open sends a rational representative through
the pullback square of the generic points. -/
theorem cartierOpenIso_π :
    (res).map (DX).g ≫ (etaleCartier_openIso j).hom =
      (cartierOpenGenericUnitsIso j).hom ≫ (DU).g := by
  dsimp only [etaleCartier_openIso, Iso.trans_hom, cokernel.mapIso_hom]
  change (res).map (cokernel.π _) ≫ _ ≫ _ = _ ≫ cokernel.π _
  simp

/-- Open charts preserve the ordinary normalized local order. -/
theorem cartierLocalOrder_open (x : U)
    [IsDiscreteValuationRing (X.presheaf.stalk (j x))]
    [IsDiscreteValuationRing (U.presheaf.stalk x)] (a : Additive X.functionFieldˣ) :
    cartierLocalOrder (U.presheaf.stalk x) U.functionField
      ((Units.map j.functionFieldMap.hom.toMonoidHom).toAdditive a) =
      cartierLocalOrder (X.presheaf.stalk (j x)) X.functionField a := by
  let := (j.stalkMap x).hom.toAlgebra
  apply cartierLocalOrder_map _ _ j.functionFieldMap.hom (j.functionFieldMap_algebraMap_stalk x)
  exact IsLocalRing.map_maximalIdeal_of_surjective (j.stalkMap x).hom
    (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv.surjective

set_option maxHeartbeats 800000 in
/-- The cartesian identification on the generic spectra restricts the very
same rational function along the open immersion. -/
theorem cartierOpenGenericUnits_rational (W : U.Etale) (a : Additive X.functionFieldˣ) :
    (cartierOpenGenericUnitsIso j).hom.hom.app (op W) (rationalEtaleUnitAt X ((openSite j).obj W) a) =
      rationalEtaleUnitAt U W ((Units.map j.functionFieldMap.hom.toMonoidHom).toAdditive a) := by
  let pb := (IsPullback.of_hasPullback W.hom (genericInclusion U)).paste_vert (cartierGenericOpenSquare j)
  let η := Spec.map j.functionFieldMap
  have geom : pb.isoPullback.hom ≫ pullback.snd (W.hom ≫ j) (genericInclusion X) =
      pullback.snd W.hom (genericInclusion U) ≫ η := pb.isoPullback_hom_snd
  have comp := (regularUnitMap_comp pb.isoPullback.hom (pullback.snd (W.hom ≫ j) (genericInclusion X))).symm.trans
    ((congrArg regularUnitMap geom).trans (regularUnitMap_comp (pullback.snd W.hom (genericInclusion U)) η))
  let u := (Units.map (Scheme.ΓSpecIso X.functionField).inv.hom.toMonoidHom).toAdditive a
  have field : regularUnitMap η u =
      (Units.map (Scheme.ΓSpecIso U.functionField).inv.hom.toMonoidHom).toAdditive
        ((Units.map j.functionFieldMap.hom.toMonoidHom).toAdditive a) := by
    apply Units.ext
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality j.functionFieldMap).symm a.toMul.val
  change regularUnitMap pb.isoPullback.hom (regularUnitMap (pullback.snd (W.hom ≫ j) (genericInclusion X)) u) =
    regularUnitMap (pullback.snd W.hom (genericInclusion U)) _
  exact (ConcreteCategory.congr_hom comp u).trans
    (congrArg (regularUnitMap (pullback.snd W.hom (genericInclusion U))) field)

local notation "rx" q:arg a:arg => (Scheme.pointSmallEtale q).toPresheafFiber (baseObject _)
  (Over.homMk q (Category.comp_id _)) (etaleCartierSequence _).X₂.obj (rationalEtaleUnitSection _ a)

/-- The chart isomorphism on Cartier stalks carries the germ of a principal
divisor to the principal germ of the restriction of its rational function. -/
theorem etaleCartier_openStalkIso_principal (a : Additive X.functionFieldˣ) :
    (etaleCartier_openStalkIso j p).hom ((Ψ).sheafFiber.map (DX).g (rx (p ≫ j) a)) =
      (Φ).sheafFiber.map (DU).g (rx p ((Units.map j.functionFieldMap.hom.toMonoidHom).toAdditive a)) := by
  let T := arithmeticPullbackStalk j Ab p
  let R := arithmeticPullbackOpenRestriction Ab j
  let H := (Φ).sheafFiber (A := Ab)
  have nat : (Ψ).sheafFiber.map (DX).g ≫ T.inv.app (DX).X₃ ≫ H.map (R.hom.app (DX).X₃) ≫
      H.map (etaleCartier_openIso j).hom =
      T.inv.app (DX).X₂ ≫ H.map (R.hom.app (DX).X₂) ≫ H.map (cartierOpenGenericUnitsIso j).hom ≫
        H.map (DU).g := by
    rw [← Category.assoc, ← Category.assoc, T.inv.naturality]
    change (_ ≫ H.map ((arithmeticPullback j Ab).map (DX).g)) ≫ _ ≫ _ = _
    simp only [Category.assoc]
    rw [← H.map_comp_assoc, R.hom.naturality, H.map_comp, Category.assoc,
      ← H.map_comp, cartierOpenIso_π, H.map_comp]
  have hn := ConcreteCategory.congr_hom nat (rx (p ≫ j) a)
  have expand : (etaleCartier_openStalkIso j p).hom = T.inv.app (DX).X₃ ≫ H.map (R.hom.app (DX).X₃) ≫
      H.map (etaleCartier_openIso j).hom := by
    change _ ≫ H.map (_ ≫ _) = _
    rw [H.map_comp]
    rfl
  rw [expand]
  change (T.inv.app (DX).X₃ ≫ H.map (R.hom.app (DX).X₃) ≫ H.map (etaleCartier_openIso j).hom)
    ((Ψ).sheafFiber.map (DX).g (rx (p ≫ j) a)) =
    H.map (DU).g (H.map (cartierOpenGenericUnitsIso j).hom
      (H.map (R.hom.app (DX).X₂) (T.inv.app (DX).X₂ (rx (p ≫ j) a)))) at hn
  rw [hn, cartierOpenRestriction_baseGerm]
  apply congrArg (H.map (DU).g)
  let V := baseObject U
  let b : (Φ).fiber.obj V := Over.homMk p (Category.comp_id _)
  let h := toBase ((openSite j).obj V)
  let m := (cartierOpenGenericUnitsIso j).hom
  have germ := (Φ).toPresheafFiber_naturality_apply m.hom V b
    ((DX).X₂.obj.map h.op (rationalEtaleUnitSection X a))
  refine germ.trans (congrArg ((Φ).toPresheafFiber V b (DU).X₂.obj) ?_)
  change m.hom.app (op V) ((DX).X₂.obj.map h.op (rationalEtaleUnitAt X (baseObject X) a)) = _
  rw [rationalEtaleUnitAt_restrict]
  exact cartierOpenGenericUnits_rational j V a

end DimensionGrowth.EtaleCompactSections
