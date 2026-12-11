/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupCompactFunctionField
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveValuationCenter
public import TauCeti.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-! The fibre of a proper dominant morphism at a DVR point, when the
stalks in the fibre are DVRs, coincides with the extensions of its place. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
namespace DimensionGrowth.Fourier
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
variable (f : X ⟶ Y) [IsDominant f]

/-- The normalized valuation ring of the function field at a DVR point. -/
abbrev stalkFunctionValuation (X : Scheme.{0}) [IsIntegral X] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] : ValuationSubring X.functionField :=
  ((IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)).valuation X.functionField).valuationSubring

private abbrev stalkEquiv (X : Scheme.{0}) [IsIntegral X] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    X.presheaf.stalk x ≃+* stalkFunctionValuation X x :=
  IsDiscreteValuationRing.equivValuationSubring

/-- The place of an actual upstairs point restricts to the place of its image. -/
theorem stalkFunctionValuation_comap (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)]
    [IsDiscreteValuationRing (Y.presheaf.stalk (f x))] :
    (stalkFunctionValuation X x).comap f.functionFieldMap.hom = stalkFunctionValuation Y (f x) := by
  let e := stalkEquiv Y (f x)
  let e' := stalkEquiv X x
  have : IsLocalHom e'.toRingHom := isLocalHom_of_leftInverse e'.symm.toRingHom e'.left_inv
  let i := (f.stalkMap x).hom.comp e.symm.toRingHom
  have : IsLocalHom e.symm.toRingHom := isLocalHom_of_leftInverse e.toRingHom e.right_inv
  have : IsLocalHom i := RingHom.isLocalHom_comp _ _
  apply ValuationSubring.comap_eq_of_map_maximalIdeal_le i (algebraMap (X.presheaf.stalk x) X.functionField)
    (map_maximalIdeal_le i) (fun a ↦ (e' a).property)
  · intro a ha
    exact ValuationSubring.coe_mem_nonunits_iff.mpr (map_nonunit e'.toRingHom a ha)
  · intro v
    simpa only [i,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom] using
      (show f.functionFieldMap.hom v.val = algebraMap (X.presheaf.stalk x) _
        (f.stalkMap x (e.symm v)) from
          (congrArg f.functionFieldMap.hom (congrArg Subtype.val (e.apply_symm_apply v)).symm).trans
            (f.functionFieldMap_algebraMap_stalk x _))

private theorem centerLift {W : ValuationSubring X.functionField} (l : Spec (.of W) ⟶ X)
    (fac : Spec.map (CommRingCat.ofHom (algebraMap W X.functionField)) ≫ l =
      X.fromSpecStalk (genericPoint X)) (a : X.presheaf.stalk (l (closedPoint W))) :
    algebraMap W X.functionField (Scheme.stalkClosedPointTo l a) =
      algebraMap (X.presheaf.stalk (l (closedPoint W))) X.functionField a := by
  let x := l (closedPoint W)
  have hg : Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫ X.fromSpecStalk x =
      X.fromSpecStalk (genericPoint X) := X.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)
  have eq : Spec.map (Scheme.stalkClosedPointTo l ≫ CommRingCat.ofHom (algebraMap W X.functionField)) =
      Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) := by
    rw [← cancel_mono (X.fromSpecStalk x),Spec.map_comp,Category.assoc,Scheme.Spec_stalkClosedPointTo_fromSpecStalk,fac,hg]
  exact ConcreteCategory.congr_hom (Spec.map_injective eq) a

variable (y : Y) [IsDiscreteValuationRing (Y.presheaf.stalk y)]
variable (regular : ∀ x : X, f x = y → IsDiscreteValuationRing (X.presheaf.stalk x))

/-- Every extension of the downstairs place is the ring of the ordinary stalk
at a point in the specified fibre. -/
theorem exists_stalkFunctionValuation_of_comap [IsProper f]
    (W : ValuationSubring X.functionField) (hW : W.comap f.functionFieldMap.hom = stalkFunctionValuation Y y) :
    ∃ x : X, ∃ hx : f x = y, letI := regular x hx; stalkFunctionValuation X x = W := by
  let O := stalkFunctionValuation Y y
  let e := stalkEquiv Y y
  let b := f.functionFieldMap.hom.restrict O W (fun _ h ↦ ValuationSubring.mem_comap.mp (hW.symm ▸ h))
  have : IsLocalHom b := ValuationSubring.isLocalHom_restrict W f.functionFieldMap.hom hW.symm
  have : IsLocalHom e.toRingHom := isLocalHom_of_leftInverse e.symm.toRingHom e.left_inv
  let a := b.comp e.toRingHom
  have : IsLocalHom a := RingHom.isLocalHom_comp _ _
  let l₀ := Spec.map (CommRingCat.ofHom a) ≫ Y.fromSpecStalk y
  let S : ValuativeCommSq f :=
   { R := W
     K := X.functionField
     i₁ := X.fromSpecStalk (genericPoint X)
     i₂ := l₀
     commSq := ⟨by
      rw [←f.SpecMap_functionFieldMap_fromSpecStalk]
      change _ = Spec.map _ ≫ Spec.map _ ≫ _
      rw [←Category.assoc,←Spec.map_comp]
      have r : CommRingCat.ofHom a ≫ CommRingCat.ofHom (algebraMap W X.functionField) =
          CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) Y.functionField) ≫ f.functionFieldMap := by
        exact CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
      rw [r,Spec.map_comp,Category.assoc]
      exact congrArg (Spec.map f.functionFieldMap ≫ ·) (Y.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec Y).specializes trivial)).symm⟩ }
  have criterion := (IsProper.eq_valuativeCriterion.le _ _ f (inferInstanceAs (IsProper f))).1.1.1 S
  obtain ⟨l,h₁,h₂⟩ := criterion.some.default
  let x := l (closedPoint W)
  have hx : f x = y := by
    change (l ≫ f) (closedPoint W) = y
    rw [h₂]
    change Y.fromSpecStalk y (Spec.map (CommRingCat.ofHom a) (closedPoint W)) = y
    rw [Spec_closedPoint,Scheme.fromSpecStalk_closedPoint]
  refine ⟨x,hx,?_⟩
  let := regular x hx
  let v := stalkEquiv X x
  let c := (Scheme.stalkClosedPointTo l).hom
  have hc := valuationRing_bijective_of_commonField c (centerLift l h₁)
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha⟩ := v.surjective ⟨z,hz⟩
    have h := (centerLift l h₁ a).trans (congrArg Subtype.val ha)
    change (c a).val = z at h
    rw [←h]
    exact (c a).property
  · intro hz
    obtain ⟨a,ha⟩ := hc.2 ⟨z,hz⟩
    have h := (centerLift l h₁ a).symm.trans (congrArg Subtype.val ha)
    change (v a).val = z at h
    rw [←h]
    exact (v a).property

/-- A valuation ring in the common field determines at most one DVR point
on the separated curve. -/
theorem eq_of_stalkFunctionValuation [X.IsSeparated] (x z : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)] [IsDiscreteValuationRing (X.presheaf.stalk z)]
    (h : stalkFunctionValuation X x = stalkFunctionValuation X z) : x = z := by
  let ex := stalkEquiv X x
  let ez := stalkEquiv X z
  let c := RingEquiv.subringCongr (congrArg ValuationSubring.toSubring h)
  let e := (ex.trans c).trans ez.symm
  have : IsLocalHom e.toRingHom := isLocalHom_of_leftInverse e.symm.toRingHom e.left_inv
  have fac : Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk z) X.functionField)) ≫
      X.fromSpecStalk z = X.fromSpecStalk (genericPoint X) :=
    X.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)
  have hx := valuationLift_eq_of_compatibleStalk (X.presheaf.stalk z) (X.fromSpecStalk z) fac x e.toRingHom
    (fun a ↦ congrArg Subtype.val (ez.apply_symm_apply (c (ex a))))
  exact hx.trans (Scheme.fromSpecStalk_closedPoint (X := X) (x := z))

/-- Geometric points of the specified fibre are exactly the extensions of its
valuation ring. The forward map returns the normalized ordinary stalk. -/
@[expose] def properFibreValuationsEquiv [X.IsSeparated] [IsProper f] :
    {x : X // f x = y} ≃ {W : ValuationSubring X.functionField // W.comap f.functionFieldMap.hom =
      stalkFunctionValuation Y y} := by
  let v (x : {x : X // f x = y}) : ValuationSubring X.functionField :=
    let := regular x.val x.property; stalkFunctionValuation X x.val
  have hv (x : {x : X // f x = y}) : (v x).comap f.functionFieldMap.hom = stalkFunctionValuation Y y := by
    obtain ⟨x,hx⟩ := x
    subst y
    let := regular x rfl
    exact stalkFunctionValuation_comap f x
  apply Equiv.ofBijective (fun x ↦ ⟨v x,hv x⟩)
  constructor
  · intro x z eq
    let := regular x.val x.property
    let := regular z.val z.property
    exact Subtype.ext (eq_of_stalkFunctionValuation x.val z.val (congrArg Subtype.val eq))
  · rintro ⟨W,h⟩
    obtain ⟨x,hx,hv⟩ := exists_stalkFunctionValuation_of_comap f y regular W h
    exact ⟨⟨x,hx⟩,Subtype.ext hv⟩

theorem properFibreValuationsEquiv_apply [X.IsSeparated] [IsProper f] (x : {x : X // f x = y}) :
    let := regular x.val x.property
    (properFibreValuationsEquiv f y regular x).val = stalkFunctionValuation X x.val := rfl

end DimensionGrowth.Fourier
