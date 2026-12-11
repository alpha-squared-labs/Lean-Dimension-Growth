/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierGeometricOrder
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenCartesianBaseChange
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactBoundaryPullback

/-! The divisor sheaf and its geometric stalks are unchanged on passing
to an open neighbourhood in an integral scheme. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {U C : Scheme.{0}} [IsIntegral U] [IsIntegral C]
  (j : U ⟶ C) [IsOpenImmersion j]
local notation "Ab" => AddCommGrpCat.{0}
local notation "res" => (openSite j).sheafPushforwardContinuous Ab U.smallEtaleTopology C.smallEtaleTopology
local notation "iη" => Spec.map j.functionFieldMap
local notation "uη" => genericInclusion U
local notation "cη" => genericInclusion C
local notation "G" X:arg => (etaleCartierSequence X).X₂

/-- The function field of a nonempty open gives the cartesian restriction
of the generic point of the ambient integral scheme. -/
theorem cartierGenericOpenSquare : IsPullback (uη) (iη) j (cη) :=
  IsPullback.of_vert_isIso_mono ⟨j.SpecMap_functionFieldMap_fromSpecStalk.symm⟩

def cartierOpenGenericUnitsIso : (res).obj (G C) ≅ G U :=
  ObjectProperty.isoMk _ (Functor.isoWhiskerRight (NatIso.op (openCartesianSiteIso
    (cartierGenericOpenSquare j))) (etaleUnits (Spec C.functionField)).obj)

theorem cartierOpenUnits_square :
    (res).map (etaleUnitsRestriction (cη)) ≫ (cartierOpenGenericUnitsIso j).hom =
      (etaleUnitsRestriction (uη)) := by
  apply (sheafToPresheaf U.smallEtaleTopology Ab).map_injective
  ext W : 2
  let p := (IsPullback.of_hasPullback W.unop.hom (uη)).paste_vert (cartierGenericOpenSquare j)
  change regularUnitMap (pullback.fst (W.unop.hom ≫ j) (cη)) ≫ regularUnitMap p.isoPullback.hom =
    regularUnitMap (pullback.fst W.unop.hom (uη))
  rw [← regularUnitMap_comp,p.isoPullback_hom_fst]

/-- Restriction to the open identifies the actual étale Cartier divisor sheaves. -/
def etaleCartier_openIso : (res).obj (etaleCartierSequence C).X₃ ≅ (etaleCartierSequence U).X₃ := by
  have : PreservesFiniteColimits (res) :=
    preservesFiniteColimits_of_natIso (arithmeticPullbackOpenRestriction Ab j)
  refine PreservesCokernel.iso (res) (etaleUnitsRestriction (cη)) ≪≫
    cokernel.mapIso _ (etaleUnitsRestriction (uη)) (Iso.refl _) (cartierOpenGenericUnitsIso j) ?_
  exact (cartierOpenUnits_square j).trans (Category.id_comp _).symm

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ U)
local notation "Φ" => Scheme.pointSmallEtale p
local notation "Ψ" => Scheme.pointSmallEtale (p ≫ j)

/-- The étale Cartier stalk computed on any open chart agrees with the
Cartier stalk on the entire integral scheme. -/
def etaleCartier_openStalkIso :
    ((Ψ).sheafFiber (A := Ab)).obj (etaleCartierSequence C).X₃ ≅
      ((Φ).sheafFiber (A := Ab)).obj (etaleCartierSequence U).X₃ :=
  ((arithmeticPullbackStalk j Ab p).app _).symm ≪≫
    ((Φ).sheafFiber (A := Ab)).mapIso ((arithmeticPullbackOpenRestriction Ab j).app _ ≪≫ etaleCartier_openIso j)

/-- The sheaf of rings on the small étale site whose stalk was used in the
Cartier order calculation. -/
def cartierStructureSheaf (X : Scheme.{0}) : Sheaf X.smallEtaleTopology CommRingCat.{0} := by
  have := smallEtaleUnitsContinuous X
  exact ((Scheme.Etale.forget X).sheafPushforwardContinuous CommRingCat.{0}
    X.smallEtaleTopology (Scheme.fpqcTopology.over X)).obj (Scheme.bigStructureSheaf X)

/-- The local rings of germs computed on an open chart and on the entire
scheme coincide as rings. -/
def etaleCartier_openRingGermIso :
    etaleCartierRingGerm (p ≫ j) ≅ etaleCartierRingGerm p := by
  let A := CommRingCat.{0}
  let E := Functor.isoWhiskerRight (arithmeticPullbackOpenRestriction A j).symm
      ((Φ).sheafFiber (A := A)) ≪≫ arithmeticPullbackStalk j A p
  exact (E.app (cartierStructureSheaf C)).symm

/-- A chart containing the point suffices for an integral Cartier order on
an arbitrary integral scheme, even if the entire scheme is not affine. -/
def etaleCartierOpenStalkOrder [IsAffine U] [IsDomain (etaleCartierRingGerm p)]
    [IsDiscreteValuationRing (etaleCartierRingGerm p)] (hp : p default ≠ genericPoint U) :
    ((Ψ).sheafFiber (A := Ab)).obj (etaleCartierSequence C).X₃ ≃+ ℤ :=
  (etaleCartier_openStalkIso j p).addCommGroupIsoToAddEquiv.trans (etaleCartierAffineNonGenericStalkOrder p hp)

/-- On an arbitrary integral scheme the geometric local ring being a DVR
at a nongeneric point suffices for the integer order on its Cartier stalk. -/
def etaleCartierNonGenericStalkOrder (s : Spec (.of Ω) ⟶ C)
    [IsDomain (etaleCartierRingGerm s)] [IsDiscreteValuationRing (etaleCartierRingGerm s)]
    (hp : s default ≠ genericPoint C) :
    ((Scheme.pointSmallEtale s).sheafFiber (A := Ab)).obj (etaleCartierSequence C).X₃ ≃+ ℤ := by
  let V := C.affineCover.X (C.affineCover.idx (s default))
  let i : V ⟶ C := C.affineCover.f (C.affineCover.idx (s default))
  have hi : s default ∈ Set.range i := C.affineCover.covers (s default)
  let q := liftPointToOpen i s hi
  have fac : q ≫ i = s := liftPointToOpen_fac i s hi
  have : Nonempty V := ⟨q default⟩
  have : IsIntegral V := isIntegral_of_isOpenImmersion i
  let e : etaleCartierRingGerm s ≅ etaleCartierRingGerm q :=
    eqToIso (congrArg etaleCartierRingGerm fac.symm) ≪≫ etaleCartier_openRingGermIso i q
  have : IsDomain (etaleCartierRingGerm q) := e.commRingCatIsoToRingEquiv.isDomain_iff.mp inferInstance
  have : IsDiscreteValuationRing (etaleCartierRingGerm q) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.commRingCatIsoToRingEquiv
  have nq : q default ≠ genericPoint V := by
    intro h
    apply hp
    rw [← fac,Scheme.Hom.comp_apply,h,genericPoint_eq_of_isOpenImmersion]
  let E := eqToIso (congrArg (fun t : Spec (.of Ω) ⟶ C ↦ ((Scheme.pointSmallEtale t).sheafFiber
    (A := Ab)).obj (etaleCartierSequence C).X₃) fac.symm)
  exact E.addCommGroupIsoToAddEquiv.trans (etaleCartierOpenStalkOrder i q nq)

end DimensionGrowth.EtaleCompactSections
