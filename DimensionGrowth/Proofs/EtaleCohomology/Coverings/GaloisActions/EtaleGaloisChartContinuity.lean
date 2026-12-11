/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGeometricSections
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant
/-! Evaluation of the finite Galois cohomology comparison at an étale
chart. The pullback of the coefficient sheaf to the chart agrees along
both paths around its base-change square. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K)) (U : X.Etale)
local notation "s" => (etaleGaloisCone K f).pt.hom
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K)))
local notation "Y" => (geometricFibreCone K f).pt
local notation "P" => (etaleBaseChange (s)).obj U
local notation "Z" => (geometricFibreCone K (U.hom ≫ f)).pt
local notation "q" => (etaleGaloisCone K (U.hom ≫ f)).pt.hom
/-- Forming the geometric fibre of an étale chart commutes with pulling it back to the geometric base. -/
def geometricModelChartIso : (P).left ≅ Z :=
  pullbackSymmetry U.hom (s) ≪≫ pullbackLeftPullbackSndIso (g) f U.hom

def geometricModelChart : (Y).Etale :=
  Scheme.Etale.mk ((geometricModelChartIso K f U).inv ≫ (P).hom)

def geometricModelChartToBaseChange : geometricModelChart K f U ≅ P :=
  MorphismProperty.Over.isoMk (geometricModelChartIso K f U).symm rfl

theorem geometricModelChart_square : (geometricModelChart K f U).hom ≫ (s) = (q) ≫ U.hom := by
  let e := geometricModelChartIso K f U
  apply (cancel_epi e.hom).mp
  change e.hom ≫ (e.inv ≫ pullback.snd U.hom (s)) ≫ (s) = e.hom ≫ (q) ≫ U.hom
  rw [← Category.assoc, Iso.hom_inv_id_assoc]
  have ep : e.hom ≫ (q) = pullback.fst U.hom (s) := by
    change ((pullbackSymmetry U.hom (s)).hom ≫ (pullbackLeftPullbackSndIso (g) f U.hom).hom) ≫ pullback.snd (g) (U.hom ≫ f) = _
    rw [Category.assoc,pullbackLeftPullbackSndIso_hom_snd]
    exact pullbackSymmetry_hom_comp_snd U.hom (s)
  rw [← Category.assoc, ep]
  exact pullback.condition.symm

variable {R : Type} [CommRing R] [CompactSpace U.left]
local notation "M" => ModuleCat.{0} R
/-- For a quasi-compact étale chart, the cohomology diagram over all finite Galois extensions
computes the degree-zero derived sections at the base-changed chart on the geometric site. -/
def finiteGaloisGeometricChartH0 (F : Sheaf X.smallEtaleTopology M) :
    colimit (finiteGaloisCohomologyDiagram K (U.hom ≫ f) ((arithmeticPullback U.hom M).obj F) 0) ≅
      (((sheafSections (Y).smallEtaleTopology M).obj (op (P))).rightDerived 0).obj ((arithmeticPullback (s) M).obj F) := by
  let C := geometricModelChart K f U
  let b := geometricModelChartToBaseChange K f U
  let sec := (sheafSections C.left.smallEtaleTopology M).obj (op (baseObject C.left))
  let sq := arithmeticPullbackSquare M (s) U.hom C.hom (q) (geometricModelChart_square K f U)
  let co := EtaleSlice.etaleObjectCohomology C ((arithmeticPullback (s) M).obj F) 0
  let ch := ((sheafSections (Y).smallEtaleTopology M).mapIso b.op).symm
  have : CompactSpace ((𝟭 Scheme.{0}).obj U.left) := inferInstanceAs (CompactSpace U.left)
  let chD : _ ≅ _ := {
    hom := ch.hom.rightDerived 0
    inv := ch.inv.rightDerived 0
    hom_inv_id := by rw [← NatTrans.rightDerived_comp, ch.hom_inv_id, NatTrans.rightDerived_id]
    inv_hom_id := by rw [← NatTrans.rightDerived_comp, ch.inv_hom_id, NatTrans.rightDerived_id] }
  exact finiteGaloisGeometricH0 K (U.hom ≫ f) _ ≪≫
    (sec.rightDerived 0).mapIso (sq.app F).symm ≪≫ co.symm ≪≫
    chD.app _

end DimensionGrowth.EtaleField
