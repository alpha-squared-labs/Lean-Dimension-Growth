/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisSectionContinuity

/-! Naturality of finite Galois descent for sections and its use in
SGA 7 I, Exp. I, 4.2(ii)(c). The geometric stalk of a higher direct image
is the derived functor of first pulling back and then taking sections,
with the resolution taken on the original scheme. At degree zero this
identifies the finite-stage cohomology diagram with geometric cohomology. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Λ : Type} [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
section Natural
variable {X Y : Scheme.{0}} (s : Y ⟶ X) {F G : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ)}
  (h : F ⟶ G) {U : X.Etale} {V : Y.Etale} (k : V ⟶ (etaleBaseChange s).obj U)
theorem chartSection_natural : h.hom.app (op U) ≫ chartSection s G k =
    chartSection s F k ≫ ((arithmeticPullback s M).map h).hom.app (op V) := by
  let pb := arithmeticPullback s M
  let η := ((etaleBaseChange s).sheafAdjunctionContinuous M X.smallEtaleTopology Y.smallEtaleTopology).unit
  have hn : h.hom.app (op U) ≫ (η.app G).hom.app (op U) =
      (η.app F).hom.app (op U) ≫ (pb.map h).hom.app (op ((etaleBaseChange s).obj U)) :=
    congrArg (fun f ↦ f.hom.app (op U)) (η.naturality h)
  have hk := (pb.map h).hom.naturality k.op
  change h.hom.app _ ≫ (η.app G).hom.app _ ≫ (pb.obj G).obj.map k.op =
    ((η.app F).hom.app _ ≫ (pb.obj F).obj.map k.op) ≫ (pb.map h).hom.app _
  rw [← Category.assoc,hn,Category.assoc,Category.assoc,hk]
end Natural
variable (K : Type) [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
local notation "Φ" => Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K))))
local notation "L" => (orderedGalois K ⋙ (pointedGalois K).ι).op
local notation "D" => etaleGaloisTower K f
local notation "S" => (etaleGaloisCone K f).pt.hom
local notation "Y" => (geometricFibreCone K f).pt
local notation "V" => baseObject (Y)
local notation "π" => EtaleBaseChange.push f Λ
local notation "Θ" => arithmeticPullback (S) M ⋙ (sheafSections (Y).smallEtaleTopology M).obj (op (V))
variable (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ))
def orderedPushStalk : colimit ((D).op ⋙ F.obj) ≅ (Φ).sheafFiber.obj ((π).obj F) := by
  let P := (Functor.Elements.π (Φ).fiber).op ⋙ ((π).obj F).obj
  exact Functor.Final.colimitIso (L) P

def stagePushGerm (i : (FiniteGaloisIntermediateField K (SeparableClosure K))ᵒᵖ) :
    F.obj.obj (op ((D).obj i)) ⟶ (Φ).sheafFiber.obj ((π).obj F) :=
  (Φ).toPresheafFiber (galoisObject K i.unop) (galoisPoint K i.unop) ((π).obj F).obj

theorem orderedPushStalk_ι (i : (FiniteGaloisIntermediateField K (SeparableClosure K))ᵒᵖ) :
    colimit.ι ((D).op ⋙ F.obj) (op i) ≫ (orderedPushStalk K f F).hom = stagePushGerm K f F i := by
  let P := (Functor.Elements.π (Φ).fiber).op ⋙ ((π).obj F).obj
  exact Functor.Final.ι_colimitIso_hom (L) P (op i)

def pushStalkToSections : (Φ).sheafFiber.obj ((π).obj F) ⟶ (Θ).obj F :=
  (orderedPushStalk K f F).inv ≫ finiteGaloisSectionsComparison K f F

theorem stagePushGerm_sections (i : (FiniteGaloisIntermediateField K (SeparableClosure K))ᵒᵖ) :
    stagePushGerm K f F i ≫ pushStalkToSections K f F = chartSection (S) F (terminalStageChart K f i) := by
  rw [← orderedPushStalk_ι,Category.assoc,pushStalkToSections,Iso.hom_inv_id_assoc,finiteGaloisSectionsComparison_ι]

variable {F} {G : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ)} (h : F ⟶ G)
theorem pushStalkToSections_natural :
    (Φ).sheafFiber.map ((π).map h) ≫ pushStalkToSections K f G =
      pushStalkToSections K f F ≫ (Θ).map h := by
  apply (cancel_epi (orderedPushStalk K f F).hom).mp
  apply colimit.hom_ext
  intro i
  simp only [← Category.assoc]
  rw [orderedPushStalk_ι]
  have nat : stagePushGerm K f F i.unop ≫ (Φ).sheafFiber.map ((π).map h) =
      h.hom.app _ ≫ stagePushGerm K f G i.unop :=
    (Φ).toPresheafFiber_naturality ((π).map h).hom (galoisObject K i.unop.unop) (galoisPoint K i.unop.unop)
  rw [nat,Category.assoc,stagePushGerm_sections,stagePushGerm_sections]
  exact chartSection_natural _ h _

variable [CompactSpace X]
def geometricSectionsNat : (π) ⋙ (Φ).sheafFiber ≅ (Θ) := by
  let cmp (F : Sheaf X.smallEtaleTopology M) :=
    (orderedPushStalk K f F).symm ≪≫ finiteGaloisSheafSections K f F
  exact NatIso.ofComponents cmp (fun h ↦ pushStalkToSections_natural K f h)

/-- Here the composite functor is derived on the original scheme. -/
def derivedGeometricSections (q : ℕ) :
    (π).rightDerived q ⋙ (Φ).sheafFiber ≅ (Θ).rightDerived q := by
  have : ((Φ).sheafFiber (A := M)).Additive := (Φ).sheafFiber.additive_of_preserves_binary_products
  exact EtaleBaseChange.exactPostcomp (π) (Φ).sheafFiber (Θ) (geometricSectionsNat K f) q
/-- The degree-zero cohomology diagram used in SGA 7 I computes the
actual zeroth derived sections of the geometric inverse image. -/
def finiteGaloisGeometricH0 (P : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ)) :
    colimit (finiteGaloisCohomologyDiagram K f P 0) ≅
      (((sheafSections (Y).smallEtaleTopology M).obj (op (V))).rightDerived 0).obj
        ((arithmeticPullback (S) M).obj P) := by
  let sec := (sheafSections (Y).smallEtaleTopology M).obj (op (V))
  have : PreservesFiniteLimits sec := inferInstanceAs (PreservesFiniteLimits
    (sheafToPresheaf (Y).smallEtaleTopology M ⋙ (evaluation _ M).obj (op (V))))
  exact (finiteGaloisCohomologyColimit K f P 0).symm ≪≫
    (Φ).sheafFiber.mapIso ((π).rightDerivedZeroIsoSelf.app P) ≪≫
    (geometricSectionsNat K f).app P ≪≫
    (sec.rightDerivedZeroIsoSelf.app ((arithmeticPullback (S) M).obj P)).symm
end DimensionGrowth.EtaleField
