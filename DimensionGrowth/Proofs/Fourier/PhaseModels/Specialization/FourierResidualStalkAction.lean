/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSourceAction
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveResidualSheaf
import all DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierTwoPrimaryMonodromy
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GeometricPointFiberUnconditional
import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalkGalois
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PointHomFiberComp

/-! Compare the action on the actual module stalk with the generic
action on the finite étale cover representing its underlying set. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option quotPrecheck false

private theorem inclusion_stalkMap (B : BigEtaleSite.{0}) (U : Scheme.{0}) (hU : B.Contains U)
    (x : GeometricPoint U) (a : GeometricPoint.Hom x x) (P : U.Etaleᵒᵖ ⥤ Type 1) :
    let charts := (neighborhoodInclusionPublic B U hU x).op
    let D := (Functor.Elements.π (Scheme.pointSmallEtale x.hom).fiber).op ⋙ P
    colimit.pre (charts ⋙ D) (neighborhoodFunctor B U hU a).op ≫
      (Functor.Final.colimitIso charts D).hom =
      (Functor.Final.colimitIso charts D).hom ≫ (smallEtalePointHom U a).presheafFiber.app P := by
  intro charts D
  apply colimit.hom_ext
  intro T
  rw [colimit.ι_pre_assoc, Functor.Final.ι_colimitIso_hom]
  change _ = colimit.ι (charts ⋙ D) T ≫ (Functor.Final.colimitIso charts D).hom ≫ _
  rw [Functor.Final.ι_colimitIso_hom_assoc]
  exact (AffineEtaleStalk.pointMap_germ (smallEtalePointHom U a) P (charts.obj T).unop.obj (charts.obj T).unop.val).symm

private theorem fibreComp_pointMap {U : Scheme.{0}} (x : GeometricPoint U) (a : GeometricPoint.Hom x x)
    {A B : Type*} [Category* A] [Category* B] [HasColimitsOfSize.{0,0} A] [HasColimitsOfSize.{0,0} B]
    (E : A ⥤ B) [PreservesFilteredColimitsOfSize.{0,0} E] (P : U.Etaleᵒᵖ ⥤ A) :
    let Φ := Scheme.pointSmallEtale x.hom
    let f := smallEtalePointHom U a
    (Φ.presheafFiberCompIso E).inv.app P ≫ f.presheafFiber.app (P ⋙ E) =
      E.map (f.presheafFiber.app P) ≫ (Φ.presheafFiberCompIso E).inv.app P := by
  intro Φ f
  exact (CommSq.horiz_inv (f := (Φ.presheafFiberCompIso E).app P)
    (i := (Φ.presheafFiberCompIso E).app P)
    ⟨(f.presheafFiber_app_comp_presheafFiberCompIso_hom_app E P).symm⟩).w

variable {S : Type} [Field S] [Finite S] [CharP S 2] {U : Scheme.{0}} [IrreducibleSpace U]
local notation "B₀" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "X₀" => (B₀).obj U (BigEtaleSite.contains_ofSet _ (Set.mem_singleton U))

/-- Under the original stalk-to-cover bijection, precomposing a lift by a
source automorphism gives exactly the fundamental group action on the cover. -/
theorem residualCoverStalkEquiv_sourceAction
    (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S)) (lisse : ftlcProperty U S (liftedResidualSystem F))
    (x : GeometricPoint U) (α : x.source ≅ x.source) (fixed : α.hom ≫ x.hom = x.hom)
    (v : ((Scheme.pointSmallEtale x.hom).sheafFiber (A := ModuleCat.{0} S)).obj F) :
    residualCoverStalkEquiv F lisse x
      ((smallEtalePointHom U (⟨α.hom,fixed⟩ : GeometricPoint.Hom x x)).sheafFiber.app F v) =
      residualFibreAction F lisse x (x.sourceAutElement α fixed) (residualCoverStalkEquiv F lisse x v) := by
  let a : GeometricPoint.Hom x x := ⟨α.hom,fixed⟩
  let Φ := Scheme.pointSmallEtale x.hom
  let f := smallEtalePointHom U a
  let E := forget (ModuleCat.{0} S)
  let up := uliftFunctor.{1,0}
  let small := (Φ.presheafFiberCompIso E).app F.obj
  let lifted := (Φ.presheafFiberCompIso up).app (F.obj ⋙ E)
  let P := (F.obj ⋙ E) ⋙ up
  let charts := (neighborhoodInclusionPublic (B₀) U (X₀).property x).op
  let D := (Functor.Elements.π Φ.fiber).op ⋙ P
  let sites := Functor.Final.colimitIso charts D
  let restricted := (restrictScalarsSheafNoncomm.{1} (ZMod.castHom (by decide : 2 ∣ 2) S) U.smallEtaleTopology).obj
    (liftedResidualSystem F)
  let G := zmodFibreSetSheaf 2 (B₀) (X₀) ⟨restricted,binaryRestriction_lisse F lisse⟩
  let represented := (finiteLocallyConstantStalkIso (B₀) (X₀) x).app G
  let wide := (geometricPointStalkMap (B₀) U (X₀).property a (Type 1)).app G.obj.obj
  let act := ((x.sourceAutElement α fixed).asIso.app (residualFibreCover F lisse)).hom
  have h₀ : small.inv (f.sheafFiber.app F v) = f.presheafFiber.app (F.obj ⋙ E) (small.inv v) :=
    (ConcreteCategory.congr_hom (fibreComp_pointMap x a E F.obj) v).symm
  have h₁ (t : Φ.presheafFiber.obj (F.obj ⋙ E)) : lifted.inv (ULift.up (f.presheafFiber.app (F.obj ⋙ E) t)) =
      f.presheafFiber.app P (lifted.inv (ULift.up t)) :=
    (congrArg (fun g : up.obj (Φ.presheafFiber.obj (F.obj ⋙ E)) ⟶ Φ.presheafFiber.obj P ↦
      g (ULift.up.{1,0} t)) (fibreComp_pointMap x a up (F.obj ⋙ E))).symm
  have h₂ : sites.inv ≫ wide = f.presheafFiber.app P ≫ sites.inv :=
    (CommSq.horiz_inv (f := sites) (i := sites) ⟨(inclusion_stalkMap (B₀) U (X₀).property x a P).symm⟩).w
  have h₃ : wide ≫ represented.hom = represented.hom ≫ up.map act :=
    finiteLocallyConstantStalk_sourceAction (B₀) (X₀) x α fixed G
  let t := lifted.inv (ULift.up (small.inv v))
  change (represented.hom (sites.inv (lifted.inv (ULift.up (small.inv (f.sheafFiber.app F v)))))).down =
    act (represented.hom (sites.inv t)).down
  rw [h₀,h₁]
  have h : sites.inv (f.presheafFiber.app P t) = wide (sites.inv t) :=
    (congrArg (fun g : colimit D ⟶ _ ↦ g t) h₂).symm
  exact (congrArg (fun y ↦ (represented.hom y).down) h).trans
    (congrArg (fun y ↦ (y : ULift.{1,0} _).down)
      (congrArg (fun g : _ ⟶ up.obj ((finiteEtaleFiberFunctor x).obj (residualFibreCover F lisse)) ↦ g (sites.inv t)) h₃))

variable (K : Type) [Field K] (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
local notation "F₀" => RatFunc K
local notation "Ω₀" => AlgebraicClosure (F₀)
local notation "x₀" => curveGeometricGenericPoint K j
local notation "src" τ:arg => Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (AlgEquiv.toRingEquiv τ)).op

/-- The action of the generic Galois group on the finite cover is recovered by
acting on the small module stalk, for every extension to the algebraic closure. -/
theorem residualCoverStalkEquiv_generic (τ : Gal((Ω₀)/(F₀)))
    (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S)) (lisse : ftlcProperty U S (liftedResidualSystem F))
    (v : ((Scheme.pointSmallEtale (x₀).hom).sheafFiber (A := ModuleCat.{0} S)).obj F) :
    residualCoverStalkEquiv F lisse (x₀)
      ((smallEtalePointHom U (⟨(src τ).hom,sourceAut_fixesCurveGenericPoint K j τ⟩ : GeometricPoint.Hom (x₀) (x₀))).sheafFiber.app F v) =
      residualFibreAction F lisse (x₀) (curveGenericMonodromy K j
        (τ.restrictNormal (EllipticArtinSchreier.GenericPoint K))) (residualCoverStalkEquiv F lisse (x₀) v) := by
  rw [curveGenericMonodromy_sourceAction]
  exact residualCoverStalkEquiv_sourceAction F lisse (x₀) (src τ) (sourceAut_fixesCurveGenericPoint K j τ) v

variable {K j} {W : Type} [AddCommGroup W] [Module S W]
    {ρ : Representation S (EllipticArtinSchreier.GeometricGroup K) W}

/-- The given generic representation and the small module stalk have canonically
identified underlying sets after choosing the realization on this open. -/
def GenericCurveLocalSystem.stalkEquiv (A : GenericCurveLocalSystem K j ρ) :
    W ≃ ((Scheme.pointSmallEtale (x₀).hom).sheafFiber (A := ModuleCat.{0} S)).obj A.F :=
  A.fibre.trans (residualCoverStalkEquiv A.F A.lisse (x₀)).symm

/-- On the small module stalk of any realized system the geometric source
automorphism acts by the original residual representation. -/
theorem GenericCurveLocalSystem.stalkEquiv_galois (A : GenericCurveLocalSystem K j ρ)
    (τ : Gal((Ω₀)/(F₀))) (v : W) :
    A.stalkEquiv (ρ (τ.restrictNormal (EllipticArtinSchreier.GenericPoint K)) v) =
      (smallEtalePointHom U (⟨(src τ).hom,sourceAut_fixesCurveGenericPoint K j τ⟩ :
        GeometricPoint.Hom (x₀) (x₀))).sheafFiber.app A.F (A.stalkEquiv v) := by
  let e := residualCoverStalkEquiv A.F A.lisse (x₀)
  have cancel (w : W) : e (A.stalkEquiv w) = A.fibre w := e.apply_symm_apply _
  apply e.injective
  rw [cancel]
  exact (A.equivariant _ v).trans ((congrArg
    (residualFibreAction A.F A.lisse (x₀) (curveGenericMonodromy K j
      (τ.restrictNormal (EllipticArtinSchreier.GenericPoint K)))) (cancel v).symm).trans
        (residualCoverStalkEquiv_generic K j τ A.F A.lisse (A.stalkEquiv v)).symm)

end DimensionGrowth.Fourier
