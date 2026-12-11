/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualStalkAction
import all DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualStalkAction
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveResidualSheaf
import all DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierTwoPrimaryMonodromy
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GeometricPointFiberUnconditional

/-! The finite-cover comparison at a geometric point is natural in the small module
sheaf. It therefore preserves the scalar action supplied by the module dictionary. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
variable {S : Type} [Field S] [Finite S] [CharP S 2] {U : Scheme.{0}} [IrreducibleSpace U]
local notation "site₀" => BigEtaleSite.ofSet ({U} : Set Scheme.{0})
local notation "X₀" => (site₀).obj U (BigEtaleSite.contains_ofSet _ (Set.mem_singleton U))
local notation "J" => U.smallEtaleTopology
local notation "forgetS" => forget (ModuleCat.{0} S)
local notation "up" => uliftFunctor.{1,0}
local notation "bounded" => toBoundedSite (site₀) (X₀) (Type 1)
local notation "q₂" => ZMod.castHom (by decide : 2 ∣ 2) S
local notation "rF" F:arg => (restrictScalarsSheafNoncomm.{1} (q₂) (J)).obj (liftedResidualSystem F)
local notation "sets" F:arg l:arg => zmodFibreSetSheaf 2 (site₀) (X₀)
  ⟨rF F,binaryRestriction_lisse F l⟩

/-- The map of finite étale covers induced by a homomorphism of the original local systems. -/
def residualFibreCoverMap {sourceSheaf targetSheaf : Sheaf U.smallEtaleTopology (ModuleCat.{0} S)}
    (lF : ftlcProperty U S (liftedResidualSystem sourceSheaf))
    (lG : ftlcProperty U S (liftedResidualSystem targetSheaf)) (m : sourceSheaf ⟶ targetSheaf) :
    residualFibreCover (U := U) sourceSheaf lF ⟶ residualFibreCover (U := U) targetSheaf lG := by
  let sF := sets sourceSheaf lF
  let sG := sets targetSheaf lG
  let a : sF ⟶ sG := ObjectProperty.homMk ((bounded).map ((sheafCompose (J) (forgetS ⋙ up)).map m))
  exact (representingCover (site₀) (X₀)).map a

omit [IrreducibleSpace U] in
private theorem changeSite_natural (x : GeometricPoint U) {P Q : U.Etaleᵒᵖ ⥤ Type 1} (t : P ⟶ Q) :
    let Φ := Scheme.pointSmallEtale x.hom
    let C := (neighborhoodInclusionPublic (site₀) U (X₀).property x).op
    let π := (Functor.Elements.π Φ.fiber).op
    (Functor.Final.colimitIso C (π ⋙ P)).inv ≫
      colimMap (Functor.whiskerLeft C (Functor.whiskerLeft π t)) =
      Φ.presheafFiber.map t ≫ (Functor.Final.colimitIso C (π ⋙ Q)).inv := by
  intro Φ C π
  apply (cancel_epi (Functor.Final.colimitIso C (π ⋙ P)).hom).mp
  apply (cancel_mono (Functor.Final.colimitIso C (π ⋙ Q)).hom).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact (colimit.pre_map (Functor.whiskerLeft π t) C).symm

omit [IrreducibleSpace U] in
/-- Naturality of the cover comparison on the original small module stalk. -/
theorem residualCoverStalkEquiv_naturality
    {sourceSheaf targetSheaf : Sheaf U.smallEtaleTopology (ModuleCat.{0} S)}
    (lF : ftlcProperty U S (liftedResidualSystem sourceSheaf))
    (lG : ftlcProperty U S (liftedResidualSystem targetSheaf)) (m : sourceSheaf ⟶ targetSheaf)
    (x : GeometricPoint U)
    (v : ((Scheme.pointSmallEtale x.hom).sheafFiber (A := ModuleCat.{0} S)).obj sourceSheaf) :
    residualCoverStalkEquiv targetSheaf lG x (((Scheme.pointSmallEtale x.hom).sheafFiber.map m) v) =
      (finiteEtaleFiberFunctor x).map (residualFibreCoverMap lF lG m) (residualCoverStalkEquiv sourceSheaf lF x v) := by
  let Φ := Scheme.pointSmallEtale x.hom
  let small := (Φ.presheafFiberCompIso (forgetS)).inv
  let liftIso := (Φ.presheafFiberCompIso (up)).inv
  let m₀ := Functor.whiskerRight m.hom (forgetS)
  let m₁ := Functor.whiskerRight m₀ (up)
  let C := (neighborhoodInclusionPublic (site₀) U (X₀).property x).op
  let π := (Functor.Elements.π Φ.fiber).op
  let sitesF := Functor.Final.colimitIso C (π ⋙ (sourceSheaf.obj ⋙ forgetS) ⋙ up)
  let sitesG := Functor.Final.colimitIso C (π ⋙ (targetSheaf.obj ⋙ forgetS) ⋙ up)
  let a : sets sourceSheaf lF ⟶ sets targetSheaf lG :=
    ObjectProperty.homMk ((bounded).map ((sheafCompose (J) (forgetS ⋙ up)).map m))
  let rep := (finiteLocallyConstantStalkIso (site₀) (X₀) x).hom
  let b := (finiteEtaleFiberFunctor x).map (residualFibreCoverMap lF lG m)
  let w := small.app sourceSheaf.obj v
  let t := liftIso.app (sourceSheaf.obj ⋙ forgetS) (ULift.up.{1,0} w)
  have h₀ : small.app targetSheaf.obj ((Φ.sheafFiber.map m) v) = Φ.presheafFiber.map m₀ w :=
    ConcreteCategory.congr_hom (small.naturality m.hom) v
  have h₁ : liftIso.app (targetSheaf.obj ⋙ forgetS) (ULift.up.{1,0} (Φ.presheafFiber.map m₀ w)) =
      Φ.presheafFiber.map m₁ t :=
    congrArg (fun g : (up).obj (Φ.presheafFiber.obj (sourceSheaf.obj ⋙ forgetS)) ⟶ _ ↦
      g (ULift.up.{1,0} w)) (liftIso.naturality m₀)
  let restricted := colimMap (Functor.whiskerLeft C (Functor.whiskerLeft π m₁))
  have h₂ : sitesG.inv (Φ.presheafFiber.map m₁ t) = restricted (sitesF.inv t) :=
    (congrArg (fun g : Φ.presheafFiber.obj ((sourceSheaf.obj ⋙ forgetS) ⋙ up) ⟶ _ ↦ g t)
      (changeSite_natural x m₁)).symm
  have h₃ : (rep.app (sets targetSheaf lG) (restricted (sitesF.inv t))).down =
      b (rep.app (sets sourceSheaf lF) (sitesF.inv t)).down :=
    congrArg (fun y ↦ (y : ULift.{1,0} _).down)
      (congrArg (fun g : _ ⟶ (up).obj ((finiteEtaleFiberFunctor x).obj (residualFibreCover targetSheaf lG)) ↦
        g (sitesF.inv t)) (rep.naturality a))
  change (rep.app (sets targetSheaf lG) (sitesG.inv (liftIso.app (targetSheaf.obj ⋙ forgetS)
    (ULift.up (small.app targetSheaf.obj ((Φ.sheafFiber.map m) v)))))).down = _
  rw [h₀,h₁,h₂]
  exact h₃

private def smallScalar (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S)) (a : S) : F ⟶ F :=
  ObjectProperty.homMk {
    app := fun _ ↦ ModuleCat.ofHom (a • LinearMap.id)
    naturality := fun {_ _} f ↦ ModuleCat.hom_ext (LinearMap.ext fun y ↦
      ((F.obj.map f).hom.map_smul a y).symm) }

omit [IrreducibleSpace U] [CharP S 2] [Finite S] in
private theorem smallScalar_stalk (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S)) (a : S)
    (x : GeometricPoint U) (v : ((Scheme.pointSmallEtale x.hom).sheafFiber (A := ModuleCat.{0} S)).obj F) :
    (Scheme.pointSmallEtale x.hom).sheafFiber.map (smallScalar F a) v = a • v := by
  let Φ := Scheme.pointSmallEtale x.hom
  obtain ⟨T,t,y,hy⟩ := Φ.toPresheafFiber_jointly_surjective (P := F.obj) v
  rw [← hy]
  change Φ.presheafFiber.map (smallScalar F a).hom (Φ.toPresheafFiber T t F.obj y) = _
  rw [Φ.toPresheafFiber_naturality_apply]
  exact (Φ.toPresheafFiber T t F.obj).hom.map_smul a y

local notation "dict" x:arg => finiteTypeLocallyConstantModuleSheafEquivalenceEtaleSite (site₀) (X₀) x S
private theorem dictionary_scalar (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (l : ftlcProperty U S (liftedResidualSystem F)) (x : GeometricPoint U) (a : S)
    (y : ((dict x).functor.obj ⟨liftedResidualSystem F,l⟩).obj.obj.obj.V) :
    dictionaryFibre F l x (a • y) = (finiteEtaleFiberFunctor x).map
      (residualFibreCoverMap l l (smallScalar F a)) (dictionaryFibre F l x y) := by
  let m : sets F l ⟶ sets F l :=
    ObjectProperty.homMk ((bounded).map ((sheafCompose (J) (forgetS ⋙ up)).map (smallScalar F a)))
  let D := geometricFibreSetEquivalence (site₀) (X₀) x
  have h : a • y = (D.functor.map m).hom.hom.hom y := by rfl
  rw [h]
  exact geometricFibreSetEquiv_naturality (site₀) (X₀) x m y

/-- The classification fibre at a geometric point, compared to the small module stalk. -/
def dictionaryStalkEquiv (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (l : ftlcProperty U S (liftedResidualSystem F)) (x : GeometricPoint U) :
    ((dict x).functor.obj ⟨liftedResidualSystem F,l⟩).obj.obj.obj.V ≃
      ((Scheme.pointSmallEtale x.hom).sheafFiber (A := ModuleCat.{0} S)).obj F :=
  (dictionaryFibre F l x).trans (residualCoverStalkEquiv F l x).symm

theorem dictionaryStalkEquiv_smul (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (l : ftlcProperty U S (liftedResidualSystem F)) (x : GeometricPoint U) (a : S) (y) :
    dictionaryStalkEquiv F l x (a • y) = a • dictionaryStalkEquiv F l x y := by
  let e := residualCoverStalkEquiv F l x
  have eqv (z) : e (dictionaryStalkEquiv F l x z) = dictionaryFibre F l x z := e.apply_symm_apply _
  apply e.injective
  rw [eqv,← smallScalar_stalk F a x, dictionary_scalar]
  exact ((residualCoverStalkEquiv_naturality l l (smallScalar F a) x _).trans
    (congrArg ((finiteEtaleFiberFunctor x).map (residualFibreCoverMap l l (smallScalar F a))) (eqv y))).symm

variable (K : Type) [Field K] (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
local notation "x₀" => curveGeometricGenericPoint K j
local notation "Ω₀" => AlgebraicClosure (RatFunc K)
local notation "src" τ:arg => Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (AlgEquiv.toRingEquiv τ)).op
local notation "genericAct" τ:arg => smallEtalePointHom U
  (⟨(src τ).hom,sourceAut_fixesCurveGenericPoint K j τ⟩ : GeometricPoint.Hom (x₀) (x₀))

theorem dictionaryStalkEquiv_galois (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (l : ftlcProperty U S (liftedResidualSystem F)) (τ : Gal((Ω₀)/(RatFunc K))) (y) :
    dictionaryStalkEquiv F l (x₀)
      ((((dict (x₀)).functor.obj ⟨liftedResidualSystem F,l⟩).obj.obj.obj.ρ
        (curveGenericMonodromy K j (τ.restrictNormal (EllipticArtinSchreier.GenericPoint K)))).asHom.hom y) =
      (genericAct τ).sheafFiber.app F (dictionaryStalkEquiv F l (x₀) y) := by
  let e := residualCoverStalkEquiv F l (x₀)
  have eqv (z) : e (dictionaryStalkEquiv F l (x₀) z) = dictionaryFibre F l (x₀) z := e.apply_symm_apply _
  apply e.injective
  rw [eqv,dictionaryFibre_equivariant]
  exact ((residualCoverStalkEquiv_generic K j τ F l _).trans
    (congrArg (residualFibreAction F l (x₀) (curveGenericMonodromy K j
      (τ.restrictNormal (EllipticArtinSchreier.GenericPoint K)))) (eqv y))).symm

/-- A rank-one geometric stalk with its specified generic action realizes the same
representation on the original open. -/
@[expose] def genericCurveLineOfStalk (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (l : ftlcProperty U S (liftedResidualSystem F))
    (ρ : Representation S (EllipticArtinSchreier.GeometricGroup K) S)
    (basis : S ≃ₗ[S] ((Scheme.pointSmallEtale (x₀).hom).sheafFiber (A := ModuleCat.{0} S)).obj F)
    (action : ∀ (τ : Gal((Ω₀)/(RatFunc K))) (v : S),
      basis (ρ (τ.restrictNormal (EllipticArtinSchreier.GenericPoint K)) v) =
        (genericAct τ).sheafFiber.app F (basis v)) : GenericCurveLocalSystem K j ρ := by
  let e := dictionaryStalkEquiv F l (x₀)
  let f := LinearMap.toSpanSingleton S _ (e.symm (basis 1))
  have agrees (v : S) : e (f v) = basis v := by
    change e (v • e.symm (basis 1)) = _
    rw [dictionaryStalkEquiv_smul]
    change v • e (e.symm (basis 1)) = _
    rw [e.apply_symm_apply, ← basis.map_smul]
    simp
  let b := LinearEquiv.ofBijective f ⟨fun v w eq ↦
    basis.injective ((agrees v).symm.trans ((congrArg e eq).trans (agrees w))), fun y ↦ by
      obtain ⟨v,hv⟩ := basis.surjective (e y)
      exact ⟨v,e.injective ((agrees v).trans hv)⟩⟩
  refine ⟨F,l,b,?_⟩
  intro g v
  obtain ⟨τ,hτ⟩ := (AlgEquiv.restrictNormalHom_surjective (F := RatFunc K)
    (K₁ := EllipticArtinSchreier.GenericPoint K) (Ω₀)) g
  change τ.restrictNormal (EllipticArtinSchreier.GenericPoint K) = g at hτ
  subst g
  apply e.injective
  exact (agrees _).trans ((action τ v).trans ((congrArg (fun z ↦ (genericAct τ).sheafFiber.app F z)
    (agrees v).symm).trans (dictionaryStalkEquiv_galois K j F l τ (f v)).symm))

theorem genericCurveLineOfStalk_sheaf (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} S))
    (l : ftlcProperty U S (liftedResidualSystem F))
    (ρ : Representation S (EllipticArtinSchreier.GeometricGroup K) S)
    (basis : S ≃ₗ[S] ((Scheme.pointSmallEtale (x₀).hom).sheafFiber (A := ModuleCat.{0} S)).obj F)
    (action : ∀ (τ : Gal((Ω₀)/(RatFunc K))) (v : S),
      basis (ρ (τ.restrictNormal (EllipticArtinSchreier.GenericPoint K)) v) =
        (genericAct τ).sheafFiber.app F (basis v)) :
    (genericCurveLineOfStalk K j F l ρ basis action).F = F := rfl

variable {K j} {W : Type} [AddCommGroup W] [Module S W]
    {ρ : Representation S (EllipticArtinSchreier.GeometricGroup K) W}

theorem GenericCurveLocalSystem.stalkEquiv_smul (A : GenericCurveLocalSystem K j ρ) (a : S) (v : W) :
    A.stalkEquiv (a • v) = a • A.stalkEquiv v := by
  change dictionaryStalkEquiv A.F A.lisse (x₀) (A.linearFibre (a • v)) = _
  rw [map_smul, dictionaryStalkEquiv_smul]
  rfl

end DimensionGrowth.Fourier
