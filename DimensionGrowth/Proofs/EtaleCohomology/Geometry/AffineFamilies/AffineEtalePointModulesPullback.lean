/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleModuleGerms
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleDeckStalkTransport

/-! Étale inverse image of represented module-valued affine points. A natural
comparison of the actual modules of points over test algebras induces the
corresponding sheaf map. Its fibre can be tested on genuine section germs. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.AffineEtaleStalk
open EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R S B C Λ : Type} [CommRing R] [CommRing S] (ρ : R →+* S)
  [CommRing B] [Algebra R B] [CommRing C] [Algebra S C] [CommRing Λ]

def baseTestFunctor : CommAlgCat.{0} S ⥤ CommAlgCat.{0} R where
  obj D :=
    letI := ((algebraMap S D).comp ρ).toAlgebra
    CommAlgCat.of R D
  map {D E} v := by
    letI := ((algebraMap S D).comp ρ).toAlgebra
    letI := ((algebraMap S E).comp ρ).toAlgebra
    exact CommAlgCat.ofHom (R := R) (X := D) (Y := E) { toRingHom := v.hom.toRingHom, commutes' := fun r ↦ v.hom.commutes (ρ r) }

local notation "π₀" => Spec.map (CommRingCat.ofHom ρ)
local notation "u" => etaleBaseChange π₀
local notation "J" => (Spec (CommRingCat.of R)).smallEtaleTopology
local notation "K" => (Spec (CommRingCat.of S)).smallEtaleTopology
local notation "res" => baseTestFunctor ρ

/-- The pullback of a test scheme maps its global functions to the functions
on the base change. The ring maps lie over the specified map of bases. -/
def sectionArithmeticMap (V : (Spec (.of R)).Etale) :
    sectionAlgebra R V ⟶ (res).obj (sectionAlgebra S ((u).obj V)) :=
  CommAlgCat.ofHom (X := sectionAlgebra R V) (Y := (res).obj (sectionAlgebra S ((u).obj V)))
    { toRingHom := (pullback.fst V.hom π₀).appTop.hom
      commutes' := fun r ↦ by
        exact DFunLike.congr_fun ((functionsOfMap_pre (pullback.fst V.hom π₀) V.hom).symm.trans
                         ((congrArg functionsOfMap (pullback.condition (f := V.hom) (g := π₀))).trans
                           (functionsOfMap_spec (pullback.snd V.hom π₀) ρ))) r }

def sectionsArithmetic : sectionAlgebraFunctor R ⟶ (u).op ⋙ sectionAlgebraFunctor S ⋙ (res) where
  app V := sectionArithmeticMap ρ V.unop
  naturality {V W} h := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    change (pullback.fst W.unop.hom π₀).appTop (h.unop.left.appTop x) =
      ((u).map h.unop).left.appTop ((pullback.fst V.unop.hom π₀).appTop x)
    have square : ((u).map h.unop).left ≫ pullback.fst V.unop.hom π₀ =
        pullback.fst W.unop.hom π₀ ≫ h.unop.left := pullback.lift_fst ..
    have eq := congrArg Scheme.Hom.appTop square.symm
    rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop] at eq
    exact ConcreteCategory.congr_hom eq x

variable (P : PointModules R B Λ) (Q : PointModules S C Λ)
  (b : baseTestFunctor ρ ⋙ P.functor ≅ Q.functor)
include b
local notation "Mod" => ModuleCat.{0} Λ
local notation "adj" => (u).sheafAdjunctionContinuous Mod J K

def pointModulePresheafUnit : P.presheaf ⟶ (u).op ⋙ Q.presheaf :=
  Functor.whiskerRight (sectionsArithmetic ρ) P.functor ≫
    Functor.whiskerLeft ((u).op ⋙ sectionAlgebraFunctor S) b.hom

def pointModuleSheafUnit : P.moduleSheaf ⟶ ((u).sheafPushforwardContinuous Mod J K).obj Q.moduleSheaf :=
  ⟨sheafifyLift J (pointModulePresheafUnit ρ P Q b ≫
    Functor.whiskerLeft (u).op (toSheafify K Q.presheaf)) (((u).sheafPushforwardContinuous Mod J K).obj Q.moduleSheaf).property⟩

def pointModulePullbackMap : (arithmeticPullback π₀ Mod).obj P.moduleSheaf ⟶ Q.moduleSheaf :=
  ((adj).homEquiv P.moduleSheaf Q.moduleSheaf).symm (pointModuleSheafUnit ρ P Q b)

theorem pointModulePullbackMap_unit (V : (Spec (.of R)).Etale) :
    (toSheafify J P.presheaf).app (op V) ≫ ((adj).unit.app P.moduleSheaf).hom.app (op V) ≫
      (pointModulePullbackMap ρ P Q b).hom.app (op ((u).obj V)) =
    (pointModulePresheafUnit ρ P Q b).app (op V) ≫ (toSheafify K Q.presheaf).app (op ((u).obj V)) := by
  have eq := (adj).homEquiv_unit P.moduleSheaf Q.moduleSheaf (pointModulePullbackMap ρ P Q b)
  have id := ((adj).homEquiv P.moduleSheaf Q.moduleSheaf).apply_symm_apply (pointModuleSheafUnit ρ P Q b)
  have e := congrArg (fun g : P.moduleSheaf ⟶ _ ↦ g.hom.app (op V)) (eq.symm.trans id)
  have ueq := NatTrans.congr_app (toSheafify_sheafifyLift J
    (pointModulePresheafUnit ρ P Q b ≫ Functor.whiskerLeft (u).op (toSheafify K Q.presheaf))
    (((u).sheafPushforwardContinuous Mod J K).obj Q.moduleSheaf).property) (op V)
  exact (congrArg ((toSheafify J P.presheaf).app (op V) ≫ ·) e).trans ueq

variable (Ω : Type) [Field Ω] [IsSepClosed Ω] [Algebra S Ω]
local notation "s₀" => Spec.map (CommRingCat.ofHom (algebraMap S Ω))
local notation "p₀" => Spec.map (CommRingCat.ofHom ((algebraMap S Ω).comp ρ))
local notation "Φ" => Scheme.pointSmallEtale (Ω := Ω) s₀
local notation "Ψ" => Scheme.pointSmallEtale (Ω := Ω) p₀

omit b [IsSepClosed Ω] in
theorem pointBaseSquare : s₀ ≫ π₀ = p₀ := (Spec.map_comp ..).symm

local notation "sq" => pointBaseSquare ρ Ω
local notation "si" => arithmeticPointStalkIso (A := Mod) s₀ π₀ p₀ sq
local notation "liftAt" => arithmeticPointLift s₀ π₀ p₀ sq
local notation "M" => pointModulePullbackMap ρ P Q b

theorem pointModulePullbackMap_germ {V : (Spec (.of R)).Etale} (y : (Ψ).fiber.obj V)
    (t : P.presheaf.obj (op V)) :
    letI := ((algebraMap S Ω).comp ρ).toAlgebra
    (Φ).sheafFiber.map M (((si).inv.app P.moduleSheaf) (P.sectionGerm y t)) =
      Q.sectionGerm (liftAt V y) ((pointModulePresheafUnit ρ P Q b).app (op V) t) := by
  let := ((algebraMap S Ω).comp ρ).toAlgebra
  let e := arithmeticPointFiberIso s₀ π₀ p₀ sq
  let y' := liftAt V y
  let a := (toSheafify J P.presheaf).app (op V)
  let c := (toSheafify K Q.presheaf).app (op ((u).obj V))
  let d := (pointModulePresheafUnit ρ P Q b).app (op V)
  let UX := (arithmeticPullback π₀ Mod).obj P.moduleSheaf
  let gu := (Φ).toPresheafFiber ((u).obj V) y' UX.obj
  let gq := (Φ).toPresheafFiber ((u).obj V) y' Q.moduleSheaf.obj
  let z := ((adj).unit.app P.moduleSheaf).hom.app (op V)
  have gr := (Φ).toPresheafFiber_sheafPullbackCompSheafFiberIso_inv_app («Ψ» := Ψ) (u) e Mod P.moduleSheaf V y
  have nat : gu ≫ (Φ).sheafFiber.map M = (M).hom.app (op ((u).obj V)) ≫ gq :=
    (Φ).toPresheafFiber_naturality (M).hom _ y'
  have k : a ≫ z ≫ (M).hom.app (op ((u).obj V)) = d ≫ c :=
    pointModulePullbackMap_unit ρ P Q b V
  change ((a ≫ ((Ψ).toPresheafFiber V y P.moduleSheaf.obj ≫ (si).inv.app P.moduleSheaf) ≫ (Φ).sheafFiber.map M) t) =
    ((d ≫ c ≫ gq) t)
  apply ConcreteCategory.congr_hom _ t
  calc
    _ = a ≫ (z ≫ gu) ≫ (Φ).sheafFiber.map M := congrArg (fun f ↦ a ≫ f ≫ (Φ).sheafFiber.map M) gr
    _ = a ≫ z ≫ (M).hom.app (op ((u).obj V)) ≫ gq := by rw [Category.assoc,nat]
    _ = _ := by simpa only [Category.assoc] using congrArg (· ≫ gq) k

omit b in
theorem evaluateSection_arithmeticPullback {V : (Spec (.of R)).Etale} (y : (Ψ).fiber.obj V) :
    letI := ((algebraMap S Ω).comp ρ).toAlgebra
    sectionArithmeticMap ρ V ≫ (res).map (evaluateSection (liftAt V y)) = evaluateSection y := by
  let := ((algebraMap S Ω).comp ρ).toAlgebra
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro r
  have h : (liftAt V y).left ≫ pullback.fst V.hom π₀ = y.left := pullback.lift_fst ..
  have e := congrArg Scheme.Hom.appTop h
  rw [Scheme.Hom.comp_appTop] at e
  exact congrArg (fun x ↦ (Scheme.ΓSpecIso (.of Ω)).hom x) (ConcreteCategory.congr_hom e r)

theorem pointModulePullbackMap_fibre (et : Algebra.Etale R B) (et' : Algebra.Etale S C) :
    letI := ((algebraMap S Ω).comp ρ).toAlgebra
    (si).inv.app P.moduleSheaf ≫ (Φ).sheafFiber.map M ≫ (Q.stalkLinearEquiv (Ω := Ω) et').toModuleIso.hom =
      (P.stalkLinearEquiv (Ω := Ω) et).toModuleIso.hom ≫ b.hom.app (CommAlgCat.of S Ω) := by
  let := ((algebraMap S Ω).comp ρ).toAlgebra
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨V,y,t,rfl⟩ := P.exists_sectionGerm x
  change Q.stalkLinearEquiv et' ((Φ).sheafFiber.map M (((si).inv.app P.moduleSheaf) (P.sectionGerm y t))) =
    b.hom.app (CommAlgCat.of S Ω) (P.stalkLinearEquiv et (P.sectionGerm y t))
  rw [pointModulePullbackMap_germ, Q.stalkLinearEquiv_germ, P.stalkLinearEquiv_germ]
  let v := evaluateSection (liftAt V y)
  let j := sectionArithmeticMap ρ V
  have natural := ConcreteCategory.congr_hom (b.hom.naturality v) (P.post j t)
  have comp := ConcreteCategory.congr_hom (P.functor.map_comp j ((res).map v)) t
  have ev := evaluateSection_arithmeticPullback ρ Ω y
  exact natural.symm.trans (congrArg (b.hom.app (CommAlgCat.of S Ω))
    (comp.symm.trans (congrArg (fun a ↦ P.post a t) ev)))

theorem pointModulePullbackMap_fibre_isIso (et : Algebra.Etale R B) (et' : Algebra.Etale S C) :
    IsIso ((Φ).sheafFiber.map M) := by
  let := ((algebraMap S Ω).comp ρ).toAlgebra
  have a := pointModulePullbackMap_fibre ρ P Q b Ω et et'
  let k := (Q.stalkLinearEquiv (Ω := Ω) et').toModuleIso.hom
  have : IsIso ((si).inv.app P.moduleSheaf ≫ (Φ).sheafFiber.map M ≫ k) := by rw [show _ = _ from a]; infer_instance
  have : IsIso ((Φ).sheafFiber.map M ≫ k) := IsIso.of_isIso_comp_left ((si).inv.app P.moduleSheaf) _
  exact IsIso.of_isIso_comp_right _ k

omit [Algebra S Ω] [IsSepClosed Ω] [Field Ω] in
theorem pointModulePullbackMap_isIso (et : Algebra.Etale R B) (et' : Algebra.Etale S C) : IsIso M := by
  let X := Spec (CommRingCat.of S)
  apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms Mod).isIso_iff _).mpr
  rintro ⟨_,⟨x⟩⟩
  let F := SeparableClosure (Scheme.residueField X x)
  let z := EtaleCompactSections.geometricPoint x
  let f : S →+* F := (Spec.preimage z).hom
  let := f.toAlgebra
  have eq : Spec.map (CommRingCat.ofHom (algebraMap S F)) = z := Spec.map_preimage z
  exact Eq.mp (congrArg (fun s : Spec (.of F) ⟶ X ↦ IsIso ((Scheme.pointSmallEtale s).sheafFiber.map M)) eq)
    (pointModulePullbackMap_fibre_isIso ρ P Q b F et et')

end DimensionGrowth.AffineEtaleStalk
