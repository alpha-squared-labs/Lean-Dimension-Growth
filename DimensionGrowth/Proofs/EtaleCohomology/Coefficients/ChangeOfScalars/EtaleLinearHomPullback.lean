/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleModuleTensorPullback
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModTwoCoverReduction

/-! Base change of the internal Hom out of a locally free rank-two
étale sheaf. Pull back the evaluation pairing, then compare germs of a
functional on a common neighbourhood with germs of its arguments. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
open scoped TensorProduct
namespace DimensionGrowth.EtaleLinearHom
open EtaleCompactSections Functor.OplaxMonoidal
attribute [local instance] Sheaf.monoidalCategory
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} {R : Type} [CommRing R] (f : X ⟶ Y)
local notation "A" => ModuleCat.{0} R
local notation "u" => etaleBaseChange f
local notation "P" => arithmeticPullback f A
local notation "adj" => (u).sheafAdjunctionContinuous A Y.smallEtaleTopology X.smallEtaleTopology
variable (F G : ModSheaf Y R)
local notation "H" => linearHomSheaf F G
local notation "FH" => (P).obj H
local notation "FF" => (P).obj F
local notation "FG" => (P).obj G

def pulledEvaluation : FH ⊗ FF ⟶ FG :=
  letI := pullbackTensor_isIso f (H) F
  inv (δ (P) (H) F) ≫ (P).map (tensorEvaluation F G)

theorem pullbackTensor_comp_evaluation : δ (P) (H) F ≫ pulledEvaluation f F G = (P).map (tensorEvaluation F G) :=
  letI := pullbackTensor_isIso f (H) F
  IsIso.hom_inv_id_assoc _ _

def pullbackLinearHom : FH ⟶ linearHomSheaf FF FG :=
  curryPairing (Sheaf.toTensorObj FH FF ≫ (pulledEvaluation f F G).hom)

/-- Evaluate the image of a local arithmetic functional on an
arithmetic section after both are taken to the base-changed object. -/
theorem pullbackLinearHom_sections (U : Y.Etale) (l : smallSection F G U) (x : F.obj.obj (op U)) :
    evaluateLocal FF FG ((u).obj U) (pullSection f F U x)
        ((pullbackLinearHom f F G).hom.app (op ((u).obj U)) (pullSection f (H) U l)) =
      pullSection f G U (evaluateLocal F G U x l) := by
  let a := tensorEvaluation F G
  let E := pulledEvaluation f F G
  let W := (u).obj U
  let t := tensorSection (H) F l x
  let q := Sheaf.toTensorObj FH FF ≫ E.hom
  have sq := (pullbackTensor_comp_evaluation f F G)
  have nat := (adj).unit.naturality a
  calc
    _ = E.hom.app (op W) (tensorSection FH FF (pullSection f (H) U l) (pullSection f F U x)) :=
      curryPairing_evaluate q W _ _
    _ = E.hom.app (op W) ((δ (P) (H) F).hom.app (op W) (pullSection f ((H) ⊗ F) U t)) :=
      congrArg (fun v ↦ E.hom.app (op W) v) (pullSection_tensor f (H) F U l x).symm
    _ = ((P).map a).hom.app (op W) (pullSection f ((H) ⊗ F) U t) :=
      ConcreteCategory.congr_hom (congr_app (congrArg (fun g ↦ g.hom) sq) (op W)) _
    _ = pullSection f G U (a.hom.app (op U) t) :=
      ConcreteCategory.congr_hom (congr_app (congrArg (fun g ↦ g.hom) nat.symm) (op U)) _
    _ = _ := congrArg (pullSection f G U) (tensorEvaluation_onSections F G U l x)

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
local notation "Φ" => Scheme.pointSmallEtale s
local notation "Ψ" => Scheme.pointSmallEtale (s ≫ f)
local notation "e" => arithmeticPointStalkIso («A» := A) s f (s ≫ f) rfl
local notation "lift" => arithmeticPointLift s f (s ≫ f) rfl
local notation "g" => pullbackLinearHom f F G

theorem pullbackLinearHom_fibre_eval (l : fibre (Ψ) (H)) (x : fibre (Ψ) F) :
    fibreHomMap FF FG (Φ) ((Φ).sheafFiber.map (g) ((e).inv.app (H) l)) ((e).inv.app F x) =
      (e).inv.app G (fibreHomMap F G (Ψ) l x) := by
  obtain ⟨U,v,l,x,rfl,rfl⟩ := commonGermRepresentatives (Ψ) (H) F l x
  rw [pullSection_germ f s (H),pullSection_germ f s F,fibreHomMap_apply_germs,
    pullSection_germ f s G]
  let W := (u).obj U
  let w := lift U v
  have nat := ConcreteCategory.congr_hom ((Φ).toPresheafFiber_naturality (g).hom W w) (pullSection f (H) U l)
  exact (congrArg (fun a ↦ fibreHomMap FF FG (Φ) a
      ((Φ).toPresheafFiber W w (FF).obj (pullSection f F U x))) nat).trans
    ((fibreHomMap_apply_germs (Φ) FF FG w _ _).trans
      (congrArg ((Φ).toPresheafFiber W w (FG).obj) (pullbackLinearHom_sections f F G U l x)))

/-- The comparison is invertible at a geometric point for every target
when the source is locally free with two basis sections. -/
theorem pullbackLinearHom_stalk (hF : F.IsLocallyConstantIn Y.smallEtaleTopology HasRankTwo) :
    IsIso ((Φ).sheafFiber.map (g)) := by
  let a := fibreHomIso F G (Ψ) hF
  let hFF := arithmeticPullback_locallyConstant A f F hF
  let b := fibreHomIso FF FG (Φ) hFF
  let c := ((e).app F).symm.homCongr ((e).app G).symm
  let v := (Φ).sheafFiber.map (g)
  let d := ((e).app (H)).symm
  have key (z : fibre (Ψ) (H)) : b.hom (v (d.hom z)) = c (a.hom z) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := ((e).app F).symm.toLinearEquiv.surjective y
    exact (pullbackLinearHom_fibre_eval f F G s z x).trans
      (congrArg (fun t ↦ (e).inv.app G (a.hom z t)) (Iso.inv_hom_id_apply ((e).app F) x).symm)
  apply (ConcreteCategory.isIso_iff_bijective v).mpr
  constructor
  · intro t t' eq
    obtain ⟨z,rfl⟩ := d.toLinearEquiv.surjective t
    obtain ⟨z',rfl⟩ := d.toLinearEquiv.surjective t'
    exact congrArg d.hom (a.toLinearEquiv.injective (c.injective
      ((key z).symm.trans ((congrArg b.hom eq).trans (key z')))))
  · intro t
    obtain ⟨a',ha'⟩ := c.surjective (b.hom t)
    obtain ⟨z,hz⟩ := a.toLinearEquiv.surjective a'
    exact ⟨d.hom z,b.toLinearEquiv.injective ((key z).trans ((congrArg c hz).trans ha'))⟩

def pullbackLinearHomIso (hF : F.IsLocallyConstantIn Y.smallEtaleTopology HasRankTwo) :
    FH ≅ linearHomSheaf FF FG := by
  have : IsIso (g) := (geometricStalks_conservative.isIso_iff _).mpr
    (fun x ↦ pullbackLinearHom_stalk f F G (geometricPoint x) hF)
  exact asIso (g)

def linearHomSheafCongr {E E' T T' : ModSheaf X R} (a : E ≅ E') (b : T ≅ T') :
    linearHomSheaf E T ≅ linearHomSheaf E' T' :=
  let p := linearHomRetract ⟨a.hom,a.inv,a.hom_inv_id⟩ ⟨b.hom,b.inv,b.hom_inv_id⟩
  let q := linearHomRetract ⟨a.inv,a.hom,a.inv_hom_id⟩ ⟨b.inv,b.hom,b.inv_hom_id⟩
  ⟨p.i,p.r,p.retract,q.retract⟩

end DimensionGrowth.EtaleLinearHom
