/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactSectionVanishing
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalkGalois

/-! Ordinary global sections of a locally constant étale module sheaf on a
preirreducible scheme are detected at any geometric point. Their germs are
fixed by every endomorphism of that site point. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

variable {S : Scheme.{0}} {R Ω : Type} [Ring R] [Field Ω] [IsSepClosed Ω]
  (F : Sheaf S.smallEtaleTopology (ModuleCat.{0} R)) (p : Spec (.of Ω) ⟶ S)
local notation "Φ" => Scheme.pointSmallEtale p

def globalSectionGerm : F.obj.obj (op (baseObject S)) ⟶ (Φ).sheafFiber.obj F :=
  (Φ).toPresheafFiber (baseObject S) (Over.homMk p (Category.comp_id _)) F.obj

/-- A global section has the same germ after applying any endomorphism of
the site point, since there is a unique lift to the terminal étale object. -/
theorem globalSectionGerm_fixed (u : (Φ) ⟶ (Φ)) (s : F.obj.obj (op (baseObject S))) :
    u.sheafFiber.app F (globalSectionGerm F p s) = globalSectionGerm F p s := by
  let b : (Φ).fiber.obj (baseObject S) := Over.homMk p (Category.comp_id _)
  have hb : u.hom.app _ b = b := by
    apply Over.OverMorphism.ext
    exact (Category.comp_id _).symm.trans (Over.w (u.hom.app _ b))
  exact (ConcreteCategory.congr_hom (AffineEtaleStalk.pointMap_germ u F.obj (baseObject S) b) s).trans
    (congrArg (fun y ↦ (Φ).toPresheafFiber (baseObject S) y F.obj s) hb)

/-- A zero germ gives a nonempty étale neighbourhood of vanishing.
Local constancy propagates that vanishing to every point. -/
theorem globalSectionGerm_injective [PreirreducibleSpace S] {P : ObjectProperty (ModuleCat.{0} R)}
    (lisse : F.IsLocallyConstantIn S.smallEtaleTopology P) :
    Function.Injective (globalSectionGerm F p) := by
  intro s t eq
  let b : (Φ).fiber.obj (baseObject S) := Over.homMk p (Category.comp_id _)
  have h : (Φ).toPresheafFiber (baseObject S) b F.obj (s-t) =
      (Φ).toPresheafFiber (baseObject S) b F.obj 0 := by
    change globalSectionGerm F p (s-t) = globalSectionGerm F p 0
    rw [map_sub, eq, sub_self, map_zero]
  obtain ⟨V,f,v,_,hf⟩ := ((Φ).toPresheafFiber_eq_iff' (baseObject S) b (s-t) 0).mp h
  let : Nonempty V.left := ⟨(Scheme.pointSmallEtaleFiberObjToPreimage p rfl v).val⟩
  have hv : F.obj.map (toBase V).op (s-t) = 0 := by
    simpa only [eq_toBase f, map_zero] using hf
  have hz := restrict_eq_zero_of_neighbourhood F (baseObject S)
    ((F.isLocallyConstantIn_iff P).mp lisse _) (s-t) hv
  have id : toBase (baseObject S) = 𝟙 _ := (eq_toBase _).symm
  apply sub_eq_zero.mp
  simpa [id] using hz

/-- The geometric fibre of a constant coefficient module. -/
def constantModuleGerm (N : ModuleCat.{0} R) :
    (Φ).sheafFiber.obj ((constantSheaf S.smallEtaleTopology (ModuleCat R)).obj N) ≅ N :=
  (Φ).sheafFiberConstantSheafIso N

theorem constantModuleGerm_pointMap (u : (Φ) ⟶ (Φ)) (N : ModuleCat.{0} R) :
    u.sheafFiber.app ((constantSheaf S.smallEtaleTopology (ModuleCat R)).obj N) = 𝟙 _ := by
  let P := (Functor.const S.Etaleᵒᵖ).obj N
  have h : u.presheafFiber.app P = 𝟙 _ := by
    apply (Φ).presheafFiber_hom_ext
    intro X x
    rw [AffineEtaleStalk.pointMap_germ,Category.comp_id]
    exact ((Φ).presheafFiberConstIso_inv N X (u.hom.app X x)).symm.trans
      ((Φ).presheafFiberConstIso_inv N X x)
  apply (cancel_mono (((Φ).presheafToSheafCompSheafFiberIso (ModuleCat R)).hom.app P)).mp
  rw [Category.id_comp]
  exact (AffineEtaleStalk.sheafifyFibre_pointMap u P).trans (by rw [h,Category.comp_id])

/-- The germ of an actual global sheaf map to a constant module is a
Galois-invariant functional on the source stalk. -/
theorem globalFunctionalGerm_fixed {N : ModuleCat.{0} R}
    (a : F ⟶ (constantSheaf S.smallEtaleTopology (ModuleCat R)).obj N)
    (u : (Φ) ⟶ (Φ)) (x : ↑((Φ).sheafFiber.obj F)) :
    (constantModuleGerm p N).hom ((Φ).sheafFiber.map a (u.sheafFiber.app F x)) =
      (constantModuleGerm p N).hom ((Φ).sheafFiber.map a x) := by
  have eq := u.sheafFiber.naturality a
  rw [constantModuleGerm_pointMap p u N, Category.comp_id] at eq
  exact congrArg (fun w ↦ (constantModuleGerm p N).hom w) (ConcreteCategory.congr_hom eq.symm x)

end DimensionGrowth.EtaleCompactSections
