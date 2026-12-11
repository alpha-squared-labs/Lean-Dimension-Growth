/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomCoefficientStalk
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Sites.Point.IsMonoidalW
public import TauCeti.CategoryTheory.Sites.Point.Monoidal

/-! Evaluation of the actual internal linear Hom is a morphism out of
the sheafified tensor product. Currying a sectionwise pairing produces a
map to this same Hom, with its prescribed action on local sections. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory
open scoped TensorProduct
namespace DimensionGrowth.EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Scheme.{0}} {R : Type} [CommRing R]
local notation "J" => S.smallEtaleTopology
local notation "A" => ModuleCat.{0} R
instance etaleModuleMonoidalW : (S.smallEtaleTopology.W («A» := ModuleCat.{0} R)).IsMonoidal :=
  (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).isMonoidal_W _
attribute [local instance] Sheaf.monoidalCategory

variable (F G : ModSheaf S R)
local notation "H" => linearHomSheaf F G

theorem localEvaluation_restrict {U V : S.Etale} (i : V ⟶ U)
    (l : smallSection F G U) (x : F.obj.obj (op U)) :
    evaluateLocal F G V (F.obj.map i.op x) ((H).obj.map i.op l) =
      G.obj.map i.op (evaluateLocal F G U x l) := by
  let h := sectionsEquiv F G U l
  let a : (Over.map i).obj (Over.mk (𝟙 V)) ⟶ Over.mk (𝟙 U) := Over.homMk i
  change ((sectionsEquiv F G V ((sectionsEquiv F G V).symm (restrictLinear F G i h))).hom.app
    (op (Over.mk (𝟙 V)))) _ = _
  rw [LinearEquiv.apply_symm_apply]
  exact h.hom.naturality_apply a.op x

def localEvaluationLinear (U : S.Etale) : smallSection F G U →ₗ[R] (F.obj.obj (op U) →ₗ[R] G.obj.obj (op U)) where
  toFun l := ((sectionsEquiv F G U l).hom.app (op (Over.mk (𝟙 U)))).hom
  map_add' l m := LinearMap.ext (fun x ↦ (evaluateLocal F G U x).map_add l m)
  map_smul' r l := LinearMap.ext (fun x ↦ (evaluateLocal F G U x).map_smul r l)

def evaluationPresheaf : (H).obj ⊗ F.obj ⟶ G.obj where
  app U := ModuleCat.ofHom (TensorProduct.lift (localEvaluationLinear F G U.unop))
  naturality _ _ i := ModuleCat.MonoidalCategory.tensor_ext (fun l x ↦ localEvaluation_restrict F G i.unop l x)

variable {E T N : ModSheaf S R}

/-- Descend a morphism from the sectionwise tensor product by sheafification. -/
def tensorDesc (b : E.obj ⊗ T.obj ⟶ N.obj) : E ⊗ T ⟶ N :=
  let e := (Functor.Monoidal.μIso (presheafToSheaf J A) E.obj T.obj).symm ≪≫
    ((sheafificationIso E).symm ⊗ᵢ (sheafificationIso T).symm)
  e.inv ≫ ((sheafificationAdjunction J A).homEquiv _ N).symm b

theorem tensorDesc_onSections (b : E.obj ⊗ T.obj ⟶ N.obj) :
    Sheaf.toTensorObj E T ≫ (tensorDesc b).hom = b := by
  let e := (Functor.Monoidal.μIso (presheafToSheaf J A) E.obj T.obj).symm ≪≫
    ((sheafificationIso E).symm ⊗ᵢ (sheafificationIso T).symm)
  let a := (sheafificationAdjunction J A).homEquiv (E.obj ⊗ T.obj) N
  rw [Sheaf.toTensorObj_def]
  change (toSheafify J _ ≫ e.hom.hom) ≫ (e.inv ≫ a.symm b).hom = _
  rw [Category.assoc]
  exact (congrArg (fun z ↦ toSheafify J (E.obj ⊗ T.obj) ≫ z.hom) (e.hom_inv_id_assoc (a.symm b))).trans
    (a.apply_symm_apply b)

def tensorEvaluation : (H) ⊗ F ⟶ G := tensorDesc (evaluationPresheaf F G)

theorem tensorEvaluation_onSections (U : S.Etale) (l : smallSection F G U) (x : F.obj.obj (op U)) :
    (tensorEvaluation F G).hom.app (op U) ((Sheaf.toTensorObj (H) F).app (op U) (l ⊗ₜ[R] x)) =
      evaluateLocal F G U x l :=
  ConcreteCategory.congr_hom (congr_app (tensorDesc_onSections (evaluationPresheaf F G)) (op U)) _

variable (b : E.obj ⊗ T.obj ⟶ N.obj)

private theorem pairing_restrict {U V : S.Etale} (i : V ⟶ U) (s : E.obj.obj (op U)) (x : T.obj.obj (op U)) :
    b.app (op V) (E.obj.map i.op s ⊗ₜ[R] T.obj.map i.op x) =
      N.obj.map i.op (b.app (op U) (s ⊗ₜ[R] x)) :=
  b.naturality_apply i.op (s ⊗ₜ[R] x)

def curryLocal (U : S.Etale) (s : E.obj.obj (op U)) : localMaps T N U where
  hom := {
    app W := ModuleCat.ofHom ((b.app (op W.unop.left)).hom.comp
      (TensorProduct.mk R _ _ (E.obj.map W.unop.hom.op s)))
    naturality := by
      intro W V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have h : E.obj.map V.unop.hom.op s =
          E.obj.map i.unop.left.op (E.obj.map W.unop.hom.op s) := by
        rw [← Functor.map_comp_apply,← op_comp,Over.w i.unop]
      change b.app (op V.unop.left) (_ ⊗ₜ[R] _) = _
      rw [h]
      exact pairing_restrict b i.unop.left _ x }

def curryLocalLinear (U : S.Etale) : E.obj.obj (op U) →ₗ[R] localMaps T N U where
  toFun := curryLocal b U
  map_add' s t := by
    apply Sheaf.hom_ext
    ext W x
    change b.app _ (E.obj.map _ (s+t) ⊗ₜ[R] x) = b.app _ (_ ⊗ₜ[R] x) + b.app _ (_ ⊗ₜ[R] x)
    rw [map_add,TensorProduct.add_tmul,map_add]
    rfl
  map_smul' r s := by
    apply Sheaf.hom_ext
    ext W x
    change b.app _ (E.obj.map _ (r • s) ⊗ₜ[R] x) = r • b.app _ (_ ⊗ₜ[R] x)
    rw [map_smul,← TensorProduct.smul_tmul',map_smul]
    rfl

def curryPairing : E ⟶ linearHomSheaf T N where
  hom := {
    app U := ModuleCat.ofHom ((sectionsEquiv T N U.unop).symm.toLinearMap.comp (curryLocalLinear b U.unop))
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      apply (sectionsEquiv T N V.unop).injective
      change (sectionsEquiv T N V.unop) ((sectionsEquiv T N V.unop).symm (curryLocal b _ (E.obj.map i s))) =
        (sectionsEquiv T N V.unop) ((sectionsEquiv T N V.unop).symm (restrictLinear T N i.unop
          ((sectionsEquiv T N U.unop) ((sectionsEquiv T N U.unop).symm (curryLocal b _ s)))))
      simp only [LinearEquiv.apply_symm_apply]
      apply Sheaf.hom_ext
      ext W x
      change b.app _ (E.obj.map W.unop.hom.op (E.obj.map i s) ⊗ₜ[R] x) =
        b.app _ (E.obj.map (W.unop.hom ≫ i.unop).op s ⊗ₜ[R] x)
      rw [op_comp,Functor.map_comp_apply]
      rfl }

theorem curryPairing_evaluate (U : S.Etale) (s : E.obj.obj (op U)) (x : T.obj.obj (op U)) :
    evaluateLocal T N U x ((curryPairing b).hom.app (op U) s) = b.app (op U) (s ⊗ₜ[R] x) := by
  change ((sectionsEquiv T N U ((sectionsEquiv T N U).symm (curryLocal b U s))).hom.app
    (op (Over.mk (𝟙 U)))) x = _
  rw [LinearEquiv.apply_symm_apply]
  change b.app (op U) (E.obj.map (𝟙 U).op s ⊗ₜ[R] x) = _
  rw [op_id,E.obj.map_id]
  rfl

end DimensionGrowth.EtaleLinearHom
