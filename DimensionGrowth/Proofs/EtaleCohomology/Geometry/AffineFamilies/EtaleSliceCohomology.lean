/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperBaseChangeFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtalePermutationSchemeDirectImage
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Limits.IsConnected
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
/-! Localization of module-sheaf cohomology at an étale object. The
left adjoint to restriction is computed before sheafification by direct
sums over arrows to that object. Consequently restriction carries an
injective resolution to an injective resolution on the covering scheme. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleSlice
set_option quotPrecheck false
section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {C : Type u} [Category.{0} C] (U T : C)
private abbrev index := CostructuredArrow (Over.forget U).op (op T)
private def liftIndex : Discrete (T ⟶ U) ⥤ index U T :=
  Discrete.functor fun h ↦ CostructuredArrow.mk (Y := op (Over.mk h)) (𝟙 (op T))
private def component (z : index U T) : T ⟶ U := z.hom.unop ≫ z.left.unop.hom
private def toLift (z : index U T) : z ⟶ (liftIndex U T).obj ⟨component U T z⟩ :=
  CostructuredArrow.homMk (Over.homMk z.hom.unop rfl).op (by simp [liftIndex])
private theorem lift_eq {z : index U T} {i : Discrete (T ⟶ U)}
    (a : z ⟶ (liftIndex U T).obj i) : component U T z = i.as := by
  have w := congrArg Quiver.Hom.unop (CostructuredArrow.w a)
  have w' : a.left.unop.left = z.hom.unop := by simpa [liftIndex] using w
  unfold component
  rw [← w']
  exact Over.w a.left.unop

private theorem lift_unique {z : index U T} {i : Discrete (T ⟶ U)}
    (a b : z ⟶ (liftIndex U T).obj i) : a = b := by
  apply CostructuredArrow.hom_ext
  apply Quiver.Hom.unop_inj
  apply Over.OverMorphism.ext
  simpa [liftIndex] using (congrArg Quiver.Hom.unop (CostructuredArrow.w a)).trans
    (congrArg Quiver.Hom.unop (CostructuredArrow.w b)).symm

/-- The factorizations of a fixed arrow have the identity factorization as terminal object. -/
private instance lift_final : (liftIndex U T).Final where
  out z := by
    let x : StructuredArrow z (liftIndex U T) := StructuredArrow.mk (toLift U T z)
    apply isConnected_of_isInitial _ (x := x)
    exact IsInitial.ofUniqueHom (fun a ↦ StructuredArrow.homMk
      (eqToHom (Discrete.ext (lift_eq U T a.hom))) (lift_unique U T _ _))
      (fun _ _ ↦ by ext; apply Subsingleton.elim)

/-- The left Kan extension along a slice forgetful functor needs only
coproducts indexed by arrows to the slice object. -/
theorem overForget_indexColimits (D : Type*) [Category D] [HasCoproducts.{0} D] (V : Cᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow (Over.forget U).op V) D :=
  Functor.Final.hasColimitsOfShape_of_final (liftIndex U V.unop)

variable (Λ : Type) [CommRing Λ]
private instance indexColimits (V : Cᵒᵖ) :
    HasColimitsOfShape (CostructuredArrow (Over.forget U).op V) (ModuleCat.{0} Λ) :=
  overForget_indexColimits U _ V

local notation "M" => ModuleCat.{0} Λ

private instance indexExactMono (V : Cᵒᵖ) :
    (colim : (CostructuredArrow (Over.forget U).op V ⥤ M) ⥤ M).PreservesMonomorphisms := by
  apply Functor.PreservesMonomorphisms.of_iso (Functor.Final.colimIso (liftIndex U V.unop))

private def lanEvaluation (T : Cᵒᵖ) :
    (Over.forget U).op.lan ⋙ (evaluation Cᵒᵖ M).obj T ≅
      (Functor.whiskeringLeft _ _ M).obj (CostructuredArrow.proj (Over.forget U).op T) ⋙ colim := by
  let L := (Over.forget U).op
  refine NatIso.ofComponents (fun G ↦ L.leftKanExtensionObjIsoColimit G T) ?_
  intro G₁ G₂ φ
  apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit L G₁ T).hom_ext
  intro z
  have a := congr_app (L.lanUnit.naturality φ) z.left
  dsimp at a ⊢
  simp only [Functor.lan, Functor.lanUnit] at a ⊢
  rw [Category.assoc, NatTrans.naturality_assoc, ← reassoc_of% a,
    L.ι_leftKanExtensionObjIsoColimit_hom, Category.assoc, L.ι_leftKanExtensionObjIsoColimit_hom_assoc, ι_colimMap]
  rfl

private instance lanMono : ((Over.forget U).op.lan (H := M)).PreservesMonomorphisms where
  preserves f _ := by
    apply (NatTrans.mono_iff_mono_app _).mpr
    intro T
    let E := (evaluation Cᵒᵖ M).obj T
    have : ((Over.forget U).op.lan ⋙ E).PreservesMonomorphisms :=
      Functor.PreservesMonomorphisms.of_iso (lanEvaluation U Λ T).symm
    exact (((Over.forget U).op.lan ⋙ E).map_mono f)

variable (J : GrothendieckTopology C) [HasSheafify J (ModuleCat.{0} Λ)]
/-- Restriction to the slice site preserves injective module sheaves. -/
theorem restriction_preservesInjectives : (J.overPullback M U).PreservesInjectiveObjects := by
  let adj := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Over.forget U) M (J.over U) J
  let L := Functor.sheafPullbackConstruction.sheafPullback (Over.forget U) M (J.over U) J
  have : L.PreservesMonomorphisms := inferInstanceAs
    (sheafToPresheaf (J.over U) M ⋙ (Over.forget U).op.lan ⋙ presheafToSheaf J M).PreservesMonomorphisms
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
end
open AlgebraicGeometry HomologicalComplex DimensionGrowth.EtaleCompactSections
section
attribute [local instance] DimensionGrowth.ArtinSchreierTwist.sliceDense DimensionGrowth.ArtinSchreierTwist.sliceSheafify
variable {S : Scheme.{0}} (V : S.Etale) {Λ : Type} [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
local notation "R" => S.smallEtaleTopology.overPullback M V ⋙ (sliceSheafEquiv M V).functor
local notation "Γ" => (sheafSections V.left.smallEtaleTopology M).obj (op (baseObject V.left))
local notation "ΓV" => (sheafSections S.smallEtaleTopology M).obj (op V)

/-- Cohomology on an étale test object computes the derived sections of
the restricted sheaf, naturally in every coefficient morphism. -/
def etaleObjectCohomologyNat (q : ℕ) :
    (ΓV).rightDerived q ≅ arithmeticPullback V.hom M ⋙ (Γ).rightDerived q := by
  let P := R
  have : (S.smallEtaleTopology.overPullback M V).PreservesInjectiveObjects :=
    restriction_preservesInjectives V Λ S.smallEtaleTopology
  have : P.PreservesInjectiveObjects := inferInstanceAs (R).PreservesInjectiveObjects
  have : P.Additive := ⟨rfl⟩
  have : PreservesLimitsOfSize.{0,0} (sliceSheafEquiv M V).functor :=
    (sliceSheafEquiv M V).symm.toAdjunction.rightAdjoint_preservesLimits
  have : PreservesFiniteLimits P := inferInstanceAs (PreservesFiniteLimits (R))
  have : PreservesColimitsOfSize.{0,0} (S.smallEtaleTopology.overPullback M V) :=
    (coverRestrictionAdjunction M V).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits P := inferInstanceAs (PreservesFiniteColimits (R))
  let I := fun (F : Sheaf S.smallEtaleTopology M) ↦ InjectiveResolution.of F
  let J := fun (F : Sheaf S.smallEtaleTopology M) ↦ (show InjectiveResolution (P.obj F) from
    { cocomplex := (P.mapHomologicalComplex _).obj (I F).cocomplex
      injective n := P.injective_obj ((I F).cocomplex.X n)
      ι := (singleMapHomologicalComplex P _ _).inv.app F ≫ (P.mapHomologicalComplex _).map (I F).ι })
  let W := (DimensionGrowth.ArtinSchreierTwist.sliceEquiv V).inverse.obj (baseObject V.left)
  let e : W.left ≅ V := MorphismProperty.Over.isoMk (Iso.refl _) rfl
  let h : ΓV ≅ P ⋙ Γ := (sheafSections S.smallEtaleTopology M).mapIso e.op
  let e' := arithmeticPullbackOverIso M V
  let α := NatIso.mapHomologicalComplex h (.up ℕ)
  let cmp := fun F ↦ (I F).isoRightDerivedObj (ΓV) q ≪≫
    (homologyFunctor _ _ q).mapIso (α.app (I F).cocomplex) ≪≫
    ((J F).isoRightDerivedObj (Γ) q).symm
  refine (NatIso.ofComponents cmp ?_) ≪≫ Functor.isoWhiskerRight e'.symm ((Γ).rightDerived q)
  intro F F' f
  let d := InjectiveResolution.desc f (I F') (I F)
  have w := InjectiveResolution.desc_commutes_zero f (I F') (I F)
  let v := (P.mapHomologicalComplex _).map d
  have h1 := InjectiveResolution.isoRightDerivedObj_hom_naturality f (I F) (I F') d w (ΓV) q
  have hv : (J F).ι.f 0 ≫ v.f 0 = P.map f ≫ (J F').ι.f 0 := by
    have eq : (J F).ι ≫ v = (CochainComplex.single₀ _).map (P.map f) ≫ (J F').ι := by
      change ((_ ≫ _) ≫ _) = _ ≫ _ ≫ _
      rw [Category.assoc, ← Functor.map_comp, InjectiveResolution.desc_commutes,
        Functor.map_comp]
      exact ((singleMapHomologicalComplex P _ _).inv.naturality_assoc f _).symm
    simpa only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] using
      congrArg (fun a ↦ a.f 0) eq
  let H := homologyFunctor (ModuleCat Λ) (.up ℕ) q
  have c₁ : CommSq (((ΓV).rightDerived q).map f) ((I F).isoRightDerivedObj (ΓV) q).hom
      ((I F').isoRightDerivedObj (ΓV) q).hom (H.map (((ΓV).mapHomologicalComplex _).map d)) := ⟨h1⟩
  have c₂ : CommSq (H.map (((ΓV).mapHomologicalComplex _).map d)) (H.map (α.hom.app (I F).cocomplex))
      (H.map (α.hom.app (I F').cocomplex)) (H.map (((Γ).mapHomologicalComplex _).map v)) := by
    constructor
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map (α.hom.naturality d)
  have c₃ : CommSq (H.map (((Γ).mapHomologicalComplex _).map v)) ((J F).isoRightDerivedObj (Γ) q).inv
      ((J F').isoRightDerivedObj (Γ) q).inv (((Γ).rightDerived q).map (P.map f)) :=
    ⟨(InjectiveResolution.isoRightDerivedObj_inv_naturality (P.map f) (J F) (J F') v hv (Γ) q).symm⟩
  exact (c₁.vert_comp (c₂.vert_comp c₃)).w


/-- Objectwise version of the natural comparison on an étale test object. -/
def etaleObjectCohomology (F : Sheaf S.smallEtaleTopology (ModuleCat.{0} Λ)) (q : ℕ) :
    ((ΓV).rightDerived q).obj F ≅ ((Γ).rightDerived q).obj ((arithmeticPullback V.hom M).obj F) :=
  (etaleObjectCohomologyNat V q).app F

end
end DimensionGrowth.EtaleSlice
