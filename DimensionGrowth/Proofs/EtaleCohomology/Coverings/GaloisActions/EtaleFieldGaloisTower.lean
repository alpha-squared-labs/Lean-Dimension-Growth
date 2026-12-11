/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGaloisStalk
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import TauCeti.CategoryTheory.Comma.Over
/-! The finite Galois fields in a chosen separable closure form an
ordered system. Its spectra base changed to X have limit X over the
separable closure. The same ordering computes the geometric stalk
of every higher direct image in SGA 7 I, Exp. I, 4.2(ii)(c). -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [Field K]
local notation "Ω" => SeparableClosure K
local notation "I" => FiniteGaloisIntermediateField K Ω
local notation "S" => Spec (CommRingCat.of K)
def galoisRingDiagram : I ⥤ CommRingCat.{0} where
  obj L := .of L
  map {L N} h := CommRingCat.ofHom (IntermediateField.inclusion (show L.toIntermediateField ≤ N.toIntermediateField from h.le)).toRingHom

def galoisRingCocone : Cocone (galoisRingDiagram K) where
  pt := .of Ω
  ι.app L := CommRingCat.ofHom L.toIntermediateField.val.toRingHom

/-- The inclusions exhibit the separable closure as the union of its finite Galois subfields. -/
def galoisRingIsColimit : IsColimit (galoisRingCocone K) := by
  have : IsFiltered I := inferInstance
  apply isColimitOfReflects (forget CommRingCat.{0})
  apply Types.FilteredColimit.isColimitOf'
  · intro (x : Ω)
    let L := FiniteGaloisIntermediateField.adjoin K ({x} : Set Ω)
    exact ⟨L,⟨x,FiniteGaloisIntermediateField.subset_adjoin K _ (Set.mem_singleton x)⟩,rfl⟩
  · intro L x y e
    refine ⟨L,𝟙 L,?_⟩
    exact Subtype.ext e

abbrev galoisSpecDiagram := (galoisRingDiagram K).op ⋙ Scheme.Spec
abbrev galoisSpecCone := Scheme.Spec.mapCone (galoisRingCocone K).op
def galoisGroundMap : galoisSpecDiagram K ⟶ (Functor.const Iᵒᵖ).obj S where
  app L := Spec.map (CommRingCat.ofHom (algebraMap K L.unop))
  naturality {N L} h := by
    change Spec.map _ ≫ Spec.map _ = _ ≫ 𝟙 _
    rw [Category.comp_id,← Spec.map_comp]
    rfl
theorem galoisSpecCone_fac (L : Iᵒᵖ) : (galoisSpecCone K).π.app L ≫ (galoisGroundMap K).app L =
    Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  rfl

def finiteGaloisTower : Iᵒᵖ ⥤ Over S := Over.lift (galoisSpecDiagram K) (galoisGroundMap K)
def finiteGaloisCone : Cone (finiteGaloisTower K) := Over.liftCone _ _ (galoisSpecCone K) _ (galoisSpecCone_fac K)

def finiteGaloisIsLimit : IsLimit (finiteGaloisCone K) :=
  Over.isLimitLiftCone _ _ (galoisSpecCone K) _ (galoisSpecCone_fac K)
    (isLimitOfPreserves Scheme.Spec (galoisRingIsColimit K).op)

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
def geometricFibreTower : Iᵒᵖ ⥤ Scheme.{0} := finiteGaloisTower K ⋙ Over.pullback f ⋙ Over.forget X
def geometricFibreCone : Cone (geometricFibreTower K f) :=
  (Over.pullback f ⋙ Over.forget X).mapCone (finiteGaloisCone K)
/-- This scheme limit is taken after base change by an arbitrary X → Spec K. -/
def geometricFibreIsLimit : IsLimit (geometricFibreCone K f) :=
  isLimitOfPreserves (Over.pullback f ⋙ Over.forget X) (finiteGaloisIsLimit K)

theorem geometricFibreCone_pt : (geometricFibreCone K f).pt =
    pullback (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) f := rfl
theorem geometricFibreTower_obj (L : I) : (geometricFibreTower K f).obj (op L) =
    ((etaleBaseChange f).obj (galoisObject K L)).left := rfl

instance geometricFibreTower_affine {i j : Iᵒᵖ} (a : i ⟶ j) :
    IsAffineHom ((geometricFibreTower K f).map a) := by
  let r := (finiteGaloisTower K).map a
  have : IsAffineHom r.left := inferInstanceAs (IsAffineHom (Spec.map ((galoisRingDiagram K).map a.unop)))
  exact MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left f r).flip this
instance geometricFibreTower_obj_affine [IsAffine X] (i : Iᵒᵖ) :
    IsAffine ((geometricFibreTower K f).obj i) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap K i.unop))
  have : IsAffineHom g := inferInstanceAs (IsAffineHom (Spec.map _))
  have : IsAffineHom (pullback.snd g f) := MorphismProperty.pullback_snd g f this
  exact isAffine_of_isAffineHom (pullback.snd g f)

local notation "c" => geometricFibreCone K f
local notation "D" => geometricFibreTower K f
instance geometricFibreCone_surjective (i : Iᵒᵖ) : Surjective ((c).π.app i) := by
  let g := (finiteGaloisCone K).π.app i
  have h : Surjective g.left := ⟨fun x ↦ ⟨(default : Spec (.of (SeparableClosure K))),
    Subsingleton.elim (α := Spec (.of i.unop)) _ x⟩⟩
  exact MorphismProperty.of_isPullback (Over.isPullback_pullback_map_left f g).flip h

/-- An étale family on a test scheme over a finite Galois stage covers
if and only if the family pulled back to the separable closure covers. -/
theorem geometricFibreCover_iff (i : Iᵒᵖ) {T : Scheme.{0}} (u : T ⟶ (D).obj i)
    {ι : Type*} {V : ι → Scheme.{0}} (v : ∀ a, V a ⟶ T) :
    (⋃ a, Set.range (pullback.snd (v a) (pullback.snd ((c).π.app i) u))) = Set.univ ↔
      (⋃ a, Set.range (v a)) = Set.univ := by
  let h := pullback.snd ((c).π.app i) u
  have : Surjective h := MorphismProperty.pullback_snd _ _ (geometricFibreCone_surjective K f i)
  simp only [Scheme.Pullback.range_snd,← Set.preimage_iUnion]
  rw [Set.preimage_eq_univ_iff, h.surjective.range_eq]
  exact Set.univ_subset_iff

local notation "Φ" => Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
abbrev galoisPointedStage (i : Iᵒᵖ) : (pointedGalois K).FullSubcategory :=
  ⟨Functor.elementsMk _ (galoisObject K i.unop) (galoisPoint K i.unop),⟨i.unop,rfl⟩⟩

theorem galoisPointedHom_apply {i j : Iᵒᵖ} (g : galoisPointedStage K i ⟶ galoisPointedStage K j) (x : j.unop) :
    (((Spec.preimage g.hom.hom.left).hom x : i.unop) : Ω) = (x : Ω) := by
  have h := congrArg Over.Hom.left g.hom.map_val
  change Spec.map (CommRingCat.ofHom (algebraMap i.unop Ω)) ≫ g.hom.hom.left =
    Spec.map (CommRingCat.ofHom (algebraMap j.unop Ω)) at h
  have a := congrArg (fun f ↦ (Spec.preimage f).hom x) h
  rw [Spec.preimage_comp,Spec.preimage_map,Spec.preimage_map] at a
  exact a

theorem galoisPointedHom_unique {i j : Iᵒᵖ} (a b : galoisPointedStage K i ⟶ galoisPointedStage K j) : a = b := by
  apply ObjectProperty.hom_ext
  apply Functor.Elements.Hom.ext
  apply MorphismProperty.Over.Hom.ext
  rw [← Spec.map_preimage a.hom.hom.left,← Spec.map_preimage b.hom.hom.left]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact Subtype.ext ((galoisPointedHom_apply K a x).trans (galoisPointedHom_apply K b x).symm)

/-- The canonical embedding supplies the pointing on each Galois neighbourhood. -/
def orderedGalois : Iᵒᵖ ⥤ (pointedGalois K).FullSubcategory where
  obj := galoisPointedStage K
  map {i j} a := ObjectProperty.homMk (Functor.Elements.homMk
    (MorphismProperty.Over.homMk ((finiteGaloisTower K).map a).left (Over.w _)) (by
      apply Over.OverMorphism.ext
      change Spec.map _ ≫ Spec.map _ = _
      rw [← Spec.map_comp]
      rfl))
  map_id _ := galoisPointedHom_unique K _ _
  map_comp _ _ := galoisPointedHom_unique K _ _

instance orderedGalois_full : (orderedGalois K).Full where
  map_surjective {i j} f := by
    have inc : j.unop ≤ i.unop := by
      intro x hx
      have e : _ = x := galoisPointedHom_apply K f ⟨x,hx⟩
      rw [← e]
      exact Subtype.prop _
    exact ⟨(homOfLE inc).op,galoisPointedHom_unique K _ _⟩

instance orderedGalois_faithful : (orderedGalois K).Faithful where
  map_injective _ := Subsingleton.elim _ _

instance orderedGalois_equivalence : (orderedGalois K).IsEquivalence := by
  have : (orderedGalois K).EssSurj := ⟨fun V ↦ by
    obtain ⟨L,e⟩ := V.property
    refine ⟨op L,⟨eqToIso ?_⟩⟩
    exact ObjectProperty.FullSubcategory.ext e.symm⟩
  exact {}

/-- The ordered diagram whose objects have cohomology on X_L. -/
def finiteGaloisCohomologyDiagram {Λ : Type} [CommRing Λ]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ)) (q : ℕ) : I ⥤ ModuleCat.{0} Λ :=
  (orderedGalois K).rightOp ⋙ (pointedGalois K).ι.op ⋙ (Functor.Elements.π (Φ).fiber).op ⋙
    fieldNeighbourhoodCohomology K f F q

def orderedStageCohomology {Λ : Type} [CommRing Λ]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ)) (q : ℕ) (L : I) :
    let V := (etaleBaseChange f).obj (galoisObject K L)
    (finiteGaloisCohomologyDiagram K f F q).obj L ≅
      (((sheafSections V.left.smallEtaleTopology (ModuleCat.{0} Λ)).obj (op (baseObject V.left))).rightDerived q).obj
        ((arithmeticPullback V.hom (ModuleCat.{0} Λ)).obj F) :=
  finiteGaloisStageCohomology K f F L q

/-- The geometric stalk of the higher direct image, indexed by inclusions of fields. -/
def finiteGaloisCohomologyColimit {Λ : Type} [CommRing Λ]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ)) (q : ℕ) :
    (Φ).sheafFiber.obj (((EtaleBaseChange.push f Λ).rightDerived q).obj F) ≅
      colimit (finiteGaloisCohomologyDiagram K f F q) :=
  finiteGaloisHigherPushStalk K f F q ≪≫
    (Functor.Final.colimitIso (orderedGalois K).rightOp _).symm

end DimensionGrowth.EtaleField
