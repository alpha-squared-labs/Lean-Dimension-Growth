/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGaloisCover
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperBaseChangeFibre
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleSliceCohomology
import Mathlib.CategoryTheory.Filtered.Final
import TauCeti.CategoryTheory.Sites.Homology

/-! Finite Galois base changes computing a geometric higher-direct-image
stalk in SGA 7 I, Exp. I, 4.2(ii)(c). The transition morphisms are maps
of neighbourhoods preserving the chosen embedding in the separable closure. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K : Type) [Field K]
local notation "S" => Spec (CommRingCat.of K)
local notation "Ω" => SeparableClosure K
local notation "Φ" => Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))

/-- The finite Galois neighbourhoods inside the chosen separable closure,
with the canonical geometric lift in each. -/
abbrev pointedGalois : ObjectProperty (Φ).fiber.Elements := fun V ↦
  ∃ L : FiniteGaloisIntermediateField K Ω, V = Functor.elementsMk _ (galoisObject K L) (galoisPoint K L)

private theorem pointedGalois_refines (V : (Φ).fiber.Elements) :
    ∃ (W : (Φ).fiber.Elements) (_ : pointedGalois K W), Nonempty (W ⟶ V) := by
  obtain ⟨L,f,hf⟩ := exists_pointed_galois_neighbourhood K V.obj V.val
  exact ⟨_,⟨L,rfl⟩,⟨Functor.Elements.homMk f hf⟩⟩

instance pointedGalois_initial : (pointedGalois K).ι.Initial :=
  ((pointedGalois K).initial_ι_iff_of_isCofilteredOrEmpty).mpr (pointedGalois_refines K)

instance pointedGalois_cofiltered : IsCofiltered (pointedGalois K).FullSubcategory :=
  IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful (pointedGalois K).ι fun V ↦ by
    obtain ⟨W,hW,m⟩ := pointedGalois_refines K V
    exact ⟨⟨W,hW⟩,m⟩

variable {Λ : Type} [CommRing Λ] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K))
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} Λ))
local notation "M" => ModuleCat.{0} Λ
local notation "pf" => EtaleBaseChange.push f Λ

/-- Section cohomology of the base-changed test objects, with restrictions
induced from one resolution on the original scheme. -/
def fieldNeighbourhoodCohomology (q : ℕ) : (S).Etaleᵒᵖ ⥤ M :=
  let I := InjectiveResolution.of F
  let C := ((pf).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  (((sheafToPresheaf (S).smallEtaleTopology M).mapHomologicalComplex (ComplexShape.up ℕ)).obj C).homology q

/-- At the canonical neighbourhood of L, the stage is cohomology of the
étale test object X ×_K L, for the original coefficient sheaf on X. -/
def fieldNeighbourhoodSections (L : FiniteGaloisIntermediateField K Ω) (q : ℕ) :
    (fieldNeighbourhoodCohomology K f F q).obj (op (galoisObject K L)) ≅
      ((((sheafSections X.smallEtaleTopology M).obj (op ((etaleBaseChange f).obj (galoisObject K L)))).rightDerived q).obj F) := by
  let I := InjectiveResolution.of F
  let C := ((pf).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let D := ((sheafToPresheaf (S).smallEtaleTopology M).mapHomologicalComplex (ComplexShape.up ℕ)).obj C
  let E := (evaluation (S).Etaleᵒᵖ M).obj (op (galoisObject K L))
  let H := (sheafSections X.smallEtaleTopology M).obj (op ((etaleBaseChange f).obj (galoisObject K L)))
  exact ((D.sc q).mapHomologyIso E).symm ≪≫ (I.isoRightDerivedObj H q).symm

/-- Each finite Galois stage computes global cohomology of the scheme
over L with the actual inverse image of the original coefficient sheaf. -/
def finiteGaloisStageCohomology (L : FiniteGaloisIntermediateField K Ω) (q : ℕ) :
    let V := (etaleBaseChange f).obj (galoisObject K L)
    (fieldNeighbourhoodCohomology K f F q).obj (op (galoisObject K L)) ≅
      (((sheafSections V.left.smallEtaleTopology M).obj (op (baseObject V.left))).rightDerived q).obj
        ((arithmeticPullback V.hom M).obj F) :=
  fieldNeighbourhoodSections K f F L q ≪≫ EtaleSlice.etaleObjectCohomology _ F q

/-- The geometric stalk of R^q f_* is the filtered colimit over finite
Galois base changes, for every coefficient module sheaf and every q. -/
def finiteGaloisHigherPushStalk (q : ℕ) :
    (Φ).sheafFiber.obj (((pf).rightDerived q).obj F) ≅
      colimit ((pointedGalois K).ι.op ⋙ (Functor.Elements.π (Φ).fiber).op ⋙
        fieldNeighbourhoodCohomology K f F q) := by
  let I := InjectiveResolution.of F
  let C := ((pf).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  exact (Φ).sheafFiber.mapIso (I.isoRightDerivedObj (pf) q ≪≫
      ((S).smallEtaleTopology.homologyFunctorIsoSheafify M _ q).app C) ≪≫
    ((Φ).presheafToSheafCompSheafFiberIso _).app _ ≪≫
    (Functor.Final.colimitIso (pointedGalois K).ι.op ((Functor.Elements.π (Φ).fiber).op ⋙ fieldNeighbourhoodCohomology K f F q)).symm

end DimensionGrowth.EtaleField
