/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictLocalNeighbourhoodLimit
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleSliceCohomology
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import TauCeti.CategoryTheory.Sites.Homology

/-! Cohomology on pointed affine étale neighbourhoods of a geometric point.
The pullback of a neighbourhood to the source of the morphism can be nonaffine. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
namespace DimensionGrowth.EtaleBaseChange
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X S : Scheme.{0}} (f : X ⟶ S) {R : Type} [CommRing R]
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
local notation "M" => ModuleCat.{0} R

/-- Presheaf of cohomology on base changes to étale test objects. One resolution
on the source gives the transition maps for all test objects at once. -/
def higherSectionPresheaf (q : ℕ) : S.Etaleᵒᵖ ⥤ M :=
  let I := InjectiveResolution.of F
  let C := ((push f R).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  (((sheafToPresheaf S.smallEtaleTopology M).mapHomologicalComplex _).obj C).homology q

/-- Evaluation at a test object is derived sections over its inverse image. -/
def higherSectionEvaluation (W : S.Etale) (q : ℕ) :
    (higherSectionPresheaf f F q).obj (op W) ≅
      (((sheafSections X.smallEtaleTopology M).obj (op ((etaleBaseChange f).obj W))).rightDerived q).obj F := by
  let I := InjectiveResolution.of F
  let C := ((push f R).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let D := ((sheafToPresheaf S.smallEtaleTopology M).mapHomologicalComplex _).obj C
  let E := (evaluation S.Etaleᵒᵖ M).obj (op W)
  let H := (sheafSections X.smallEtaleTopology M).obj (op ((etaleBaseChange f).obj W))
  exact ((D.sc q).mapHomologyIso E).symm ≪≫ (I.isoRightDerivedObj H q).symm

/-- Pullback along a refinement acts by the right-derived restriction of
sections on the inverse images of the two test objects. -/
theorem higherSectionEvaluation_naturality {V W : S.Etale} (v : V ⟶ W) (q : ℕ) :
    (higherSectionPresheaf f F q).map v.op ≫ (higherSectionEvaluation f F V q).hom =
      (higherSectionEvaluation f F W q).hom ≫
        (((sheafSections X.smallEtaleTopology M).map ((etaleBaseChange f).map v).op).rightDerived q).app F := by
  let I := InjectiveResolution.of F
  let C := ((push f R).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let D := ((sheafToPresheaf S.smallEtaleTopology M).mapHomologicalComplex _).obj C
  let τ := (evaluation S.Etaleᵒᵖ M).map v.op
  let ev (U : S.Etale) := (evaluation S.Etaleᵒᵖ M).obj (op U)
  let H (U : S.Etale) := (sheafSections X.smallEtaleTopology M).obj (op ((etaleBaseChange f).obj U))
  rw [InjectiveResolution.rightDerived_app_eq _ I q]
  change τ.app (D.sc q).homology ≫ ((D.sc q).mapHomologyIso (ev V)).inv ≫ (I.isoRightDerivedObj (H V) q).inv =
    (((D.sc q).mapHomologyIso (ev W)).inv ≫ (I.isoRightDerivedObj (H W) q).inv) ≫
      (I.isoRightDerivedObj (H W) q).hom ≫ ShortComplex.homologyMap ((D.sc q).mapNatTrans τ) ≫
        (I.isoRightDerivedObj (H V) q).inv
  have h := (D.sc q).homologyMap_mapNatTrans τ
  rw [h]
  simp [Category.assoc, ev]

/-- At each test object, the presheaf gives the ordinary scheme cohomology of
the inverse image with the pullback of the original coefficient sheaf. -/
def higherSectionPresheafCohomology (W : S.Etale) (q : ℕ) :
    let V := (etaleBaseChange f).obj W
    (higherSectionPresheaf f F q).obj (op W) ≅
      (((sheafSections V.left.smallEtaleTopology M).obj (op (baseObject V.left))).rightDerived q).obj
        ((arithmeticPullback V.hom M).obj F) :=
  higherSectionEvaluation f F W q ≪≫
    EtaleSlice.etaleObjectCohomology _ F q

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
local notation "Φ" => Scheme.pointSmallEtale s

abbrev higherSectionCharts (q : ℕ) : (smallPointedChart s)ᵒᵖ ⥤ M :=
  (chartEtaleDiagram s).op ⋙ higherSectionPresheaf f F q

/-- For any scheme morphism the geometric stalk of its higher direct image
is the filtered colimit over the small system of pointed affine étale charts. -/
def higherPushAffineGerms (q : ℕ) :
    (Φ).sheafFiber.obj (((push f R).rightDerived q).obj F) ≅ colimit (higherSectionCharts f F s q) := by
  let I := InjectiveResolution.of F
  let C := ((push f R).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  exact (Φ).sheafFiber.mapIso (I.isoRightDerivedObj (push f R) q ≪≫
      (S.smallEtaleTopology.homologyFunctorIsoSheafify M _ q).app C) ≪≫
    ((Φ).presheafToSheafCompSheafFiberIso _).app _ ≪≫
    (Functor.Final.colimitIso (chartInclusion s).op
      ((Functor.Elements.π (Φ).fiber).op ⋙ higherSectionPresheaf f F q)).symm

/-- A class represents zero in the stalk precisely when it becomes zero on
a single pointed refinement. -/
theorem higherPushAffineGerms_isZero_iff (q : ℕ) :
    IsZero ((Φ).sheafFiber.obj (((push f R).rightDerived q).obj F)) ↔
    ∀ (i : (smallPointedChart s)ᵒᵖ) (x : (higherSectionCharts f F s q).obj i),
      ∃ (j : _) (v : i ⟶ j), (higherSectionCharts f F s q).map v x = 0 := by
  let D := higherSectionCharts f F s q
  rw [(higherPushAffineGerms f F s q).isZero_iff, ModuleCat.isZero_iff_subsingleton]
  constructor
  · intro h i x
    obtain ⟨j,v,e⟩ := ((colimit.isColimit D).eq_iff' x 0).mp (h.elim _ _)
    exact ⟨j,v,e.trans (map_zero _)⟩
  · intro h
    have vanish (x : ToType (colimit D)) : x = 0 := by
      obtain ⟨i,x,rfl⟩ := Concrete.colimit_exists_rep D x
      obtain ⟨j,v,e⟩ := h i x
      have eq := ((colimit.isColimit D).eq_iff' x 0).mpr ⟨j,v,e.trans (map_zero _).symm⟩
      exact eq.trans (map_zero _)
    exact ⟨fun x y ↦ (vanish x).trans (vanish y).symm⟩

/-- The same vanishing criterion entirely in terms of derived sections and
their ordinary restriction maps, with a refinement written as a map to the
original chart. -/
theorem higherPush_isZero_iff_etaleRestrictions (q : ℕ) :
    IsZero ((Φ).sheafFiber.obj (((push f R).rightDerived q).obj F)) ↔
    let U := chartEtaleDiagram s ⋙ etaleBaseChange f
    let H := sheafSections X.smallEtaleTopology M
    ∀ (i : smallPointedChart s) (x : ((H.obj (op (U.obj i))).rightDerived q).obj F),
      ∃ (j : _) (v : j ⟶ i), (((H.map (U.map v).op).rightDerived q).app F) x = 0 := by
  let U := chartEtaleDiagram s ⋙ etaleBaseChange f
  let H := sheafSections X.smallEtaleTopology M
  let E (i : smallPointedChart s) := higherSectionEvaluation f F ((chartEtaleDiagram s).obj i) q
  let D := higherSectionCharts f F s q
  have natural {i j : smallPointedChart s} (v : j ⟶ i) (x : D.obj (op i)) :
      (E j).hom (D.map v.op x) = ((H.map (U.map v).op).rightDerived q).app F ((E i).hom x) :=
    ConcreteCategory.congr_hom (higherSectionEvaluation_naturality f F ((chartEtaleDiagram s).map v) q) x
  change IsZero _ ↔ ∀ (i : smallPointedChart s) (x : ((H.obj (op (U.obj i))).rightDerived q).obj F),
    ∃ (j : _) (v : j ⟶ i), (((H.map (U.map v).op).rightDerived q).app F) x = 0
  rw [higherPushAffineGerms_isZero_iff]
  constructor
  · intro kill i x
    obtain ⟨j,v,e⟩ := kill (op i) ((E i).inv x)
    refine ⟨j.unop,v.unop,?_⟩
    have eq := natural v.unop ((E i).inv x)
    change D.map v ((E i).inv x) = 0 at e
    have zero := congrArg (fun y : D.obj j ↦ (E j.unop).hom y) e
    simpa using eq.symm.trans (zero.trans (map_zero _))
  · intro kill i x
    obtain ⟨j,v,e⟩ := kill i.unop ((E i.unop).hom x)
    refine ⟨op j,v.op,?_⟩
    apply (ModuleCat.mono_iff_injective (E j).hom).mp inferInstance
    exact ((natural v x).trans e).trans (map_zero _).symm

end DimensionGrowth.EtaleBaseChange
