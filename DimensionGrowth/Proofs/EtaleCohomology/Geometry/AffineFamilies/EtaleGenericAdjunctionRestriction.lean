/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericFibreHypercohomology
import all DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericFibreHypercohomology
import all DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyHypercohomologyRestriction
import all DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyCycles

/-! On the actual generic fibre, transposing the adjunction unit gives
the canonical identification of the inverse image of a sheaf in degree
zero. Thus the ambient-to-generic map in the specialization square is
the ordinary derived restriction. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory HomologicalComplex
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections EtaleSpecialization
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

private theorem homotopyDerived_map {C : Type*} [Category* C] [Abelian C]
    {K J : CochainComplex C ℤ} [J.IsKInjective] (f : K ⟶ J) :
    homotopyDerived K J ((HomotopyCategory.quotient _ _).map f) = Q.map f := by
  change (quotientCompQhIso C).inv.app K ≫ Qh.map ((HomotopyCategory.quotient _ _).map f) ≫
    (quotientCompQhIso C).hom.app J = Q.map f
  rw [quotientCompQhIso_hom_naturality]
  simp

private theorem homotopyDerived_symm_map {C : Type*} [Category* C] [Abelian C]
    {K J : CochainComplex C ℤ} [J.IsKInjective] (f : K ⟶ J) :
    (homotopyDerived K J).symm (Q.map f) = (HomotopyCategory.quotient _ _).map f := by
  apply (homotopyDerived K J).injective
  rw [AddEquiv.apply_symm_apply, homotopyDerived_map]

variable {R : Type} [CommRing R] {U X : Scheme.{0}} (j : U ⟶ X)
local notation "M" => ModuleCat.{0} R
local notation "Sh" Y:arg => Sheaf (Scheme.smallEtaleTopology Y) M
local notation "pj" => arithmeticPullback j M
local notation "sj" => (etaleBaseChange j).sheafPushforwardContinuous M X.smallEtaleTopology U.smallEtaleTopology
local notation "adj" => (etaleBaseChange j).sheafAdjunctionContinuous M X.smallEtaleTopology U.smallEtaleTopology
local notation "emb" => ComplexShape.embeddingUpNat
local notation "Iof" G:arg => InjectiveResolution.of G
local notation "Jof" G:arg => (Iof G).cocomplex.extend (emb)
local notation "pC" => (pj).mapHomologicalComplex (.up ℤ)
local notation "sC" => (sj).mapHomologicalComplex (.up ℤ)
local instance : (sj).Additive := (sj).additive_of_preserves_binary_products
local instance : PreservesFiniteLimits (pj) := pullback_finiteLimits j

private def genericResolutionMap (G : Sh U) :
    (CochainComplex.singleFunctor (Sh U) 0).obj G ⟶ Jof G :=
  (extendSingleIso (emb) G 0 0 rfl).inv ≫ extendMap (Iof G).ι (emb)

private theorem adjInv_apply {A B : Type*} [Category* A] [Category* B] {P : A ⥤ B} {S : B ⥤ A}
    (a : P ⊣ S) {V : A} {W : B} (v : V ⟶ S.obj W) :
    (a.homEquiv V W).invFun v = P.map v ≫ a.counit.app W := rfl

private theorem equiv_on_chain (K : CochainComplex (Sh X) ℤ) (G : Sh U) (a : K ⟶ directImageComplex j G) :
    directImageHypercohomologyEquiv j K G (Q.map a) ≫ Q.map (genericResolutionMap G) =
      Q.map ((pC).map (a ≫ (mapExtendIso (sj) (Iof G).cocomplex (emb)).inv) ≫
        (NatTrans.mapHomologicalComplex (adj).counit (.up ℤ)).app (Jof G)) := by
  unfold directImageHypercohomologyEquiv
  simp only [AddEquiv.trans_apply, homotopyDerived_symm_map]
  dsimp only [transportHom, Iso.homCongr, Adjunction.homAddEquiv, AddEquiv.symm, Equiv.symm,
    Iso.app_inv, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
  have pf : ((pj).mapHomotopyCategoryFactors (.up ℤ)).inv.app K = 𝟙 _ := rfl
  have sf : ((sj).mapHomotopyCategoryFactors (.up ℤ)).inv.app (Jof G) = 𝟙 _ := rfl
  simp only [pf, sf, Iso.trans_symm, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_inv, Category.id_comp, Category.comp_id, ← Functor.map_comp,
    adjInv_apply, Functor.mapHomotopyCategory_map, Adjunction.mapHomotopyCategory_counit_app]
  let t : (pC).obj K ⟶ Jof G := (pC).map (a ≫ (mapExtendIso (sj) (Iof G).cocomplex (emb)).inv) ≫
    (NatTrans.mapHomologicalComplex (adj).counit (.up ℤ)).app (Jof G)
  change (homotopyDerived ((pC).obj K) (Jof G) ((HomotopyCategory.quotient _ _).map t) ≫ _) ≫ _ = Q.map t
  rw [homotopyDerived_map t]
  simp [genericResolutionMap, Category.assoc]

private theorem genericUnit_chain (F : Sh X) :
    genericAdjunctionUnit j F ≫ (mapExtendIso (sj) (Iof ((pj).obj F)).cocomplex (emb)).inv =
      (NatTrans.mapHomologicalComplex (adj).unit (.up ℤ)).app ((CochainComplex.singleFunctor (Sh X) 0).obj F) ≫
        (sC).map ((singleMapHomologicalComplex (pj) (.up ℤ) 0).hom.app F ≫ genericResolutionMap ((pj).obj F)) := by
  apply (Iso.comp_inv_eq _).2
  apply HomologicalComplex.from_single_hom_ext
  dsimp only [genericAdjunctionUnit, genericResolutionMap, unitNat]
  simp only [HomologicalComplex.comp_f, extendSingleIso_inv_f, extendMap_f _ (emb) (i := 0) (i' := 0) rfl,
    mapExtendIso_hom_f _ _ (emb) (j := 0) (j' := 0) rfl, Functor.mapHomologicalComplex_map_f,
    singleMapHomologicalComplex_hom_app_self, singleMapHomologicalComplex_inv_app_self,
    NatTrans.mapHomologicalComplex_app_f, CochainComplex.single₀, single_map_f_self, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id_map_assoc]
  simp only [Functor.comp_obj, arithmeticPullback, Iso.inv_hom_id_assoc]
  have h := (adj).unit.naturality ((singleObjXSelf (.up ℤ) 0 F).hom)
  dsimp only [Functor.id_map, Functor.comp_map] at h
  rw [reassoc_of% h]

private theorem transpose_unit {A B : Type*} [Category* A] [Category* B] {P : A ⥤ B} {S : B ⥤ A}
    (a : P ⊣ S) {V : A} {W : B} (t : P.obj V ⟶ W) :
    P.map (a.unit.app V ≫ S.map t) ≫ a.counit.app W = t :=
  (a.homEquiv V W).symm_apply_apply t

private theorem transpose_chain {K : CochainComplex (Sh X) ℤ} {J : CochainComplex (Sh U) ℤ}
    (t : (pC).obj K ⟶ J) :
    (pC).map ((NatTrans.mapHomologicalComplex (adj).unit (.up ℤ)).app K ≫ (sC).map t) ≫
        (NatTrans.mapHomologicalComplex (adj).counit (.up ℤ)).app J = t := by
  ext n : 1
  exact transpose_unit (adj) (t.f n)

/-- The derived adjunction sends the actual unit used to construct nearby
cycles to the canonical pullback of the degree-zero complex. -/
theorem directImageHypercohomologyEquiv_unit (F : Sh X) :
    directImageHypercohomologyEquiv j _ ((pj).obj F) (Q.map (genericAdjunctionUnit j F)) =
      Q.map ((singleMapHomologicalComplex (pj) (.up ℤ) 0).hom.app F) := by
  have hi : IsIso (Q.map (genericResolutionMap ((pj).obj F))) := by
    unfold genericResolutionMap
    rw [Functor.map_comp]
    infer_instance
  apply (cancel_mono (Q.map (genericResolutionMap ((pj).obj F)))).mp
  rw [equiv_on_chain, genericUnit_chain, transpose_chain, Functor.map_comp]

local notation "unitSheaf" Y:arg => (constantSheaf (Scheme.smallEtaleTopology Y) M).obj (ModuleCat.of R R)

/-- Restriction of a total-space class along the generic adjunction is
ordinary hypercohomology pullback, with the canonical coefficient identification. -/
theorem genericFibreHypercohomology_unit (F : Sh X) (m : ℤ)
    (h : (singleFunctor (Sh X) m).obj (unitSheaf X) ⟶ (singleFunctor (Sh X) 0).obj F) :
    genericFibreHypercohomology j m ((pj).obj F) (h ≫ Q.map (genericAdjunctionUnit j F)) =
      hypercohomologyRestriction j m _ h ≫ Q.map ((singleMapHomologicalComplex (pj) (.up ℤ) 0).hom.app F) := by
  let K := (CochainComplex.singleFunctor (Sh X) m).obj (unitSheaf X)
  let L := (CochainComplex.singleFunctor (Sh X) 0).obj F
  have nat := directImageHypercohomologyEquiv_natural j (K := K) (L := L) h ((pj).obj F)
    (Q.map (genericAdjunctionUnit j F))
  rw [directImageHypercohomologyEquiv_unit] at nat
  unfold genericFibreHypercohomology
  simp only [AddEquiv.trans_apply]
  let e := (singleMapHomologicalComplex (pj) (.up ℤ) m).app (unitSheaf X) ≪≫
    (CochainComplex.singleFunctor (Sh U) m).mapIso (arithmeticPullbackConstant M j (ModuleCat.of R R))
  refine (congrArg (transportHom (Q.mapIso e) (Iso.refl _)) nat).trans ?_
  dsimp only [e, K, L, transportHom, Iso.homCongr, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  simp [hypercohomologyRestriction, constantSourceIso, Functor.mapDerivedCategorySingleFunctor,
    singleFunctorIsoCompQ, Category.assoc]
  rfl

/-- In each nonnegative degree the cohomology arrow from the total space
to the generic member is the actual derived restriction on classes. -/
theorem totalToGenericSections_eq_restriction (F : Sh X) (q : ℕ)
    (h : (singleFunctor (Sh X) (q : ℤ)).obj (unitSheaf X) ⟶ (singleFunctor (Sh X) 0).obj F) :
    totalToGenericSections j F q h =
      specialFibreHypercohomology U q _ (hypercohomologyRestriction j q _ h ≫
        Q.map ((singleMapHomologicalComplex (pj) (.up ℤ) 0).hom.app F)) := by
  exact congrArg (specialFibreHypercohomology U q _) (genericFibreHypercohomology_unit j F q h)

/-- Generic and special restrictions of a total-space class give the
same nearby-cycle class under the two geometric comparison maps. -/
theorem genericSectionsToNearby_restriction {Z : Scheme.{0}} (i : Z ⟶ X) (F : Sh X) (q : ℕ)
    (h : (singleFunctor (Sh X) (q : ℤ)).obj (unitSheaf X) ⟶ (singleFunctor (Sh X) 0).obj F) :
    genericSectionsToNearby j i F q
        (specialFibreHypercohomology U q _ (hypercohomologyRestriction j q _ h ≫
          Q.map ((singleMapHomologicalComplex (pj) (.up ℤ) 0).hom.app F))) =
      globalSpecialization j i F q (hypercohomologyRestriction i q _ h ≫
        Q.map ((singleMapHomologicalComplex (arithmeticPullback i M) (.up ℤ) 0).hom.app F)) := by
  exact (congrArg (genericSectionsToNearby j i F q) (totalToGenericSections_eq_restriction j F q h)).symm.trans
    (totalToGenericSections_specialization j i F q h)

end DimensionGrowth.EtaleNearbyCycles
