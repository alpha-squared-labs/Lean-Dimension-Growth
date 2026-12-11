/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyHypercohomologyRestriction
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleSpecialFibreHypercohomology
public import TauCeti.Algebra.Homology.Embedding.MapExtend
public import StacksFrontier.Algebra.Homology.HomotopyCategory.Adjunction
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-! The hypercohomology of Rj_*G on the total space computes the
cohomology of the geometric generic member. The equivalence uses the
same injective resolution as the project nearby complex. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory HomologicalComplex
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections EtaleSpecialization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false

private def transportHom {C : Type*} [Category* C] [Preadditive C] {X Y X' Y' : C}
    (e : X ≅ X') (f : Y ≅ Y') : (X ⟶ Y) ≃+ (X' ⟶ Y') where
  toEquiv := Iso.homCongr e f
  map_add' _ _ := by simp [Preadditive.comp_add, Preadditive.add_comp]

private def homotopyDerived {C : Type*} [Category* C] [Abelian C]
    (K J : CochainComplex C ℤ) [J.IsKInjective] :
    ((HomotopyCategory.quotient C (.up ℤ)).obj K ⟶ (HomotopyCategory.quotient C (.up ℤ)).obj J) ≃+
      (Q.obj K ⟶ Q.obj J) :=
  (AddEquiv.ofBijective Qh.mapAddHom (CochainComplex.IsKInjective.Qh_map_bijective _ J)).trans
    (transportHom ((quotientCompQhIso C).app K) ((quotientCompQhIso C).app J))

private theorem homotopyDerived_precomp {C : Type*} [Category* C] [Abelian C]
    {K L J : CochainComplex C ℤ} [J.IsKInjective] (f : K ⟶ L)
    (h : (HomotopyCategory.quotient C (.up ℤ)).obj L ⟶ (HomotopyCategory.quotient C (.up ℤ)).obj J) :
    homotopyDerived K J ((HomotopyCategory.quotient _ _).map f ≫ h) = Q.map f ≫ homotopyDerived L J h := by
  change (quotientCompQhIso C).inv.app K ≫ Qh.map (_ ≫ h) ≫ (quotientCompQhIso C).hom.app J =
    Q.map f ≫ (quotientCompQhIso C).inv.app L ≫ Qh.map h ≫ (quotientCompQhIso C).hom.app J
  rw [Functor.map_comp, Category.assoc, quotientCompQhIso_inv_naturality_assoc]

private theorem homotopyDerived_symm_precomp {C : Type*} [Category* C] [Abelian C]
    {K L J : CochainComplex C ℤ} [J.IsKInjective] (f : K ⟶ L) (h : Q.obj L ⟶ Q.obj J) :
    (homotopyDerived K J).symm (Q.map f ≫ h) =
      (HomotopyCategory.quotient _ _).map f ≫ (homotopyDerived L J).symm h := by
  apply (homotopyDerived K J).injective
  simp only [AddEquiv.apply_symm_apply, homotopyDerived_precomp]

variable {R : Type} [CommRing R] {U X Z : Scheme.{0}} (j : U ⟶ X)
local notation "M" => ModuleCat.{0} R
local notation "Sh" Y:arg => Sheaf (Scheme.smallEtaleTopology Y) M
local notation "unitSheaf" Y:arg => (constantSheaf (Scheme.smallEtaleTopology Y) M).obj (ModuleCat.of R R)
local notation "pj" => arithmeticPullback j M
local notation "sj" => (etaleBaseChange j).sheafPushforwardContinuous M X.smallEtaleTopology U.smallEtaleTopology
local notation "genericSections" => (sheafSections U.smallEtaleTopology M).obj (Opposite.op (baseObject U))

/-- Derived adjunction on an arbitrary source complex for the concrete
complex representing the direct image of a single sheaf. -/
def directImageHypercohomologyEquiv (K : CochainComplex (Sh X) ℤ) (G : Sh U) :
    (Q.obj K ⟶ Q.obj (directImageComplex j G)) ≃+
      (Q.obj (((pj).mapHomologicalComplex (.up ℤ)).obj K) ⟶ (singleFunctor (Sh U) 0).obj G) := by
  let I := InjectiveResolution.of G
  let J := I.cocomplex.extend ComplexShape.embeddingUpNat
  let adj := (etaleBaseChange j).sheafAdjunctionContinuous M X.smallEtaleTopology U.smallEtaleTopology
  have : PreservesFiniteLimits (pj) := pullback_finiteLimits j
  have : (sj).Additive := (sj).additive_of_preserves_binary_products
  have : (sj).PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  have : ∀ n : ℕ, Injective ((((sj).mapHomologicalComplex (.up ℕ)).obj I.cocomplex).X n) := fun n ↦
    (sj).injective_obj_of_injective (inferInstanceAs (Injective (I.cocomplex.X n)))
  have : (directImageComplex j G).IsKInjective := by
    unfold directImageComplex
    infer_instance
  let pK := ((pj).mapHomologicalComplex (.up ℤ)).obj K
  let H := HomotopyCategory.quotient (Sh X) (.up ℤ)
  let H' := HomotopyCategory.quotient (Sh U) (.up ℤ)
  let e := ((sj).mapHomotopyCategoryFactors (.up ℤ)).app J ≪≫
    H.mapIso (mapExtendIso (sj) I.cocomplex ComplexShape.embeddingUpNat)
  let hAdj := adj.mapHomotopyCategory (.up ℤ)
  let v := Q.mapIso (extendSingleIso ComplexShape.embeddingUpNat G 0 0 rfl).symm ≪≫
    asIso (Q.map (extendMap I.ι ComplexShape.embeddingUpNat))
  exact (homotopyDerived K (directImageComplex j G)).symm.trans
    ((transportHom (Iso.refl _) e.symm).trans ((hAdj.homAddEquiv (H.obj K) (H'.obj J)).symm.trans
    ((transportHom (((pj).mapHomotopyCategoryFactors (.up ℤ)).app K) (Iso.refl _)).trans
    ((homotopyDerived pK J).trans (transportHom (Iso.refl _) v.symm)))))

private theorem adjInv_comp {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {P : D ⥤ C}
    (a : F ⊣ P) {X X' : C} {Y : D} (u : X' ⟶ X) (v : X ⟶ P.obj Y) :
    (a.homEquiv X' Y).invFun (u ≫ v) = F.map u ≫ (a.homEquiv X Y).invFun v :=
  a.homEquiv_naturality_left_symm u v

private theorem directImageEquiv_precomp {K L : CochainComplex (Sh X) ℤ}
    (f : K ⟶ L) (G : Sh U) (h : Q.obj L ⟶ Q.obj (directImageComplex j G)) :
    directImageHypercohomologyEquiv j K G (Q.map f ≫ h) =
      Q.map (((pj).mapHomologicalComplex (.up ℤ)).map f) ≫ directImageHypercohomologyEquiv j L G h := by
  unfold directImageHypercohomologyEquiv
  simp only [AddEquiv.trans_apply, homotopyDerived_symm_precomp]
  have fac (T : CochainComplex (Sh X) ℤ) :
      ((pj).mapHomotopyCategoryFactors (.up ℤ)).inv.app T = 𝟙 _ := rfl
  dsimp only [transportHom, Iso.homCongr, Adjunction.homAddEquiv, AddEquiv.symm,
    Equiv.symm, Iso.app_inv, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  simp only [Iso.refl_inv, Iso.refl_hom, fac, Category.id_comp, Category.comp_id, Category.assoc,
    adjInv_comp, Functor.mapHomotopyCategory_map]
  erw [homotopyDerived_precomp (J := (InjectiveResolution.of G).cocomplex.extend ComplexShape.embeddingUpNat)
    (((etaleBaseChange j).sheafPullback M X.smallEtaleTopology U.smallEtaleTopology).mapHomologicalComplex (.up ℤ) |>.map f) _]
  exact Category.assoc _ _ _

local instance : PreservesFiniteLimits (pj) := pullback_finiteLimits j
local notation "FC" => (pj).mapHomologicalComplex (.up ℤ)
private def derivedRestrictionMap {K L : CochainComplex (Sh X) ℤ} (u : Q.obj K ⟶ Q.obj L) :
    Q.obj ((FC).obj K) ⟶ Q.obj ((FC).obj L) :=
  (pj).mapDerivedCategoryFactors.inv.app K ≫ (pj).mapDerivedCategory.map u ≫
    (pj).mapDerivedCategoryFactors.hom.app L

private theorem derivedRestrictionMap_Qmap {K L : CochainComplex (Sh X) ℤ} (f : K ⟶ L) :
    derivedRestrictionMap j (Q.map f) = Q.map ((FC).map f) := by
  simp [derivedRestrictionMap, Functor.mapDerivedCategoryFactors_hom_naturality]

private theorem derivedRestrictionMap_comp {K L N : CochainComplex (Sh X) ℤ}
    (u : Q.obj K ⟶ Q.obj L) (v : Q.obj L ⟶ Q.obj N) :
    derivedRestrictionMap j (u ≫ v) = derivedRestrictionMap j u ≫ derivedRestrictionMap j v := by
  simp [derivedRestrictionMap, Functor.map_comp]

/-- Derived adjunction on the concrete injective resolution respects
every derived morphism of source complexes, including roofs. -/
theorem directImageHypercohomologyEquiv_natural {K L : CochainComplex (Sh X) ℤ}
    (u : Q.obj K ⟶ Q.obj L) (G : Sh U) (h : Q.obj L ⟶ Q.obj (directImageComplex j G)) :
    directImageHypercohomologyEquiv j K G (u ≫ h) =
      ((pj).mapDerivedCategoryFactors.inv.app K ≫ (pj).mapDerivedCategory.map u ≫
      (pj).mapDerivedCategoryFactors.hom.app L) ≫ directImageHypercohomologyEquiv j L G h := by
  change _ = derivedRestrictionMap j u ≫ _
  obtain ⟨T, s, hs, g, eq⟩ := right_fac u
  have fac : Q.map s ≫ u = Q.map g := by rw [eq]; simp
  have eq' := congrArg (derivedRestrictionMap j) fac
  rw [derivedRestrictionMap_comp, derivedRestrictionMap_Qmap, derivedRestrictionMap_Qmap] at eq'
  have hi : IsIso (derivedRestrictionMap j (Q.map s)) := by unfold derivedRestrictionMap; infer_instance
  rw [derivedRestrictionMap_Qmap] at hi
  apply (cancel_epi (Q.map ((FC).map s))).mp
  rw [← directImageEquiv_precomp, ← Category.assoc, fac, directImageEquiv_precomp,
    ← Category.assoc, eq']

/-- Hypercohomology of the direct-image complex identifies with the
generic fibre in the same constant-source convention in every degree. -/
def genericFibreHypercohomology (m : ℤ) (G : Sh U) :
    ((singleFunctor (Sh X) m).obj (unitSheaf X) ⟶ Q.obj (directImageComplex j G)) ≃+
      ((singleFunctor (Sh U) m).obj (unitSheaf U) ⟶ (singleFunctor (Sh U) 0).obj G) := by
  let K := (CochainComplex.singleFunctor (Sh X) m).obj (unitSheaf X)
  let e := (singleMapHomologicalComplex (pj) (.up ℤ) m).app (unitSheaf X) ≪≫
    (CochainComplex.singleFunctor (Sh U) m).mapIso (arithmeticPullbackConstant M j (ModuleCat.of R R))
  exact (directImageHypercohomologyEquiv j K G).trans (transportHom (Q.mapIso e) (Iso.refl _))

/-- The canonical comparison from the actual cohomology of the generic
member to the nearby-cycle side of specialization. -/
def genericSectionsToNearby (i : Z ⟶ X) (F : Sh X) (q : ℕ) :
    ↑(((genericSections).rightDerived q).obj ((pj).obj F)) →+
      ((singleFunctor (Sh Z) (q : ℤ)).obj (unitSheaf Z) ⟶ Q.obj (nearby j i F)) :=
  (hypercohomologyRestriction i q _).comp
    (((specialFibreHypercohomology U q ((pj).obj F)).symm.trans
      (genericFibreHypercohomology j q ((pj).obj F)).symm).toAddMonoidHom)

/-- The remaining condition for the generic comparison is precisely
restriction of the direct-image complex from the total space to the
closed member. -/
theorem genericSectionsToNearby_bijective_iff (i : Z ⟶ X) (F : Sh X) (q : ℕ) :
    Function.Bijective (genericSectionsToNearby j i F q) ↔
      Function.Bijective (hypercohomologyRestriction i (q : ℤ) (directImageComplex j ((pj).obj F))) := by
  let e := (specialFibreHypercohomology U q ((pj).obj F)).symm.trans
    (genericFibreHypercohomology j q ((pj).obj F)).symm
  exact Function.Bijective.of_comp_iff _ e.bijective

/-- The ambient adjunction unit, with its target expressed as ordinary
cohomology of the geometric generic member. -/
def totalToGenericSections (F : Sh X) (q : ℕ) :
    ((singleFunctor (Sh X) (q : ℤ)).obj (unitSheaf X) ⟶ (singleFunctor (Sh X) 0).obj F) →+
      ↑(((genericSections).rightDerived q).obj ((pj).obj F)) where
  toFun h := specialFibreHypercohomology U q _ (genericFibreHypercohomology j q _
    (h ≫ Q.map (genericAdjunctionUnit j F)))
  map_zero' := by simp
  map_add' _ _ := by simp [Preadditive.add_comp]

/-- For an ambient class the two restrictions followed by specialization
agree in the actual nearby-cycle target, in every nonnegative degree. -/
theorem totalToGenericSections_specialization (i : Z ⟶ X) (F : Sh X) (q : ℕ)
    (h : (singleFunctor (Sh X) (q : ℤ)).obj (unitSheaf X) ⟶ (singleFunctor (Sh X) 0).obj F) :
    genericSectionsToNearby j i F q (totalToGenericSections j F q h) =
      globalSpecialization j i F q (hypercohomologyRestriction i q _ h ≫
        Q.map ((singleMapHomologicalComplex (arithmeticPullback i M) (.up ℤ) 0).hom.app F)) := by
  change hypercohomologyRestriction i q _
    ((genericFibreHypercohomology j q _).symm ((specialFibreHypercohomology U q _).symm
    (specialFibreHypercohomology U q _ (genericFibreHypercohomology j q _ _)))) = _
  simpa only [AddEquiv.symm_apply_apply] using
    (hypercohomologyRestriction_specialization i (q : ℤ) j F h)

end DimensionGrowth.EtaleNearbyCycles
