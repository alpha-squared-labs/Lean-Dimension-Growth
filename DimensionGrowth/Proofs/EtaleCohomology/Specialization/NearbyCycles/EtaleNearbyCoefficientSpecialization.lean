/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyHypercohomologyRestriction
import all DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyHypercohomologyRestriction

/-! SGA 7 I, Exposé I, §2. The finite coefficient levels of a pencil
have different injective resolutions. A lift of each coefficient map
gives a commuting square on the actual specialization complexes. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory AlgebraicGeometry
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections EtaleSpecialization
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R] {U X Z : Scheme.{0}} (j : U ⟶ X) (i : Z ⟶ X)
local notation "M" => ModuleCat.{0} R
local notation "Sh" Y:arg => Sheaf (Scheme.smallEtaleTopology Y) M
local notation "Λ" Y:arg => (constantSheaf (Scheme.smallEtaleTopology Y) M).obj (ModuleCat.of R R)
local notation "pj" => arithmeticPullback j M
local notation "pi" => arithmeticPullback i M
local notation "sj" => (etaleBaseChange j).sheafPushforwardContinuous M X.smallEtaleTopology U.smallEtaleTopology
local notation "emb" => ComplexShape.embeddingUpNat

/-- A map of coefficients on the generic member, represented on the
same resolutions used by the nearby complex. -/
def directImageCoefficientMap {G G' : Sh U} (c : G ⟶ G') :
    directImageComplex j G ⟶ directImageComplex j G' :=
  extendMap (((sj).mapHomologicalComplex (.up ℕ)).map
    (InjectiveResolution.desc c (InjectiveResolution.of G') (InjectiveResolution.of G))) (emb)

private theorem unitNat_coeff {F F' : Sh X} (c : F ⟶ F') :
    unitNat j F ≫ ((sj).mapHomologicalComplex (.up ℕ)).map
      (InjectiveResolution.desc ((pj).map c) (InjectiveResolution.of ((pj).obj F')) (InjectiveResolution.of ((pj).obj F))) =
      (CochainComplex.single₀ _).map c ≫ unitNat j F' := by
  unfold unitNat
  rw [Category.assoc,Category.assoc,← Functor.map_comp, InjectiveResolution.desc_commutes, Functor.map_comp]
  dsimp only
  have e := (singleMapHomologicalComplex (sj) (.up ℕ) 0).inv.naturality_assoc ((pj).map c)
    (((sj).mapHomologicalComplex (.up ℕ)).map (InjectiveResolution.of ((pj).obj F')).ι)
  have w := ((etaleBaseChange j).sheafAdjunctionContinuous M X.smallEtaleTopology U.smallEtaleTopology).unit.naturality c
  simp only [Functor.comp_map,Functor.id_map] at w
  dsimp only [Functor.comp_map] at e
  erw [← e, ← Functor.map_comp_assoc, ← w, Functor.map_comp, Category.assoc]

private theorem extendSingle_coeff {F F' : Sh X} (c : F ⟶ F') :
    (extendSingleIso (emb) F 0 0 rfl).inv ≫ extendMap ((CochainComplex.single₀ _).map c) (emb) =
      (CochainComplex.singleFunctor _ (0:ℤ)).map c ≫ (extendSingleIso (emb) F' 0 0 rfl).inv := by
  apply from_single_hom_ext
  simp only [comp_f, extendSingleIso_inv_f]
  erw [extendMap_f _ (emb) (show ComplexShape.embeddingUpNat.f 0 = 0 from rfl)]
  simp [CochainComplex.singleFunctor, CochainComplex.single₀, single_map_f_self]

/-- The adjunction units of the actual nearby complexes commute with
coefficient morphisms. -/
theorem genericAdjunctionUnit_natural {F F' : Sh X} (c : F ⟶ F') :
    genericAdjunctionUnit j F ≫ directImageCoefficientMap j ((pj).map c) =
      (CochainComplex.singleFunctor _ (0:ℤ)).map c ≫ genericAdjunctionUnit j F' := by
  unfold genericAdjunctionUnit directImageCoefficientMap
  rw [Category.assoc, ← extendMap_comp, unitNat_coeff, extendMap_comp, ← Category.assoc,
    extendSingle_coeff, Category.assoc]

/-- Every coefficient transition commutes with the specialization on
the closed fibre, at the level of the complexes themselves. -/
theorem specialization_coefficient {F F' : Sh X} (c : F ⟶ F') :
    specialization j i F ≫ ((pi).mapHomologicalComplex (.up ℤ)).map (directImageCoefficientMap j ((pj).map c)) =
      (CochainComplex.singleFunctor _ (0:ℤ)).map ((pi).map c) ≫ specialization j i F' := by
  change (_ ≫ ((pi).mapHomologicalComplex (.up ℤ)).map (genericAdjunctionUnit j F)) ≫ _ =
    _ ≫ _ ≫ ((pi).mapHomologicalComplex (.up ℤ)).map (genericAdjunctionUnit j F')
  rw [Category.assoc,← Functor.map_comp,genericAdjunctionUnit_natural,Functor.map_comp]
  exact ((singleMapHomologicalComplex (pi) (.up ℤ) 0).inv.naturality_assoc c _).symm

/-- The specialization is natural on hypercohomology for each change of
coefficients, including reduction between adjacent finite levels. -/
theorem globalSpecialization_coefficient {F F' : Sh X} (c : F ⟶ F') (m : ℤ)
    (h : (singleFunctor (Sh Z) m).obj (Λ Z) ⟶ (singleFunctor (Sh Z) 0).obj ((pi).obj F)) :
    globalSpecialization j i F m h ≫ Q.map (((pi).mapHomologicalComplex (.up ℤ)).map
      (directImageCoefficientMap j ((pj).map c))) =
    globalSpecialization j i F' m (h ≫ (singleFunctor (Sh Z) 0).map ((pi).map c)) := by
  unfold globalSpecialization
  rw [Category.assoc, ← Q.map_comp, specialization_coefficient, Q.map_comp, Category.assoc]
  rfl


private def genericResolutions (U : Scheme.{0}) :
    Sh U ⥤ HomotopyCategory (Sh U) (.up ℕ) where
  obj F := (HomotopyCategory.quotient _ _).obj (InjectiveResolution.of F).cocomplex
  map c := (HomotopyCategory.quotient _ _).map (InjectiveResolution.desc c _ _)
  map_id F := by
    rw [← (HomotopyCategory.quotient _ _).map_id]
    apply HomotopyCategory.eq_of_homotopy
    apply InjectiveResolution.descIdHomotopy
  map_comp c d := by
    rw [← (HomotopyCategory.quotient _ _).map_comp]
    apply HomotopyCategory.eq_of_homotopy
    apply InjectiveResolution.descCompHomotopy

/-- Coefficient isomorphisms give isomorphisms of the derived nearby
complexes, even when the chosen injective resolutions differ. -/
theorem nearbyCoefficientMap_isIso {F F' : Sh X} (c : F ⟶ F') [IsIso c] :
    IsIso (Q.map (((pi).mapHomologicalComplex (.up ℤ)).map
      (directImageCoefficientMap j ((pj).map c)))) := by
  have : (sj).Additive := (sj).additive_of_preserves_binary_products
  let T := genericResolutions (R := R) U ⋙ (sj).mapHomotopyCategory (.up ℕ) ⋙
    (emb).extendHomotopyFunctor (Sh X) ⋙ (pi).mapHomotopyCategory (.up ℤ) ⋙ Qh
  apply (NatIso.isIso_map_iff (quotientCompQhIso (Sh Z)) _).mp
  exact inferInstanceAs (IsIso (T.map ((pj).map c)))

/-- The surjectivity and bijectivity ranges of specialization transport
across any isomorphism of the original coefficient sheaves. -/
theorem globalSpecialization_range_congr {F F' : Sh X} (e : F ≅ F') (m : ℤ) :
    (Function.Surjective (globalSpecialization j i F m) ↔
      Function.Surjective (globalSpecialization j i F' m)) ∧
    (Function.Bijective (globalSpecialization j i F m) ↔
      Function.Bijective (globalSpecialization j i F' m)) := by
  let A := (singleFunctor (Sh Z) m).obj (Λ Z)
  let b := Q.map (((pi).mapHomologicalComplex (.up ℤ)).map (directImageCoefficientMap j ((pj).map e.hom)))
  have : IsIso b := nearbyCoefficientMap_isIso j i e.hom
  let v := Iso.homCongr (Iso.refl A) (asIso b)
  let u := Iso.homCongr (Iso.refl A) ((singleFunctor (Sh Z) 0).mapIso ((pi).mapIso e))
  let s := globalSpecialization j i F m
  let s' := globalSpecialization j i F' m
  have w (x) : v (s x) = s' (u x) := by
    simpa [v, u, s, s', b] using globalSpecialization_coefficient j i e.hom m x
  have fr : s' = v ∘ s ∘ u.symm := funext fun x ↦ by
    simpa only [Function.comp_apply, u.apply_symm_apply] using (w (u.symm x)).symm
  have ba : s = v.symm ∘ s' ∘ u := funext fun x ↦ by
    simp only [Function.comp_apply, ← w, v.symm_apply_apply]
  change (Function.Surjective s ↔ Function.Surjective s') ∧ (Function.Bijective s ↔ Function.Bijective s')
  exact ⟨⟨fun h ↦ fr.symm ▸ v.surjective.comp (h.comp u.symm.surjective),
    fun h ↦ ba.symm ▸ v.symm.surjective.comp (h.comp u.surjective)⟩,
    ⟨fun h ↦ fr.symm ▸ v.bijective.comp (h.comp u.symm.bijective),
    fun h ↦ ba.symm ▸ v.symm.bijective.comp (h.comp u.bijective)⟩⟩

end DimensionGrowth.EtaleNearbyCycles
