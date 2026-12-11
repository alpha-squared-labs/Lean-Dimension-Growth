/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleCharacter
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Sites.Whiskering

/-! A homomorphism of coefficient rings carrying one additive character
to another induces a semilinear map of the actual small-étale character
sheaves. We construct the map on the weighted translation images before
sheafification. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped Classical

namespace DimensionGrowth.ArtinSchreierTwist

variable {R L : Type} [CommRing R] [CommRing L] (h : R →+* L)

def changeFreeModule (X : Type) : (ModuleCat.free R).obj X ⟶ (ModuleCat.restrictScalars h).obj ((ModuleCat.free L).obj X) :=
  let c : R →ₛₗ[h] L := { toFun := h, map_add' := h.map_add, map_smul' := h.map_mul }
  ModuleCat.semilinearMapAddEquiv h _ _ (Finsupp.mapRange.linearMap (α := X) c)

theorem changeFreeModule_basis (X : Type) (x : X) :
    changeFreeModule h X (ModuleCat.freeMk x) = ModuleCat.freeMk (R := L) x := by
  change Finsupp.mapRange h h.map_zero (Finsupp.single x 1) = Finsupp.single x 1
  rw [Finsupp.mapRange_single, map_one]

/-- The canonical coefficient homomorphism on any free module sends each
basis element to the same basis element. -/
def freeCoefficientChange : ModuleCat.free R ⟶ ModuleCat.free L ⋙ ModuleCat.restrictScalars h where
  app := changeFreeModule h
  naturality {X Y} j := by
    apply ModuleCat.free_hom_ext
    intro x
    change changeFreeModule h Y ((ModuleCat.free R).map j (ModuleCat.freeMk x)) =
      (ModuleCat.free L).map j (show (ModuleCat.free L).obj X from changeFreeModule h X (ModuleCat.freeMk x))
    rw [ModuleCat.free_map_apply, changeFreeModule_basis, changeFreeModule_basis, ModuleCat.free_map_apply]

theorem freeCoefficientChange_basis (X : Type) (x : X) :
    (freeCoefficientChange h).app X (ModuleCat.freeMk x) = ModuleCat.freeMk (R := L) x :=
  changeFreeModule_basis h X x

variable {S : Scheme.{0}} (X : S.Etale)

def changeFreeSections : (freeSections R S).obj X ⟶ (freeSections L S).obj X ⋙ ModuleCat.restrictScalars h :=
  Functor.whiskerLeft (shrinkYoneda.{0}.obj X) (freeCoefficientChange h)

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
  (r : A) (et : Algebra.Etale A (Cover k r)) (θ : AddChar k R) (η : AddChar k L)
  (compatible : ∀ a, h (θ a) = η a)

include compatible in
theorem normEnd_coefficientChange :
    normEnd r et θ ≫ changeFreeSections h (siteObject k r et) =
      changeFreeSections h (siteObject k r et) ≫ Functor.whiskerRight (normEnd r et η) (ModuleCat.restrictScalars h) := by
  apply NatTrans.ext
  funext U
  let Y := siteObject k r et
  let V := (shrinkYoneda.{0}.obj Y).obj U
  let t (a : k) : V ⟶ V := (shrinkYoneda.map (siteDeck k r et a)).app U
  apply ModuleCat.free_hom_ext
  intro x
  change (freeCoefficientChange h).app V (((normEnd r et θ).app U).hom (ModuleCat.freeMk x)) =
    ((normEnd r et η).app U).hom ((freeCoefficientChange h).app V (ModuleCat.freeMk x))
  rw [freeCoefficientChange_basis]
  have basis {M : Type} [CommRing M] (χ : AddChar k M) :
      ((normEnd r et χ).app U).hom (ModuleCat.freeMk x) =
        ∑ a : k, χ a • ModuleCat.freeMk (R := M) (t a x) := by
    simp only [normEnd, NatTrans.app_sum, NatTrans.app_smul, ModuleCat.hom_sum, ModuleCat.hom_smul]
    change (∑ a : k, χ a • ((ModuleCat.free M).map (t a)).hom :
      (ModuleCat.free M).obj V →ₗ[M] (ModuleCat.free M).obj V) (ModuleCat.freeMk x) = _
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [LinearMap.smul_apply]
    exact congrArg (χ a • ·) (ModuleCat.free_map_apply (t a) x)
  rw [basis, basis, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, freeCoefficientChange_basis]
  change h (θ a) • ModuleCat.freeMk (R := L) (t a x) = η a • _
  rw [compatible]

local notation "J" => Scheme.smallEtaleTopology (Spec (CommRingCat.of A))

def weightedImageChange : image (normEnd r et θ) ⟶ image (normEnd r et η) ⋙ ModuleCat.restrictScalars h :=
  let G := (Functor.whiskeringRight (Scheme.Etale (Spec (.of A)))ᵒᵖ (ModuleCat L) (ModuleCat R)).obj (ModuleCat.restrictScalars h)
  let c := changeFreeSections h (siteObject k r et)
  let square : Arrow.mk (normEnd r et θ) ⟶ Arrow.mk (G.map (normEnd r et η)) :=
    Arrow.homMk' c c (normEnd_coefficientChange h r et θ η compatible).symm
  image.map square ≫ (PreservesImage.iso G (normEnd r et η)).hom

/-- Compatibility of change of coefficients with the inclusion of the
translation image into the free module of the covering. -/
theorem weightedImageChange_inclusion :
    weightedImageChange h r et θ η compatible ≫ Functor.whiskerRight (image.ι (normEnd r et η)) (ModuleCat.restrictScalars h) =
      image.ι (normEnd r et θ) ≫ changeFreeSections h (siteObject k r et) := by
  let G := (Functor.whiskeringRight (Scheme.Etale (Spec (.of A)))ᵒᵖ (ModuleCat L) (ModuleCat R)).obj (ModuleCat.restrictScalars h)
  let c := changeFreeSections h (siteObject k r et)
  let square : Arrow.mk (normEnd r et θ) ⟶ Arrow.mk (G.map (normEnd r et η)) :=
    Arrow.homMk' c c (normEnd_coefficientChange h r et θ η compatible).symm
  change (image.map square ≫ (PreservesImage.iso G _).hom) ≫ G.map _ = _
  rw [Category.assoc, PreservesImage.hom_comp_map_image_ι]
  exact image.map_ι square

/-- The coefficient change is a map of sheaves of modules after
restricting scalars on the target. -/
def changeCharacterSheaf :
    characterSheaf r et θ ⟶ (sheafCompose J (ModuleCat.restrictScalars.{0} h)).obj (characterSheaf r et η) :=
  let e := weightedImageChange h r et θ η compatible ≫
    Functor.whiskerRight (toSheafify J (image (normEnd r et η))) (ModuleCat.restrictScalars h)
  ⟨sheafifyLift J e ((sheafCompose J (ModuleCat.restrictScalars.{0} h)).obj (characterSheaf r et η)).property⟩

theorem changeCharacterSheaf_unit :
    toSheafify J (image (normEnd r et θ)) ≫ (changeCharacterSheaf h r et θ η compatible).hom =
      weightedImageChange h r et θ η compatible ≫
        Functor.whiskerRight (toSheafify J (image (normEnd r et η))) (ModuleCat.restrictScalars h) :=
  toSheafify_sheafifyLift _ _ _

end DimensionGrowth.ArtinSchreierTwist
