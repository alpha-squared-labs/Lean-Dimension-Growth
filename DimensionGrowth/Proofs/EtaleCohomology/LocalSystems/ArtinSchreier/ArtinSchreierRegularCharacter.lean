/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierOddDegreeRetract
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierGroupRingDual
public import Mathlib.CategoryTheory.Sites.Adjunction

/-! The universal character over the regular group ring, restricted to ordinary
coefficients, is the permutation sheaf of the Artin–Schreier cover. Translation
of the cover by a corresponds to multiplication by [-a]. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical
namespace DimensionGrowth.ArtinSchreierTwist
open FiniteCoefficients

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
    (r : A) (et : Algebra.Etale A (Cover k r)) (R : Type) [CommRing R]
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Λ" => FiniteCoefficients.Ring k R
local notation "χ" => universal k R
local notation "S" => Spec (CommRingCat.of A)
local notation "π" => siteObject k r et
local notation "J" => (S).smallEtaleTopology
local notation "F" B:arg => freeSections B (S)
local notation "N" => normEnd r et (χ)
local notation "D" a:arg => siteDeck k r et a
local notation "res" => ModuleCat.restrictScalars.{0} (algebraMap R Λ)
local notation "W" => (Functor.whiskeringRight (S).Etaleᵒᵖ _ _).obj (res)

theorem siteDeck_zero : D 0 = 𝟙 π := by
  have e : (deck k r 0).val = RingHom.id _ := by
    apply AdjoinRoot.ringHom_ext
    · exact (deck k r 0).property
    · simp [deck_generator, generator]
  apply MorphismProperty.Over.Hom.ext
  change Spec.map (CommRingCat.ofHom (deck k r 0).val) = 𝟙 _
  rw [e]
  exact Spec.map_id _

/-- Sending a section to its universal weighted orbit. -/
def regularCharacterMap : (F R).obj π ⟶ (W).obj (image N) :=
  changeFreeSections (algebraMap R Λ) π ≫ (W).map (factorThruImage N)

private theorem translate_factor (a : k) :
    (F Λ).map (D a) ≫ factorThruImage N = χ (-a) • factorThruImage N := by
  apply (cancel_mono (image.ι N)).mp
  rw [Category.assoc, image.fac, Linear.smul_comp, image.fac]
  have h := congrArg (χ (-a) • ·) (weightedDeck_norm r et (χ) a)
  simpa only [Linear.smul_comp, smul_smul, ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one, one_smul] using h

private theorem translate_free (a : k) :
    (F R).map (D a) ≫ changeFreeSections (algebraMap R Λ) π =
      changeFreeSections (algebraMap R Λ) π ≫ (W).map ((F Λ).map (D a)) := by
  apply NatTrans.ext
  funext U
  exact (freeCoefficientChange (algebraMap R Λ)).naturality ((shrinkYoneda.{0}.map (D a)).app U)

theorem regularCharacterMap_translate (a : k) :
    (F R).map (D a) ≫ regularCharacterMap r et R =
      regularCharacterMap r et R ≫ (W).map (χ (-a) • 𝟙 (image N)) := by
  rw [regularCharacterMap, ← Category.assoc, translate_free, Category.assoc, ← Functor.map_comp,
    Category.assoc, ← Functor.map_comp, Linear.comp_smul, Category.comp_id, translate_factor]

private theorem orbit_basis (U : (S).Etaleᵒᵖ) (x : (shrinkYoneda.{0}.obj π).obj U) :
    ((N).app U) (ModuleCat.freeMk x) =
      ∑ a : k, χ a • ModuleCat.freeMk (R := Λ) ((shrinkYoneda.{0}.map (D a)).app U x) := by
  simp only [normEnd, NatTrans.app_sum, NatTrans.app_smul, ModuleCat.hom_sum, ModuleCat.hom_smul]
  change (∑ a : k, χ a • ((ModuleCat.free Λ).map ((shrinkYoneda.{0}.map (D a)).app U)).hom :
    (ModuleCat.free Λ).obj _ →ₗ[Λ] (ModuleCat.free Λ).obj _) (ModuleCat.freeMk x) = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ModuleCat.free_map_apply]

private theorem regularCharacterMap_injective (U : (S).Etaleᵒᵖ) :
    Function.Injective ((regularCharacterMap r et R).app U) := by
  let Y := (shrinkYoneda.{0}.obj π).obj U
  let p := identityCoefficient R (Multiplicative k)
  let extract := Finsupp.mapRange.linearMap (α:=Y) p
  let read : (res).obj ((ModuleCat.free Λ).obj Y) ⟶ (ModuleCat.free R).obj Y :=
    ModuleCat.ofHom (X := (res).obj ((ModuleCat.free Λ).obj Y)) (Y := (ModuleCat.free R).obj Y) {
      toFun := fun x ↦ extract x
      map_add' := map_add extract
      map_smul' := fun s x ↦ by
        have eq (v : Y →₀ Λ) : extract (algebraMap R Λ s • v) = s • extract v := by
          rw [IsScalarTower.algebraMap_smul, map_smul]
        exact eq x }
  let inc := (W).map (image.ι N)
  have eq : (regularCharacterMap r et R).app U ≫ inc.app U ≫ read = 𝟙 _ := by
    apply ModuleCat.free_hom_ext
    intro x
    have composed : regularCharacterMap r et R ≫ inc =
        changeFreeSections (algebraMap R Λ) π ≫ (W).map N := by
      rw [regularCharacterMap,Category.assoc,← Functor.map_comp,image.fac]
    have hx := ConcreteCategory.congr_hom (NatTrans.congr_app composed U) (ModuleCat.freeMk x)
    change read (inc.app U ((regularCharacterMap r et R).app U (ModuleCat.freeMk x))) = _
    rw [show inc.app U ((regularCharacterMap r et R).app U (ModuleCat.freeMk x)) =
      ((N).app U (ModuleCat.freeMk x) : (ModuleCat.free Λ).obj Y) from
      hx.trans (congrArg ((N).app U) (changeFreeModule_basis (algebraMap R Λ) Y x))]
    change (Finsupp.mapRange.linearMap p) ((N).app U (ModuleCat.freeMk x)) = ModuleCat.freeMk x
    rw [orbit_basis, map_sum, Finset.sum_eq_single (0:k)]
    · have atZero : (shrinkYoneda.{0}.map (D 0)).app U x = x := by
        rw [siteDeck_zero]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (shrinkYoneda.{0}.map_id π) U) x
      rw [atZero,AddChar.map_zero_eq_one,one_smul]
      change Finsupp.mapRange p p.map_zero (Finsupp.single x 1) = Finsupp.single x 1
      rw [Finsupp.mapRange_single]
      congr 1
      change (1:Λ).coeff 1 = 1
      simp
    · intro a _ nz
      change Finsupp.mapRange p p.map_zero (χ a • Finsupp.single _ (1:Λ)) = 0
      rw [Finsupp.smul_single,smul_eq_mul,mul_one,Finsupp.mapRange_single]
      change Finsupp.single _ ((MonoidAlgebra.single (Multiplicative.ofAdd a) (1:R)).coeff 1) = 0
      simp [nz]
    · simp
  exact Function.LeftInverse.injective (g := fun y ↦ read (inc.app U y))
    (fun x ↦ ConcreteCategory.congr_hom eq x)

private theorem regularCharacterMap_surjective (U : (S).Etaleᵒᵖ) :
    Function.Surjective ((regularCharacterMap r et R).app U) := by
  let Y := (shrinkYoneda.{0}.obj π).obj U
  let f := (regularCharacterMap r et R).app U
  let p : (Y →₀ Λ) →ₗ[Λ] (image N).obj U := ((factorThruImage N).app U).hom
  intro z
  obtain ⟨v,rfl⟩ := ((ModuleCat.epi_iff_surjective ((factorThruImage N).app U)).mp inferInstance) z
  change p v ∈ LinearMap.range f.hom
  induction (v : Y →₀ Λ) using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact (LinearMap.range f.hom).zero_mem
  | add x y hx hy => rw [map_add]; exact (LinearMap.range f.hom).add_mem hx hy
  | single x c =>
    induction c using MonoidAlgebra.induction_on with
    | of g =>
      let a := -g.toAdd
      refine ⟨ModuleCat.freeMk ((shrinkYoneda.{0}.map (D a)).app U x),?_⟩
      have eq := ConcreteCategory.congr_hom (NatTrans.congr_app (regularCharacterMap_translate r et R a) U)
        (ModuleCat.freeMk x)
      have basis : f (ModuleCat.freeMk x) = p (ModuleCat.freeMk (R:=Λ) x) :=
        congrArg p (changeFreeModule_basis (algebraMap R Λ) Y x)
      change f ((ModuleCat.free R).map ((shrinkYoneda.{0}.map (D a)).app U) (ModuleCat.freeMk x)) =
        χ (-a) • (show (image N).obj U from f (ModuleCat.freeMk x)) at eq
      rw [ModuleCat.free_map_apply, basis] at eq
      exact eq.trans ((p.map_smul (χ (-a)) _).symm.trans (congrArg p (by
        simp only [a,neg_neg,ModuleCat.freeMk,Finsupp.smul_single,smul_eq_mul,mul_one]; rfl)))
    | add c d hc hd => rw [Finsupp.single_add,map_add]; exact (LinearMap.range f.hom).add_mem hc hd
    | smul s c hc =>
      rw [← IsScalarTower.algebraMap_smul Λ s c, ← Finsupp.smul_single, p.map_smul]
      exact (LinearMap.range f.hom).smul_mem s hc

instance : IsIso (regularCharacterMap r et R) := by
  have (U : (S).Etaleᵒᵖ) : IsIso ((regularCharacterMap r et R).app U) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨regularCharacterMap_injective r et R U,
      regularCharacterMap_surjective r et R U⟩
  exact NatIso.isIso_of_isIso_app _

/-- Over ordinary coefficients the sheaf underlying the universal character
is the free module sheaf on the original finite étale cover. -/
def regularCharacterSheafIso :
    (presheafToSheaf J _).obj ((F R).obj π) ≅ (sheafCompose J (res)).obj (characterSheaf r et (χ)) :=
  (presheafToSheaf J _).mapIso (asIso (regularCharacterMap r et R)) ≪≫
    (sheafComposeNatIso J (res) (sheafificationAdjunction _ _) (sheafificationAdjunction _ _)).app (image N)

/-- On actual sheaves the positive geometric deck translation is the inverse
universal group element. This fixes the sign before taking cohomology. -/
theorem regularCharacterSheafIso_translate (a : k) :
    (presheafToSheaf J _).map ((F R).map (D a)) ≫ (regularCharacterSheafIso r et R).hom =
      (regularCharacterSheafIso r et R).hom ≫ (sheafCompose J (res)).map
        ((presheafToSheaf J _).map (χ (-a) • 𝟙 (image N))) := by
  let s := χ (-a) • 𝟙 (image N)
  let b := sheafComposeNatIso J (res) (sheafificationAdjunction _ _) (sheafificationAdjunction _ _)
  let T := presheafToSheaf J (ModuleCat.{0} R)
  change T.map ((F R).map (D a)) ≫ T.map (regularCharacterMap r et R) ≫ b.hom.app _ =
    (T.map (regularCharacterMap r et R) ≫ b.hom.app _) ≫ _
  rw [← Category.assoc, ← T.map_comp, regularCharacterMap_translate, T.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg (T.map (regularCharacterMap r et R) ≫ ·) (b.hom.naturality s)

end DimensionGrowth.ArtinSchreierTwist
