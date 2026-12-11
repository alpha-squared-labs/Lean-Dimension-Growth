/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleCharacter
public import TauCeti.RingTheory.Etale.AdjoinRoot
import Mathlib.Tactic

/-! The square-root cover used in `Claim.quadraticTwistSupport` as a genuine small étale object.
At integral coefficient levels the sign norm squares to twice itself.
Consequently inclusion and transfer on its image compose to multiplication
by two, also when two is not a unit in the coefficient ring. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth.KummerSign
set_option quotPrecheck false

variable {A : Type} [CommRing A] (u : A)
abbrev equation := X^2 - C u
abbrev Cover := AdjoinRoot (equation u)

theorem root_square : AdjoinRoot.root (equation u) ^ 2 = algebraMap A (Cover u) u := by
  simpa only [equation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero,
    AdjoinRoot.algebraMap_eq] using AdjoinRoot.eval₂_root (equation u)

/-- The same algebra works on every chart on which the original twisting
function and two are units, including reducible affine charts. -/
theorem cover_finiteEtale [Nontrivial A] (hu : IsUnit u) (two : IsUnit (2:A)) :
    Algebra.Etale A (Cover u) ∧ Nonempty (Module.Basis (Fin 2) A (Cover u)) := by
  have mon : (equation u).Monic := monic_X_pow_sub_C _ (by decide)
  have deg : (equation u).natDegree = 2 := natDegree_X_pow_sub_C ..
  have rootUnit : IsUnit (AdjoinRoot.root (equation u)) := by
    apply isUnit_of_dvd_unit (dvd_pow_self _ (by decide : 2 ≠ 0))
    rw [root_square]
    exact hu.map _
  have sep : (equation u).Separable := by
    apply separable_iff_isUnit_mk_derivative.mpr
    have eq : AdjoinRoot.mk (equation u) (equation u).derivative =
        (2 : Cover u) * AdjoinRoot.root (equation u) := by
      simp [equation, one_add_one_eq_two]
      rw [map_ofNat]
    rw [eq]
    exact (show IsUnit (2 : Cover u) by simpa only [map_ofNat] using two.map (algebraMap A (Cover u))).mul rootUnit
  exact ⟨mon.etale_adjoinRoot_iff.mpr sep, ⟨(AdjoinRoot.powerBasisAux' mon).reindex (finCongr deg)⟩⟩

def conjugation : Cover u →ₐ[A] Cover u :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId A _) (-AdjoinRoot.root (equation u)) (by
    simp only [equation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, neg_sq, sub_eq_zero]
    exact root_square u)

@[simp] theorem conjugation_root : conjugation u (AdjoinRoot.root (equation u)) =
    -AdjoinRoot.root (equation u) := by
  unfold conjugation
  simp [AdjoinRoot.liftAlgHom]

theorem conjugation_square : (conjugation u).comp (conjugation u) = AlgHom.id A (Cover u) := by
  apply AdjoinRoot.algHom_ext
  simp

variable (et : Algebra.Etale A (Cover u))
abbrev siteObject := AffineEtaleStalk.siteObject A (Cover u) et
def deck : siteObject u et ⟶ siteObject u et :=
  AffineEtaleStalk.siteMap et et (conjugation u)

theorem deck_square : deck u et ≫ deck u et = 𝟙 _ := by
  apply MorphismProperty.Over.Hom.ext
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  exact congrArg (fun f : Cover u →ₐ[A] Cover u ↦ CommRingCat.ofHom f.toRingHom)
    (conjugation_square u)

variable (Λ : Type) [CommRing Λ]
local notation "F" => ArtinSchreierTwist.freeSections Λ (Spec (.of A))

def signNorm : (F).obj (siteObject u et) ⟶ (F).obj (siteObject u et) :=
  𝟙 _ - (F).map (deck u et)

theorem signNorm_square : signNorm u et Λ ≫ signNorm u et Λ =
    signNorm u et Λ + signNorm u et Λ := by
  have d : (F).map (deck u et) ≫ (F).map (deck u et) = 𝟙 _ :=
    ((F).map_comp _ _).symm.trans ((congrArg (F).map (deck_square u et)).trans ((F).map_id _))
  simp only [signNorm, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id, d]
  abel

abbrev signSheaf :=
  (presheafToSheaf (Scheme.smallEtaleTopology (Spec (.of A))) (ModuleCat Λ)).obj (image (signNorm u et Λ))

abbrev permutationSheaf :=
  (presheafToSheaf (Scheme.smallEtaleTopology (Spec (.of A))) (ModuleCat Λ)).obj ((F).obj (siteObject u et))

def inclusion : signSheaf u et Λ ⟶ permutationSheaf u et Λ :=
  (presheafToSheaf _ _).map (image.ι (signNorm u et Λ))

def transfer : permutationSheaf u et Λ ⟶ signSheaf u et Λ :=
  (presheafToSheaf _ _).map (factorThruImage (signNorm u et Λ))

theorem inclusion_transfer : inclusion u et Λ ≫ transfer u et Λ = 𝟙 _ + 𝟙 _ := by
  let N := signNorm u et Λ
  have h : image.ι N ≫ factorThruImage N = 𝟙 _ + 𝟙 _ := by
    apply (cancel_epi (factorThruImage N)).mp
    apply (cancel_mono (image.ι N)).mp
    simpa only [Category.assoc, image.fac, image.fac_assoc, Preadditive.add_comp,
      Preadditive.comp_add, Category.comp_id, Category.id_comp] using signNorm_square u et Λ
  let L := presheafToSheaf (Scheme.smallEtaleTopology (Spec (.of A))) (ModuleCat Λ)
  change L.map (image.ι N) ≫ L.map (factorThruImage N) = _
  rw [← L.map_comp,h,L.map_add,L.map_id]

end DimensionGrowth.KummerSign
