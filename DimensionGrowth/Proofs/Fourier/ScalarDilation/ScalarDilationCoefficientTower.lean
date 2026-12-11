/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationArtinSchreier
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierFiniteCoefficients

/-! Dilation of a rational phase parameter respects the maps between the
original dyadic precision levels of its Artin–Schreier sheaf. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.ArtinSchreierTwist
open FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k A R T : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A] [CommRing R] [CommRing T]
    (r s : A) (a : kˣ) (h : algebraMap k A (a:k)*r=s)
    (et : Algebra.Etale A (Cover k r)) (et' : Algebra.Etale A (Cover k s))
    (ψ : AddChar k R) (χ : AddChar k T) (f : R →+* T) (c : ∀ x, f (ψ x) = χ x)
local notation "J" => (Spec (.of A)).smallEtaleTopology
local notation "res" => ModuleCat.restrictScalars.{0} f
local notation "change₀" => changeCharacterSheaf f r et (ψ.mulShift (a:k)) (χ.mulShift (a:k)) (fun x ↦ c ((a:k)*x))
local notation "change₁" => changeCharacterSheaf f s et' ψ χ c
local notation "d₀" => weightedImageChange f r et (ψ.mulShift (a:k)) (χ.mulShift (a:k)) (fun x ↦ c ((a:k)*x))
local notation "d₁" => weightedImageChange f s et' ψ χ c
local notation "pres" ψ:arg => image.map (dilationNormIso r s a h et et' ψ).hom
local notation "scale" ψ:arg => (dilationCharacterSheafIso r s a h et et' ψ).hom

private theorem dilationImage_change :
    (pres ψ) ≫ (d₁) = (d₀) ≫ Functor.whiskerRight (pres χ) (res) := by
  let e := (dilationSiteIso r s a h et et').hom
  have free : (freeSections R _).map e ≫ changeFreeSections f (siteObject k s et') =
      changeFreeSections f (siteObject k r et) ≫ Functor.whiskerRight ((freeSections T _).map e) (res) := by
    apply NatTrans.ext
    funext X
    exact (freeCoefficientChange f).naturality ((shrinkYoneda.map e).app X)
  have inc : (pres ψ) ≫ image.ι (normEnd s et' ψ) = image.ι (normEnd r et (ψ.mulShift (a:k))) ≫
      (freeSections R _).map e := image.map_ι _
  have inc' : (pres χ) ≫ image.ι (normEnd s et' χ) = image.ι (normEnd r et (χ.mulShift (a:k))) ≫
      (freeSections T _).map e := image.map_ι _
  apply (cancel_mono (Functor.whiskerRight (image.ι (normEnd s et' χ)) (res))).mp
  rw [Category.assoc,weightedImageChange_inclusion,← Category.assoc,inc,Category.assoc,free]
  rw [Category.assoc (d₀),← Functor.whiskerRight_comp,inc',Functor.whiskerRight_comp,
    ← Category.assoc (d₀),weightedImageChange_inclusion,Category.assoc]

/-- The same isomorphism on the small site commutes with arbitrary
character-compatible coefficient change. -/
theorem dilationCharacter_changeCoefficients :
    (scale ψ) ≫ (change₁) = (change₀) ≫ (sheafCompose (J) (res)).map (scale χ) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (J) _ _ ((sheafCompose (J) (res)).obj (characterSheaf s et' χ)).property
  change toSheafify (J) _ ≫ sheafifyMap (J) (pres ψ) ≫ (change₁).hom =
    toSheafify (J) _ ≫ (change₀).hom ≫ Functor.whiskerRight (sheafifyMap (J) (pres χ)) (res)
  have η : toSheafify (J) _ ≫ sheafifyMap (J) (pres ψ) = (pres ψ) ≫ toSheafify (J) (image (normEnd s et' ψ)) :=
    (toSheafify_naturality (J) (pres ψ)).symm
  have η' : (pres χ) ≫ toSheafify (J) (image (normEnd s et' χ)) =
      toSheafify (J) (image (normEnd r et (χ.mulShift (a:k)))) ≫ sheafifyMap (J) (pres χ) :=
    toSheafify_naturality (J) (pres χ)
  rw [← Category.assoc,η,Category.assoc,changeCharacterSheaf_unit f s et' ψ χ c,
    ← Category.assoc,dilationImage_change r s a h et et' ψ χ f c,Category.assoc,← Functor.whiskerRight_comp,η',
    Functor.whiskerRight_comp,← Category.assoc]
  rw [← Category.assoc (toSheafify (J) (image (normEnd r et (ψ.mulShift (a:k)))))]
  exact congrArg (· ≫ Functor.whiskerRight (sheafifyMap (J) (pres χ)) (res))
    (changeCharacterSheaf_unit f r et (ψ.mulShift (a:k)) (χ.mulShift (a:k)) _).symm

local notation "θ" n:arg => universal k (ZMod (2^n))
local notation "red" le:arg => reduce k le

/-- Specialization to every transition of the universal tower, including
non-adjacent levels and non-prime finite base fields. -/
theorem dilationCharacter_reduce {m n : ℕ} (le : m ≤ n) :
    (scale (θ n)) ≫ changeCharacterSheaf (red le) s et' (θ n) (θ m) (fun _ ↦ change_universal ..) =
      changeCharacterSheaf (red le) r et ((θ n).mulShift (a:k)) ((θ m).mulShift (a:k)) (fun _ ↦ change_universal ..) ≫
        (sheafCompose (J) (ModuleCat.restrictScalars.{0} (red le))).map (scale (θ m)) :=
  dilationCharacter_changeCoefficients r s a h et et' (θ n) (θ m) (red le) (fun _ ↦ change_universal ..)

end DimensionGrowth.ArtinSchreierTwist
