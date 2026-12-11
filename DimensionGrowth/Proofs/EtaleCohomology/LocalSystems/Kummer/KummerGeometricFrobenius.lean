/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerSignStalk
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleFrobenius
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! On the actual geometric stalk of the sign sheaf the geometric
Frobenius at a rational point acts by the original quadratic character. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace DimensionGrowth.KummerSign
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A] (u : A) (et : Algebra.Etale A (Cover u))
variable (R : Type) [CommRing R]
local notation "Y" => siteObject u et
local notation "P" => ArtinSchreierTwist.freeSections R (Spec (CommRingCat.of A))
local notation "N" => signNorm u et R
local notation "δ" => (P).map (deck u et)
variable (Φ : (Spec (CommRingCat.of A)).smallEtaleTopology.Point)

/-- Record the coefficients of a sign vector on the two geometric lifts. -/
def signToFree : Φ.sheafFiber.obj (signSheaf u et R) ⟶ (ModuleCat.free R).obj (Φ.fiber.obj Y) :=
  (Φ.presheafToSheafCompSheafFiberIso (ModuleCat R)).hom.app _ ≫
    Φ.presheafFiber.map (image.ι N) ≫ (ArtinSchreierTwist.freeFibre R _ Φ).hom.app Y

instance : Mono (signToFree u et R Φ) := by unfold signToFree; infer_instance

theorem signToFree_pointMap (g : Φ ⟶ Φ) :
    g.sheafFiber.app (signSheaf u et R) ≫ signToFree u et R Φ =
      signToFree u et R Φ ≫ (ModuleCat.free R).map (g.hom.app Y) := by
  let h₁ := AffineEtaleStalk.sheafifyFibre_pointMap g (image N)
  let h₂ := g.presheafFiber.naturality (image.ι N)
  let h₃ := ArtinSchreierTwist.freeFibre_pointMap R g Y
  simp only [signToFree,Category.assoc]
  rw [reassoc_of% h₁,← reassoc_of% h₂,h₃]

/-- The involution of the quadratic cover negates the sign line at every
coefficient precision. -/
theorem signToFree_deck :
    signToFree u et R Φ ≫ (ModuleCat.free R).map (Φ.fiber.map (deck u et)) = - signToFree u et R Φ := by
  have d : δ ≫ δ = 𝟙 _ := ((P).map_comp _ _).symm.trans
    ((congrArg (P).map (deck_square u et)).trans ((P).map_id _))
  have s : image.ι N ≫ δ = - image.ι N := by
    apply (cancel_epi (factorThruImage N)).mp
    rw [←Category.assoc,image.fac,Preadditive.comp_neg,image.fac]
    simp only [signNorm,Preadditive.sub_comp,Category.id_comp,d,neg_sub]
  let F := Φ.presheafFiber (A := ModuleCat R)
  let : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  let : F.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let e := (ArtinSchreierTwist.freeFibre R _ Φ).hom.app Y
  have nat : e ≫ (ModuleCat.free R).map (Φ.fiber.map (deck u et)) = F.map δ ≫ e :=
    ((ArtinSchreierTwist.freeFibre R _ Φ).hom.naturality (deck u et)).symm
  let h := (Φ.presheafToSheafCompSheafFiberIso (ModuleCat R)).hom.app (image N)
  change (h ≫ F.map (image.ι N) ≫ e) ≫ _ = - (h ≫ F.map (image.ι N) ≫ e)
  rw [Category.assoc,Category.assoc,nat,← F.map_comp_assoc,s,F.map_neg,Preadditive.neg_comp,Preadditive.comp_neg]

variable {k Ω : Type} [Field k] [Fintype k] [DecidableEq k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  [Algebra.IsAlgebraic k Ω] (f : A →+* k)
local notation "φ" => (algebraMap k Ω).comp f
local notation "Ψ" => AffineEtaleStalk.geometricPoint (Ω := Ω) f
local notation "Fr" => FiniteField.frobeniusAlgEquivOfAlgebraic k Ω

theorem geometricFrobenius_root (odd : ringChar k ≠ 2) (hu : IsUnit u)
    (x : (Ψ).fiber.obj Y) : (liftRoot u et φ ((AffineEtaleStalk.pointMap f (Fr)⁻¹).hom.app Y x) : Ω) =
      (quadraticChar k (f u) : Ω) * (liftRoot u et φ x : Ω) := by
  let a : Ω := liftRoot u et φ x
  let q := Fintype.card k
  have pow : a^2 = algebraMap k Ω (f u) := (liftRoot u et φ x).property
  have oddq := FiniteField.odd_card_of_char_ne_two odd
  have z : q = 2*(q/2)+1 := by dsimp only [q]; omega
  have euler := congrArg (algebraMap k Ω) (quadraticChar_eq_pow_of_char_ne_two' odd (f u))
  rw [map_intCast,map_pow] at euler
  have mov : (Fr) a = (quadraticChar k (f u) : Ω)*a := by
    change a^q = _
    conv_lhs => rw [z,pow_succ,pow_mul,pow,← euler]
  have sign := quadraticChar_sq_one (hu.map f).ne_zero
  have sq : (quadraticChar k (f u) : Ω)^2 = 1 := by rw [← Int.cast_pow,sign,Int.cast_one]
  have geo : ((Fr)⁻¹) a = (quadraticChar k (f u) : Ω)*a := by
    apply (Fr).injective
    change (Fr) ((Fr).symm a) = _
    rw [AlgEquiv.apply_symm_apply,map_mul,map_intCast,mov,←mul_assoc,←pow_two,sq,one_mul]
  exact (DFunLike.congr_fun (AffineEtaleStalk.geometricPointsEquiv_galois f (Fr)⁻¹ (Cover u) et x)
    (AdjoinRoot.root (equation u))).trans geo

/-- Geometric Frobenius acts by the quadratic character on the actual
rank-one small-étale stalk, including over the binary coefficient rings. -/
theorem signStalk_geometricFrobenius (odd : ringChar k ≠ 2) (hu : IsUnit u) :
    (AffineEtaleStalk.pointMap f (Fr)⁻¹).sheafFiber.app (signSheaf u et R) =
      (quadraticChar k (f u) : R) • 𝟙 _ := by
  let g := AffineEtaleStalk.pointMap f (Fr)⁻¹
  let i := signToFree u et R (Ψ)
  apply (cancel_mono i).mp
  rw [signToFree_pointMap]
  rcases sq_eq_one_iff.mp (quadraticChar_sq_one (hu.map f).ne_zero) with pos | neg
  · have act : g.hom.app Y = 𝟙 _ := by
      ext x
      apply (liftRoot u et φ).injective
      apply Subtype.ext
      change (liftRoot u et φ ((AffineEtaleStalk.pointMap f (Fr)⁻¹).hom.app Y x) : Ω) = (liftRoot u et φ x : Ω)
      simpa only [pos,Int.cast_one,one_mul] using geometricFrobenius_root (Ω := Ω) u et f odd hu x
    rw [show (AffineEtaleStalk.pointMap f (Fr)⁻¹).hom.app Y = _ from act,(ModuleCat.free R).map_id,
      pos,Int.cast_one,one_smul,Category.id_comp,Category.comp_id]
  · have act : g.hom.app Y = (Ψ).fiber.map (deck u et) := by
      ext x
      apply (liftRoot u et φ).injective
      apply Subtype.ext
      have val := geometricFrobenius_root (Ω := Ω) u et f odd hu x
      simp only [neg,Int.cast_neg,Int.cast_one,neg_one_mul] at val
      exact val.trans (deck_root u et φ x).symm
    rw [show (AffineEtaleStalk.pointMap f (Fr)⁻¹).hom.app Y = _ from act,signToFree_deck,neg,Int.cast_neg,
      Int.cast_one,neg_smul,one_smul,Preadditive.neg_comp,Category.id_comp]

end DimensionGrowth.KummerSign
