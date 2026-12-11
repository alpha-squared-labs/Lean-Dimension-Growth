/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreMonodromy
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.Kummer.KummerFiniteCompactification
public import Mathlib.FieldTheory.RatFunc.Degree

/-! The same quadratic obstruction on every punctured parameter line
over a geometric coefficient extension. -/
public noncomputable section
open AlgebraicGeometry Polynomial CategoryTheory
namespace DimensionGrowth.RegularTernaryCentre
open BettiPhaseGraph ArtinSchreierTwist.SchemeMonodromy
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The degree at infinity detects every odd power of the coordinate
after any extension of the field of constants. -/
theorem lineUnit_not_square (E : Type) [Field E] (m : ℕ) (hm : Odd m) :
    ¬ IsSquare ((RatFunc.X : RatFunc E)^m) := by
  rintro ⟨v,hv⟩
  have xp : (RatFunc.X : RatFunc E)^m ≠ 0 := pow_ne_zero m RatFunc.X_ne_zero
  have nz : v ≠ 0 := fun h ↦ xp (by simpa only [h,zero_mul] using hv)
  have deg := congrArg RatFunc.intDegree hv
  rw [← RatFunc.algebraMap_X,← map_pow,RatFunc.intDegree_polynomial,natDegree_X_pow,RatFunc.intDegree_mul nz nz] at deg
  obtain ⟨s,hs⟩ := hm
  omega

variable {k E : Type} [Field k] [Fintype k] [Field E]
variable (D : Polynomial E) (nz : D ≠ 0)
local notation "A" => Localization.Away D
local notation "t" => algebraMap (Polynomial E) (A) Polynomial.X
local notation "F" => RatFunc E
local notation "Ω" => AlgebraicClosure (F)

/-- The generic geometric point of the punctured parameter line. -/
def puncturedLineGenericMap : (A) →+* (F) :=
  IsLocalization.Away.lift D (g := algebraMap _ _)
    (isUnit_iff_ne_zero.mpr (fun h ↦ nz ((IsFractionRing.injective (Polynomial E) (F)) (h.trans (map_zero _).symm))))

local notation "jF" => puncturedLineGenericMap D nz
local notation "z" => basePoint ((algebraMap (F) (Ω)).comp (jF))

/-- On every line fibre where the first coordinate is a unit, the same
geometric element acts negatively on the signed local systems of all
regular phases, before choosing the residual coefficients. -/
theorem puncturedLine_signedCharacter [Algebra k (Localization.Away D)] (m : ℕ) (hm : Odd m)
    (ht : IsUnit (t)) (odd : ringChar k ≠ 2) :
    letI := Localization.Away.isDomain nz
    let two : IsUnit (2 : A) := by simpa only [map_ofNat] using
      (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k (A))
    ∃ g : EtaleFundamentalGroup (Spec (.of (A))) (z), ∀ (r : A) (S : Type) [CommRing S] (χ : AddChar k S),
      signedFiniteCharacter ((t)^m) (ht.pow m) two r χ (z) g = -1 := by
  let := Localization.Away.isDomain nz
  intro two
  let U := (RatFunc.X : RatFunc E)^m
  have nonsquare := lineUnit_not_square E m hm
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (F) (Ω) U) (by decide : 0 < 2)
  let P : Polynomial (F) := Polynomial.X^2 - Polynomial.C U
  have irr : Irreducible P := irreducible_X_pow_sub_C_of_prime Nat.prime_two
    (fun x e ↦ nonsquare ⟨x,by simpa only [sq] using e.symm⟩)
  have root (w : Ω) (hw : w^2 = algebraMap (F) (Ω) U) : P = minpoly (F) w := by
    apply minpoly.eq_of_irreducible_of_monic irr _ (monic_X_pow_sub_C _ (by decide))
    simpa [P] using sub_eq_zero.mpr hw
  obtain ⟨τ,flip⟩ := (show IsConjRoot (F) (-v) v from (root (-v) (by simpa using hv)).symm.trans
    (root v hv)).exists_algEquiv
  have coord : (jF) (t) = RatFunc.X := (IsLocalization.Away.lift_eq D _ _).trans RatFunc.algebraMap_X
  apply signedCharacters_of_genericFlip (jF) ((t)^m) (ht.pow m) two τ v _ flip odd
  simpa only [RingHom.comp_apply,map_pow,coord,U] using hv

end DimensionGrowth.RegularTernaryCentre
