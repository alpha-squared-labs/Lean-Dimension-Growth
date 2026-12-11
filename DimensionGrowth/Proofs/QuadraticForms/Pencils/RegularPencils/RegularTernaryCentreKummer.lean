/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.FiniteModels
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierTwistCharacter
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.RingTheory.Localization.FractionRing

/-! The quadratic multiplier in the regular ternary centre of the count for a large ternary quadratic block.
Its character remains nontrivial after adjoining the full additive torsor. -/
public noncomputable section
namespace DimensionGrowth.RegularTernaryCentre

/-- The order of the coordinate at its divisor prevents an odd power
from becoming a square in the function field of affine three-space. -/
theorem genericUnit_not_square {K : Type} [Field K] (m : ℕ) (hm : Odd m) :
    ¬ IsSquare ((algebraMap (Poly K 3) (FractionRing (Poly K 3)) (MvPolynomial.X 0)) ^ m) := by
  let R := Poly K 3
  let F := FractionRing R
  let j := algebraMap R F
  let t := (MvPolynomial.X 0 : R)
  have nz : t ≠ 0 := MvPolynomial.X_ne_zero _
  rintro ⟨x, hx⟩
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R x
  have b0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have jb : j b ≠ 0 := by simpa only [map_zero] using (IsFractionRing.injective R F).ne b0
  have e : t ^ m * b ^ 2 = a ^ 2 := by
    apply IsFractionRing.injective R F
    change j (t ^ m * b ^ 2) = j (a ^ 2)
    rw [map_mul, map_pow, map_pow, map_pow]
    change j t ^ m = j a / j b * (j a / j b) at hx
    rw [← sq, div_pow] at hx
    exact (eq_div_iff (pow_ne_zero _ jb)).mp hx
  have a0 : a ≠ 0 := fun h ↦ (mul_ne_zero (pow_ne_zero m nz) (pow_ne_zero 2 b0))
    (by simpa [h] using e)
  have deg := congrArg (MvPolynomial.degreeOf (0 : Fin 3)) e
  rw [MvPolynomial.degreeOf_mul_eq (pow_ne_zero _ nz) (pow_ne_zero _ b0),
    MvPolynomial.degreeOf_pow_eq _ _ _ b0, MvPolynomial.degreeOf_pow_eq _ _ _ a0] at deg
  rw [show MvPolynomial.degreeOf (0 : Fin 3) (t ^ m) = m from MvPolynomial.degreeOf_X_self_pow ..] at deg
  obtain ⟨s,hs⟩ := hm
  omega

/-- In odd characteristic, a generic Galois element acts by the
nonidentity sign on a square root of a nonsquare and fixes a chosen
point of the full Artin--Schreier torsor of any additive phase. -/
theorem exists_sign_fixing_additive {k F Ω : Type} [Field k] [Fintype k] [Field F] [Field Ω]
    [Algebra k F] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω] [Normal F Ω]
    (odd : ringChar k ≠ 2) {u r : F} (ns : ¬ IsSquare u) {v y : Ω}
    (square : v ^ 2 = algebraMap F Ω u) (add : y ^ Fintype.card k - y = algebraMap F Ω r) :
    ∃ g : Ω ≃ₐ[F] Ω, g v = -v ∧ g y = y := by
  let P : Polynomial F := Polynomial.X ^ 2 - Polynomial.C u
  have irr : Irreducible P := irreducible_X_pow_sub_C_of_prime Nat.prime_two
    (fun x e ↦ ns ⟨x, by simpa [sq] using e.symm⟩)
  have root (w : Ω) (hw : w ^ 2 = algebraMap F Ω u) : P = minpoly F w := by
    apply minpoly.eq_of_irreducible_of_monic irr _ (Polynomial.monic_X_pow_sub_C _ (by decide))
    simpa [P] using sub_eq_zero.mpr hw
  obtain ⟨g, hg⟩ := (show IsConjRoot F (-v) v from (root (-v) (by simpa using square)).symm.trans
    (root v square)).exists_algEquiv
  have g2 : (g ^ 2) v = v := by simp [sq, AlgEquiv.mul_apply, hg]
  have fix (s : ℕ) : ((g ^ 2) ^ s) v = v := by
    induction s with
    | zero => rfl
    | succ s ih => rw [pow_succ, AlgEquiv.mul_apply, g2, ih]
  refine ⟨g ^ Fintype.card k, ?_, ?_⟩
  · obtain ⟨s,hs⟩ := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two odd)
    rw [hs, pow_succ, pow_mul, AlgEquiv.mul_apply, hg, map_neg, fix]
  · have killed : ArtinSchreierTwist.translation add (g ^ Fintype.card k) = 1 := by
      rw [map_pow]
      simpa only [Fintype.card_congr (Multiplicative.toAdd : Multiplicative k ≃ k)] using
        pow_card_eq_one (x := ArtinSchreierTwist.translation add g)
    have spec := ArtinSchreierTwist.translation_spec add (g ^ Fintype.card k)
    rw [killed] at spec
    exact sub_eq_zero.mp (by simpa using spec.symm)

/-- At the generic point of the original three-space, the sign is still
nontrivial on an element fixing the full additive torsor. The rational
Gauss phase, including each choice of the three frequencies, is allowed. -/
theorem genericSign_after_additive {k : Type} [Field k] [Fintype k]
    (odd : ringChar k ≠ 2) (m : ℕ) (hm : Odd m) (r : FractionRing (Poly (Alg k) 3)) :
    let F := FractionRing (Poly (Alg k) 3)
    let Ω := AlgebraicClosure F
    let u := (algebraMap (Poly (Alg k) 3) F (MvPolynomial.X 0)) ^ m
    ∃ (v y : Ω) (g : Ω ≃ₐ[F] Ω), v ^ 2 = algebraMap F Ω u ∧
      y ^ Fintype.card k - y = algebraMap F Ω r ∧ g y = y ∧ g v = -v ∧ g v ≠ v := by
  intro F Ω u
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F Ω u) (by decide : 0 < 2)
  obtain ⟨y, hy⟩ := ArtinSchreierTwist.exists_root k Ω (algebraMap F Ω r)
  obtain ⟨g, sign, fix⟩ := exists_sign_fixing_additive odd (genericUnit_not_square m hm) hv hy
  refine ⟨v,y,g,hv,hy,fix,sign,?_⟩
  have u0 : u ≠ 0 := fun h ↦ genericUnit_not_square m hm ⟨0, by simpa using h⟩
  have v0 : v ≠ 0 := fun h ↦ ((map_ne_zero (algebraMap F Ω)).mpr u0) (by simpa [h] using hv.symm)
  have two : (2 : Ω) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)
  rw [sign]
  intro h
  exact (mul_ne_zero two v0) (by linear_combination -h)

end DimensionGrowth.RegularTernaryCentre
