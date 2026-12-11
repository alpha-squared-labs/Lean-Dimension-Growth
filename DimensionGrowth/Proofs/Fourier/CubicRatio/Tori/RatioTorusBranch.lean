/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioRamifiedPullback
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Localization.Ideal

/-! The two quadratic ratio maps on the punctured line in the count with a plane in the base and
the six-variable regular-pencil count. -/

public noncomputable section
open Polynomial
open scoped TensorProduct
namespace DimensionGrowth

variable {k : Type*} [Field k]

private theorem torus_normal : IsIntegrallyClosed (LaurentPolynomial k) :=
  isIntegrallyClosed_of_isLocalization (LaurentPolynomial k) (Submonoid.powers (X : k[X]))
    (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero)

/-- At each nonzero scalar, evaluation cuts out a principal maximal ideal on the torus.
Membership of a polynomial in its Laurent extension is still detected by evaluation. -/
theorem ratioTorus_point {a : k} (ha : a ≠ 0) :
    (Ideal.span {(X - C a).toLaurent}).IsMaximal ∧
    ∀ h : k[X], h.toLaurent ∈ Ideal.span {(X - C a).toLaurent} ↔ h.eval a = 0 := by
  let P : Ideal k[X] := RingHom.ker (evalRingHom a)
  have : P.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun x ↦ ⟨C x, by simp⟩)
  have disjoint : Disjoint (Submonoid.powers (X : k[X]) : Set k[X]) (P : Set k[X]) := by
    rw [Ideal.disjoint_powers_iff_notMem_of_isPrime]
    simpa [P, RingHom.mem_ker] using ha
  have mapped : P.map (algebraMap k[X] (LaurentPolynomial k)) = Ideal.span {(X - C a).toLaurent} := by
    simp [P, ker_evalRingHom, Ideal.map_span]
  rw [← mapped]
  refine ⟨IsLocalization.isMaximal_of_isMaximal_disjoint _ _ P disjoint, fun h ↦ ?_⟩
  change h ∈ (P.map (algebraMap k[X] (LaurentPolynomial k))).under k[X] ↔ _
  rw [IsLocalization.under_map_of_isPrime_disjoint _ _ (inferInstance : P.IsPrime) disjoint]
  rfl

variable (B : Type*) [CommRing B] [Algebra (LaurentPolynomial k) B]
  [Algebra.Etale (LaurentPolynomial k) B] [Module.Finite (LaurentPolynomial k) B]
  [ConnectedSpace (PrimeSpectrum B)]

local notation "E" => FractionRing (LaurentPolynomial k) ⊗[LaurentPolynomial k] B

/-- After any connected finite étale base change of the torus, a polynomial with a
simple root at a nonzero scalar is a nonsquare in the generic fibre. -/
theorem ratioTorus_simpleRoot {a : k} (ha : a ≠ 0) (h : k[X]) (hv : h.eval a ≠ 0)
    (y : E) : y ^ 2 ≠ algebraMap (LaurentPolynomial k) E (((X - C a) * h).toLaurent) := by
  have := torus_normal (k := k)
  have branch := ratioTorus_point ha
  rw [map_mul]
  apply ratioEtale_simpleBranch (LaurentPolynomial k) (FractionRing (LaurentPolynomial k)) B
  · exact fun e ↦ X_sub_C_ne_zero a (toLaurent_injective (e.trans (map_zero _).symm))
  · exact branch.1
  · exact (branch.2 h).not.mpr hv

/-- The discriminant of the first ratio map, multiplied by the square of the
torus coordinate, is `v(v−4U)`. Its simple root is `v=4U`. -/
theorem ratioTorus_firstDiscriminant (U : k) (hU : U ≠ 0) (odd : (2 : k) ≠ 0)
    (y : E) : y ^ 2 ≠ algebraMap (LaurentPolynomial k) E ((X * (X - C (4 * U))).toLaurent) := by
  have h4 : (4 : k) ≠ 0 := by simpa [show (4 : k) = 2 * 2 by ring] using mul_ne_zero odd odd
  rw [mul_comm X]
  exact ratioTorus_simpleRoot B (mul_ne_zero h4 hU) X (by simpa using mul_ne_zero h4 hU) y

/-- The conic discriminant `1−4Uλ²` retains a simple nonzero root after every
connected finite étale base change, in arbitrary odd characteristic. -/
theorem ratioTorus_conicDiscriminant [IsAlgClosed k] (U : k) (hU : U ≠ 0) (odd : (2 : k) ≠ 0)
    (y : E) : y ^ 2 ≠ algebraMap (LaurentPolynomial k) E ((1 - C (4 * U) * X ^ 2).toLaurent) := by
  have h4 : (4 : k) ≠ 0 := by simpa [show (4 : k) = 2 * 2 by ring] using mul_ne_zero odd odd
  have hu := mul_ne_zero h4 hU
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (4 * U)⁻¹ zero_lt_two
  have ha₀ : a ≠ 0 := fun e ↦ inv_ne_zero hu (by simpa [e] using ha.symm)
  have ha₁ : 4 * U * a ^ 2 = 1 := by rw [ha, mul_inv_cancel₀ hu]
  have factor : (1 - C (4 * U) * X ^ 2 : k[X]) =
      (X - C a) * (-C (4 * U) * (X + C a)) := by
    have hc := congrArg (C : k →+* k[X]) ha₁
    simp only [map_mul, map_pow, map_one] at hc ⊢
    linear_combination -hc
  rw [factor]
  apply ratioTorus_simpleRoot B ha₀
  simp only [eval_mul, eval_neg, eval_C, eval_add, eval_X, ← two_mul]
  exact mul_ne_zero (neg_ne_zero.mpr hu) (mul_ne_zero odd ha₀)

/-- The affine coordinate ring of `ρ(1−ρ)=c` after base change to `B`. -/
abbrev ratioTorusCover (c : LaurentPolynomial k) :=
  AdjoinRoot (X ^ 2 - (X - C (algebraMap (LaurentPolynomial k) B c)))

/-- Pulling a connected finite étale cover of the torus back along
`v=U/(ρ(1−ρ))` produces a domain, including over the ramification point. -/
theorem ratioTorus_firstPullback (U : k) (hU : U ≠ 0) (odd : (2 : k) ≠ 0) :
    IsDomain (ratioTorusCover B (LaurentPolynomial.C U * LaurentPolynomial.T (-1))) := by
  have := torus_normal (k := k)
  apply ratioEtale_pullbackDomain _ (FractionRing (LaurentPolynomial k)) B
  intro y hy
  let φ := algebraMap (LaurentPolynomial k) E
  let v := φ (LaurentPolynomial.T 1)
  let s := φ (LaurentPolynomial.T (-1))
  let u := φ (LaurentPolynomial.C U)
  have inv : v * s = 1 := by
    rw [show v * s = φ (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1)) from (map_mul ..).symm,
      ← LaurentPolynomial.T_add]
    simp
  have eq : y ^ 2 - y + u * s = 0 := by simpa only [u, s, φ, map_mul] using hy
  apply ratioTorus_firstDiscriminant B U hU odd (v * (2 * y - 1))
  simp only [map_mul, map_sub, map_ofNat, toLaurent_X, toLaurent_C]
  change (v * (2 * y - 1)) ^ 2 = v * (v - 4 * u)
  linear_combination 4 * v ^ 2 * eq - 4 * u * v * inv

/-- Pulling a connected finite étale cover of the torus back along the other
ratio map `Uλ²=ρ(1−ρ)` produces a domain on the full punctured `λ`-line. -/
theorem ratioTorus_conicPullback [IsAlgClosed k] (U : k) (hU : U ≠ 0) (odd : (2 : k) ≠ 0) :
    IsDomain (ratioTorusCover B (LaurentPolynomial.C U * LaurentPolynomial.T 1 ^ 2)) := by
  have := torus_normal (k := k)
  apply ratioEtale_pullbackDomain _ (FractionRing (LaurentPolynomial k)) B
  intro y hy
  apply ratioTorus_conicDiscriminant B U hU odd (2 * y - 1)
  simp only [map_mul, map_sub, map_pow, map_ofNat, map_one, toLaurent_X, toLaurent_C] at hy ⊢
  linear_combination 4 * hy

end DimensionGrowth
