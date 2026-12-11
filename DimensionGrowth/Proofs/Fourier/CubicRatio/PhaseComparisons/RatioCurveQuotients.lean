/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalCoordinate
public import Mathlib.RepresentationTheory.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Character quotients and the two ratio curves in the count with a plane in the base and the
six-variable regular-pencil count. -/

public noncomputable section
open Polynomial Module
open scoped Classical IntermediateField
namespace DimensionGrowth

/-- A one-dimensional quotient of a pulled-back representation descends along a
surjective group map. Inner changes of the base point fix the descended character. -/
theorem ratioCurve_quotient_descends {G B K V : Type*} [Group G] [Group B] [Field K]
    [AddCommGroup V] [Module K V] (π : G →* B) (onto : Function.Surjective π)
    (R : Representation K B V) (χ : G →* Kˣ) (q : V →ₗ[K] K) (surj : Function.Surjective q)
    (equivariant : ∀ g x, q (R (π g) x) = (χ g : K) * q x) :
    ∃ χ₀ : B →* Kˣ, χ₀.comp π = χ ∧ ∀ (σ : G →* G) (b : B),
      (∀ g, π (σ g) = b * π g * b⁻¹) → χ.comp σ = χ := by
  obtain ⟨x, hx⟩ := surj 1
  have ker : π.ker ≤ χ.ker := by
    intro g hg
    apply Units.ext
    have base : π g = 1 := hg
    simpa [base, hx] using (equivariant g x).symm
  let χ₀ := π.liftOfSurjective onto ⟨χ, ker⟩
  have comp : χ₀.comp π = χ := π.liftOfRightInverse_comp _ _ _
  refine ⟨χ₀, comp, ?_⟩
  intro σ b conjugate
  rw [← comp]
  ext g
  change ((χ₀ (π (σ g)) : Kˣ) : K) = _
  rw [conjugate, map_mul, map_mul, map_inv, mul_comm (χ₀ b) (χ₀ (π g)), mul_assoc,
    mul_inv_cancel, mul_one]
  rfl

/-- The phase change under the deck involution is a nontrivial Artin–Schreier
class over the ratio line and every function field of degree at most two over it.
This also allows a nonzero scalar change of the underlying prime-field character. -/
theorem ratioCurve_involution_irreducible {k E : Type*} [Field k] [Field E]
    [Algebra (RatFunc k) E] [FiniteDimensional (RatFunc k) E] (deg : finrank (RatFunc k) E ≤ 2)
    (p : ℕ) [Fact p.Prime] [CharP k p] (odd : 2 < p) (κ : k) (nz : κ ≠ 0) :
    Irreducible (X ^ p - X - C (algebraMap (RatFunc k) E
      (algebraMap k (RatFunc k) κ * (1 - 2 * RatFunc.X))) : Polynomial E) := by
  have two : (2 : k) ≠ 0 := (CharP.cast_eq_zero_iff k p 2).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) odd)
  let v := RatFunc.inftyValuation k
  have pole : v.ord (RatFunc.X : RatFunc k) = -(1 : ℤ) := by simp [v, Valuation.ord_def]
  have result := fourierPhase_smallPole_quadraticCover (E := E) deg v odd pole
    (by decide : 0 < 1) (by omega : 1 < p) (a := -(2 * κ)) (neg_ne_zero.mpr (mul_ne_zero two nz)) κ
  have eq : algebraMap k (RatFunc k) κ * (1 - 2 * RatFunc.X) =
      algebraMap k (RatFunc k) (-(2 * κ)) * RatFunc.X + algebraMap k (RatFunc k) κ := by
    simp only [map_neg, map_mul, map_ofNat]
    ring
  rwa [eq]

/-- For the second ratio curve, its actual extra coordinate satisfies
`U v² = ρ(1−ρ)`. That equation suffices for the same generic nontriviality. -/
theorem ratioConic_involution_irreducible {k E : Type*} [Field k] [Field E]
    [Algebra (RatFunc k) E] (p : ℕ) [Fact p.Prime] [CharP k p] (odd : 2 < p)
    (U κ : k) (hU : U ≠ 0) (hκ : κ ≠ 0) (v : E)
    (conic : algebraMap (RatFunc k) E (algebraMap k (RatFunc k) U) * v ^ 2 =
      algebraMap (RatFunc k) E (RatFunc.X * (1 - RatFunc.X))) :
    Irreducible (X ^ p - X - C (algebraMap (RatFunc k) ((RatFunc k)⟮v⟯)
      (algebraMap k (RatFunc k) κ * (1 - 2 * RatFunc.X))) : Polynomial ((RatFunc k)⟮v⟯)) := by
  let c : RatFunc k := RatFunc.X * (1 - RatFunc.X) / algebraMap k (RatFunc k) U
  let f : Polynomial (RatFunc k) := X ^ 2 - C c
  have monic : f.Monic := monic_X_pow_sub_C _ (by decide)
  have nonzero := (map_ne_zero (algebraMap (RatFunc k) E)).mpr ((map_ne_zero (algebraMap k (RatFunc k))).mpr hU)
  have root : v ^ 2 = algebraMap (RatFunc k) E c := by
    rw [show c = _ from rfl, map_div₀, eq_div_iff nonzero, mul_comm]
    exact conic
  have zero : aeval v f = 0 := by simp [f, root]
  have integral : IsIntegral (RatFunc k) v := ⟨f, monic, zero⟩
  let := IntermediateField.adjoin.finiteDimensional integral
  apply ratioCurve_involution_irreducible _ p odd κ hκ
  rw [IntermediateField.adjoin.finrank integral]
  simpa only [f, natDegree_X_pow_sub_C] using natDegree_le_of_dvd (minpoly.dvd _ v zero) monic.ne_zero

end DimensionGrowth
