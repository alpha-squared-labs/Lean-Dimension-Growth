/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Geometry
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A rational point on an integral projective scheme of dimension zero
forces its embedded degree to be one. We use the Hilbert-function definition
of degree in the main theorem. -/

public noncomputable section
open MvPolynomial Module

namespace DimensionGrowth

theorem eventually_constant_hilbert {k : Type*} [Field k] {n δ : ℕ} {I : Ideal (Poly k n)}
    (hI : DimDegree I 0 δ) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, hilbertFunction I t = δ := by
  obtain ⟨P, _, hP, hc, T, hT⟩ := hI
  obtain ⟨c, rfl⟩ : ∃ c, P = Polynomial.C c := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hP⟩
  simp only [Polynomial.leadingCoeff_C, Nat.factorial_zero, Nat.cast_one, mul_one] at hc
  refine ⟨T, fun t ht ↦ ?_⟩
  have eq : (hilbertFunction I t : ℚ) = (δ : ℚ) := by
    rw [← hT t ht, Polynomial.eval_C, hc]
  exact_mod_cast eq

/-- In a domain with a K-point the stable dimension of the homogeneous
pieces is at most one. Multiplication by a nonzero homogeneous element
of degree T embeds the T-piece into the 2T-piece. Equal dimensions make it
surjective, which rules out such an element vanishing at the given point. -/
theorem zeroDimensional_noPoint {k : Type*} [Field k] {n δ : ℕ} (I : Ideal (Poly k n))
    (hprime : I.IsPrime) (hI : DimDegree I 0 δ) (hδ : 1 < δ) : idealPoints I = ∅ := by
  classical
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  intro P hpoint
  obtain ⟨T, hT⟩ := eventually_constant_hilbert hI
  let R := Poly k n ⧸ I
  let π := Ideal.Quotient.mkₐ k I
  let V (i : ℕ) := (homogeneousSubmodule (Fin n) k i).map π.toLinearMap
  let φ := Ideal.Quotient.liftₐ I (aeval P.rep : Poly k n →ₐ[k] k) (fun p hp ↦ hpoint p hp)
  have hφ (p : Poly k n) : φ (π p) = aeval P.rep p := rfl
  let ev : V T →ₗ[k] k := φ.toLinearMap.comp (V T).subtype
  have h1 : finrank k (V T) = δ := hT T le_rfl
  have h2 : finrank k (V (T+T)) = δ := hT _ (Nat.le_add_right ..)
  have hpos : 0 < δ := Nat.zero_lt_one.trans hδ
  let : FiniteDimensional k (V T) := .of_finrank_pos (h1 ▸ hpos)
  let : FiniteDimensional k (V (T+T)) := .of_finrank_pos (h2 ▸ hpos)
  obtain ⟨j, hj⟩ : ∃ j, P.rep j ≠ 0 := by
    by_contra! h
    exact P.rep_ne_zero (funext h)
  have hinj : Function.Injective ev := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro y hy
    by_contra hne
    have hn : (y:R) ≠ 0 := fun h ↦ hne (Subtype.ext h)
    let μ : V T →ₗ[k] V (T+T) :=
      (((LinearMap.mulLeft k (y:R)).comp (V T).subtype).codRestrict (V (T+T)) (by
        intro z
        obtain ⟨p, hp, ep⟩ := y.property
        obtain ⟨q, hq, eq⟩ := z.property
        refine ⟨p*q, IsHomogeneous.mul hp hq, ?_⟩
        exact (map_mul π p q).trans (congrArg₂ (·*·) ep eq)))
    have hi : Function.Injective μ := fun u v huv ↦ Subtype.ext
      (mul_left_cancel₀ hn (congrArg Subtype.val huv))
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h1.trans h2.symm)).mp hi
    let z : V (T+T) := ⟨π ((X j)^(T+T)), _, isHomogeneous_X_pow (R := k) j _, rfl⟩
    obtain ⟨v, hv⟩ := hsurj z
    have he := congrArg (fun z : V (T+T) ↦ φ (z:R)) hv
    change φ ((y:R)*(v:R)) = φ (π ((X j)^(T+T))) at he
    change φ (y:R) = 0 at hy
    rw [map_mul, hy, zero_mul, hφ, map_pow, aeval_X] at he
    exact pow_ne_zero _ hj he.symm))
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [h1, Module.finrank_self] at hle
  omega

end DimensionGrowth
