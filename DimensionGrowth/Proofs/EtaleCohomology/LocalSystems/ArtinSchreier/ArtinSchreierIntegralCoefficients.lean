/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierFiniteCoefficients

/-! The integral group ring of the finite additive group is the inverse
limit of its reductions. This identifies the coefficients at all levels
without imposing a bound on the order of the original character. -/

@[expose] public noncomputable section
open scoped Classical
open Polynomial

namespace DimensionGrowth.ArtinSchreierTwist.FiniteCoefficients

private theorem scalarLift (x : ∀ n : ℕ, ZMod (2^n))
    (coh : ∀ m n (h : m ≤ n), ZMod.castHom (pow_dvd_pow 2 h) _ (x n) = x m) :
    ∃ a : ℤ_[2], ∀ n, PadicInt.toZModPow n a = x n := by
  let ev (n : ℕ) : ℤ[X] →+* ZMod (2^n) := eval₂RingHom (Int.castRingHom _) (x n)
  have compatible (m n : ℕ) (h : m ≤ n) :
      (ZMod.castHom (pow_dvd_pow 2 h) _).comp (ev n) = ev m := by
    apply Polynomial.ringHom_ext
    · intro z
      simp [ev]
    · simpa only [ev, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X] using coh m n h
  refine ⟨PadicInt.lift compatible X, fun n ↦ ?_⟩
  exact (DFunLike.congr_fun (PadicInt.lift_spec compatible n) X).trans (eval₂_X ..)

variable (k : Type) [Field k] [Fintype k]

omit [Fintype k] in
/-- The reductions of an integral coefficient distinguish any two elements. -/
theorem modPow_ext {x y : Integral k} (h : ∀ n, modPow k n x = modPow k n y) : x = y := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro a
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  simpa only [modPow, change, MonoidAlgebra.coeff_mapRingHom] using
    congrArg (fun v : Level k n ↦ v.coeff a) (h n)

/-- A coherent family of elements in the finite group rings has a unique
integral lift. Finiteness of the indexing group is used for its support. -/
theorem existsUnique_integral (x : ∀ n, Level k n)
    (coh : ∀ m n (h : m ≤ n), reduce k h (x n) = x m) :
    ∃! a : Integral k, ∀ n, modPow k n a = x n := by
  have compatible (a : Multiplicative k) (m n : ℕ) (h : m ≤ n) :
      ZMod.castHom (pow_dvd_pow 2 h) _ ((x n).coeff a) = (x m).coeff a := by
    simpa only [reduce, change, MonoidAlgebra.coeff_mapRingHom] using
      congrArg (fun v : Level k m ↦ v.coeff a) (coh m n h)
  choose c hc using fun a ↦ scalarLift (fun n ↦ (x n).coeff a) (compatible a)
  let u : Integral k := .ofCoeff (Finsupp.equivFunOnFinite.symm c)
  have hu (n : ℕ) : modPow k n u = x n := by
    ext a
    exact (MonoidAlgebra.coeff_mapRingHom _ u a).trans (hc a n)
  exact ⟨u, hu, fun b hb ↦ modPow_ext k (fun n ↦ (hb n).trans (hu n).symm)⟩

end DimensionGrowth.ArtinSchreierTwist.FiniteCoefficients
