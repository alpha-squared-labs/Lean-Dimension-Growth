/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierIntegralCoefficients
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Detection of the integral additive group ring on the nontrivial original
characters. Fourier inversion leaves exactly the constant coefficient function. -/
@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth.ArtinSchreierTwist.FiniteCoefficients
open EllipticArtinSchreier
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ)

private theorem specialize_sum (v : Integral k) (ψ : AddChar k ℂ) :
    ι (specialize k ι ψ v) = ∑ a : k, ι (algebraMap ℤ_[2] Coeff (v.coeff (.ofAdd a))) * ψ a := by
  change ι ((MonoidAlgebra.lift ℤ_[2] Coeff (Multiplicative k) (twoAdicLift ι ψ).toMonoidHom) v) = _
  rw [MonoidAlgebra.lift_apply',Finsupp.sum_fintype _ _ (by simp), map_sum]
  refine Fintype.sum_equiv Multiplicative.toAdd _ _ fun a ↦ ?_
  change ι (algebraMap ℤ_[2] Coeff (v.coeff a) * twoAdicLift ι ψ a.toAdd) = _
  simp only [map_mul,twoAdicLift_apply]
  rfl

private theorem inverse_sum (g : k → ℂ) (t : k) :
    ∑ ψ : AddChar k ℂ, ψ (-t) * (∑ a : k, g a * ψ a) = g t * Fintype.card k := by
  calc
    _ = ∑ ψ : AddChar k ℂ, ∑ a : k, g a * ψ (a-t) := by
      apply Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    _ = ∑ a : k, g a * ∑ ψ : AddChar k ℂ, ψ (a-t) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp [AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite]

/-- For a fixed complex embedding, simultaneous vanishing on all nontrivial
characters is equivalent to equality of the coefficients at each pair of elements
of the residue field. -/
theorem specialize_nontrivial_zero_iff (v : Integral k) :
    (∀ ψ : AddChar k ℂ, ψ ≠ 1 → specialize k ι ψ v = 0) ↔
      ∀ a : k, v.coeff (.ofAdd a) = v.coeff 1 := by
  let g (a : k) := ι (algebraMap ℤ_[2] Coeff (v.coeff (.ofAdd a)))
  constructor
  · intro h a
    have single (t : k) : g t * Fintype.card k = ι (specialize k ι 1 v) := by
      rw [← inverse_sum g t]
      simp_rw [show ∀ ψ : AddChar k ℂ, (∑ a : k, g a * ψ a) = ι (specialize k ι ψ v) from
        fun ψ ↦ (specialize_sum ι v ψ).symm]
      rw [Finset.sum_eq_single (1 : AddChar k ℂ)]
      · simp
      · intro ψ _ nt
        simp [h ψ nt]
      · simp
    have eq : g a = g 0 := mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      ((single a).trans (single 0).symm)
    have inj : Function.Injective (algebraMap ℤ_[2] Coeff) := by
      rw [IsScalarTower.algebraMap_eq ℤ_[2] ℚ_[2] Coeff]
      exact (algebraMap ℚ_[2] Coeff).injective.comp (IsFractionRing.injective ℤ_[2] ℚ_[2])
    exact inj (ι.injective eq)
  · intro h ψ nt
    apply ι.injective
    rw [specialize_sum,map_zero]
    simp_rw [h]
    rw [← Finset.mul_sum,AddChar.sum_eq_zero_of_ne_one nt,mul_zero]

end DimensionGrowth.ArtinSchreierTwist.FiniteCoefficients
