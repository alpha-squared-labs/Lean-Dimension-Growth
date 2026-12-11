/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderFiniteLevels
public import Mathlib.RingTheory.TensorProduct.Quotient

/-! The dyadic levels of the character order are the scalar extensions of
the universal dyadic group rings, with the quotient generators identified. -/
@[expose] public noncomputable section
open scoped TensorProduct
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ" => Integral k
local notation "O" => ↥(characterOrder ι ψ)
local notation "I" => Ideal.span ({(2:O)} : Set (O))

theorem modPow_kernel_eq (n : ℕ) :
    RingHom.ker (modPow k n) = (Ideal.span ({(2:Λ)} : Set (Λ)))^n := by
  rw [Ideal.span_singleton_pow]
  ext x
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  constructor
  · exact modPow_kernel_divisible n x
  · rintro ⟨y,rfl⟩
    rw [map_mul,map_pow,map_ofNat]
    have zero : (2 : Level k n)^n = 0 := by
      rw [← Nat.cast_ofNat (R := Level k n), ← Nat.cast_pow]
      simpa only [map_natCast,map_zero] using congrArg (algebraMap (ZMod (2^n)) (Level k n)) (CharP.cast_eq_zero (ZMod (2^n)) (2^n))
    rw [zero,zero_mul]

theorem order_mapped_kernel (n : ℕ) :
    (RingHom.ker (modPow k n)).map (algebraMap (Λ) (O)) = (I)^n := by
  rw [modPow_kernel_eq,Ideal.map_pow,Ideal.map_span,Set.image_singleton,map_ofNat]

local instance (n : ℕ) : Algebra (Integral k) (Level k n) := (modPow k n).toAlgebra

def orderLevelTensorEquiv (n : ℕ) :
    characterOrderLevel ι ψ n ≃ₗ[O] (O) ⊗[Λ] Level k n := by
  let Iₙ := RingHom.ker (modPow k n)
  let a := Ideal.quotientEquivAlgOfEq (O) (order_mapped_kernel ι ψ n).symm
  let b := Algebra.TensorProduct.quotIdealMapEquivTensorQuot (O) Iₙ
  let c := Ideal.quotientKerAlgEquivOfSurjective
    (f := Algebra.ofId (Λ) (Level k n)) (FixedSquareEllipticOpen.modPow_surjective (k:=k) n)
  exact (a.toLinearEquiv.trans b.toLinearEquiv).trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (O) (O)) c.toLinearEquiv)

theorem orderLevelTensorEquiv_mk (n : ℕ) (z : O) :
    orderLevelTensorEquiv ι ψ n (Ideal.Quotient.mk ((I)^n) z) = z ⊗ₜ[Λ] (1 : Level k n) := by
  simp [orderLevelTensorEquiv, LinearEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk, TensorProduct.AlgebraTensorModule.congr_tmul]

end DimensionGrowth.BettiPhaseGraph
