/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiCharacterOrder
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilIntegralTrace

/-! The finite quotients of the character order and the maps to them
from the original universal character rings at the same dyadic levels. -/
@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [Fintype k]

theorem modPow_kernel_divisible (n : ℕ) (x : Integral k) (h : modPow k n x = 0) :
    ∃ y : Integral k, x = 2^n * y := by
  have coeff (a : Multiplicative k) : (2:ℤ_[2])^n ∣ x.coeff a := by
    have hx : x.coeff a ∈ RingHom.ker (PadicInt.toZModPow (p:=2) n) := by
      change PadicInt.toZModPow n (x.coeff a) = 0
      simpa only [modPow,change,MonoidAlgebra.coeff_mapRingHom,MonoidAlgebra.coeff_zero,
        Finsupp.zero_apply] using congrArg (fun z : Level k n ↦ z.coeff a) h
    simpa only [PadicInt.ker_toZModPow,Ideal.span_singleton_pow,Nat.cast_ofNat,Ideal.mem_span_singleton] using hx
  choose w hw using coeff
  let y : Integral k := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm w)
  have e : x = (2:ℤ_[2])^n • y := by
    apply MonoidAlgebra.coeff_injective
    exact Finsupp.ext hw
  exact ⟨y,by simpa only [Algebra.smul_def,map_pow,map_ofNat] using e⟩

variable (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "π" => (characterOrderMap ι ψ).toRingHom
local notation "I" => Ideal.span ({(2:O)} : Set (O))

abbrev characterOrderLevel (n : ℕ) := (O) ⧸ (I)^n

private theorem orderQuotient_factors (n : ℕ) :
    RingHom.ker (modPow k n) ≤ RingHom.ker ((Ideal.Quotient.mk ((I)^n)).comp (π)) := by
  intro x hx
  obtain ⟨y,rfl⟩ := modPow_kernel_divisible n x hx
  change Ideal.Quotient.mk ((I)^n) ((π) (2^n*y)) = 0
  rw [map_mul,map_pow,map_ofNat,Ideal.Quotient.eq_zero_iff_mem,Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton.mpr ⟨_,rfl⟩

@[no_expose] def orderLevelMap (n : ℕ) : Level k n →+* characterOrderLevel ι ψ n :=
  RingHom.liftOfSurjective _ (FixedSquareEllipticOpen.modPow_surjective (k:=k) n)
    ⟨(Ideal.Quotient.mk ((I)^n)).comp (π), orderQuotient_factors ι ψ n⟩

theorem orderLevelMap_comp (n : ℕ) :
    (orderLevelMap ι ψ n).comp (modPow k n) = (Ideal.Quotient.mk ((I)^n)).comp (π) :=
  RingHom.liftOfSurjective_comp ..

theorem orderLevelMap_surjective (n : ℕ) : Function.Surjective (orderLevelMap ι ψ n) := by
  intro z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x,rfl⟩ := characterOrderMap_surjective ι ψ a
  exact ⟨modPow k n x, DFunLike.congr_fun (orderLevelMap_comp ι ψ n) x⟩

instance characterOrderLevel_finite (n : ℕ) : Finite (characterOrderLevel ι ψ n) :=
  letI := finite_level k n
  Finite.of_surjective _ (orderLevelMap_surjective ι ψ n)

theorem orderLevelMap_universal (n : ℕ) (a : k) :
    orderLevelMap ι ψ n (universal k (ZMod (2^n)) a) =
      Ideal.Quotient.mk ((I)^n) (characterOrderMap ι ψ (universal k ℤ_[2] a)) := by
  rw [← change_universal k (PadicInt.toZModPow n) a]
  exact DFunLike.congr_fun (orderLevelMap_comp ι ψ n) _

theorem orderLevelMap_reduce {m n : ℕ} (le : m ≤ n) :
    (orderLevelMap ι ψ m).comp (reduce k le) =
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right le : (I)^n ≤ (I)^m)).comp (orderLevelMap ι ψ n) := by
  apply RingHom.ext
  intro z
  obtain ⟨x,rfl⟩ := FixedSquareEllipticOpen.modPow_surjective (k:=k) n z
  have eq := DFunLike.congr_fun (reduce_comp_modPow k le) x
  change orderLevelMap ι ψ m (reduce k le (modPow k n x)) = _
  rw [show reduce k le (modPow k n x) = modPow k m x from eq]
  have atLevel (l : ℕ) : orderLevelMap ι ψ l (modPow k l x) =
      Ideal.Quotient.mk ((I)^l) (characterOrderMap ι ψ x) := DFunLike.congr_fun (orderLevelMap_comp ι ψ l) x
  rw [atLevel, RingHom.comp_apply, atLevel]
  rfl

end DimensionGrowth.BettiPhaseGraph
