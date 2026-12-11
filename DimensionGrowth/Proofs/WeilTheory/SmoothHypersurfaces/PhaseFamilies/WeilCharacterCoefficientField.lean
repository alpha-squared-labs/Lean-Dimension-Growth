/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneMonodromyWeights
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Group.AddChar

/-! A rational ℓ-adic coefficient field for all additive characters of
a finite field of characteristic p. Choosing ℓ ≡ 1 mod p permits every
given complex character to be read along the same complex embedding. -/
@[expose] public noncomputable section
namespace DimensionGrowth
variable {k : Type} [Field k]

theorem primitivePadicRoot_of_dvd (p ℓ : ℕ) [Fact p.Prime] [Fact ℓ.Prime] (div : p ∣ ℓ-1) :
    ∃ ζ : ℚ_[ℓ], IsPrimitiveRoot ζ p := by
  have card : p ∣ Fintype.card (ZMod ℓ)ˣ := by rwa [Fintype.card_units, ZMod.card]
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card p card
  have prim : IsPrimitiveRoot u p := IsPrimitiveRoot.iff_orderOf.mpr hu
  let t := WittVector.teichmuller ℓ (R := ZMod ℓ)
  have inj : Function.Injective t := fun _ _ eq ↦ congrArg (fun w ↦ WittVector.coeff w 0) eq
  let j : ℤ_[ℓ] →+* ℚ_[ℓ] := algebraMap _ _
  have hj : Function.Injective j := Subtype.coe_injective
  let ψ := j.toMonoidHom.comp ((WittVector.equiv ℓ).toMonoidHom.comp (t.comp (Units.coeHom _)))
  exact ⟨ψ u,prim.map_of_injective (f := ψ) (hj.comp ((WittVector.equiv ℓ).injective.comp
    (inj.comp Units.val_injective)))⟩

/-- With p-th roots present, every complex additive character of k has a
lift to the given coefficient field. No algebraic-closure coefficient
extension of the sheaf is needed. -/
theorem liftComplexPhase {L : Type} [Field L] (ι : L →+* ℂ) {p : ℕ} [Fact p.Prime]
    [CharP k p] {ζ : L} (prim : IsPrimitiveRoot ζ p) (ψ : AddChar k ℂ) :
    ∃ θ : AddChar k L, ι.toMonoidHom.compAddChar θ = ψ := by
  have realize (a : k) : ∃ z : L, ι z = ψ a := by
    have pow : (ψ a)^p = 1 := by
      rw [← ψ.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero k p, zero_mul, ψ.map_zero_eq_one]
    obtain ⟨n,_,hn⟩ := (prim.map_of_injective (f := ι.toMonoidHom) ι.injective).eq_pow_of_pow_eq_one pow
    exact ⟨ζ^n,(map_pow ι ζ n).trans hn⟩
  choose v hv using realize
  let θ : AddChar k L := {
    toFun := v
    map_zero_eq_one' := ι.injective ((hv 0).trans ((ψ.map_zero_eq_one).trans (map_one ι).symm))
    map_add_eq_mul' := fun a b ↦ ι.injective (by rw [map_mul,hv,hv,hv,ψ.map_add_eq_mul]) }
  exact ⟨θ,DFunLike.ext _ _ fun a ↦ hv a⟩

/-- An auxiliary prime can be chosen arbitrarily large, uniformly for all
characters of k. The comparison uses one embedding of its rational field. -/
theorem exists_adicPhaseCoefficients (k : Type) [Field k] [Fintype k] (lower : ℕ) :
    ∃ ℓ > lower, ∃ h : Fact ℓ.Prime, letI := h
      ℓ ≠ ringChar k ∧ ∃ ι : ℚ_[ℓ] →+* ℂ, ∀ ψ : AddChar k ℂ, ∃ θ : AddChar k ℚ_[ℓ],
        ι.toMonoidHom.compAddChar θ = ψ := by
  let p := ringChar k
  have prime : p.Prime := CharP.char_is_prime k p
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨ℓ,hℓ,large,cong⟩ := Nat.exists_prime_gt_modEq_one (max lower p) prime.ne_zero
  let h : Fact ℓ.Prime := ⟨hℓ⟩
  have div : p ∣ ℓ-1 := (Nat.modEq_iff_dvd' hℓ.one_le).mp cong.symm
  obtain ⟨ζ,prim⟩ := primitivePadicRoot_of_dvd p ℓ div
  obtain ⟨ι,_⟩ := Deligne.extendCountableComplexEmbedding (K := ℚ) (Deligne.adicCoefficientCard_le ℓ ℚ_[ℓ]) (algebraMap ℚ ℂ)
  exact ⟨ℓ,(le_max_left ..).trans_lt large,h,((le_max_right ..).trans_lt large).ne',ι,liftComplexPhase ι prim⟩

end DimensionGrowth
