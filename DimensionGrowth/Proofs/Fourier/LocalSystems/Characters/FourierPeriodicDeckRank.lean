/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierWittDeckRanks

/-! The residual multiplicity calculation for a single geometric deck generator. -/
public noncomputable section
open Module TensorProduct
open scoped TensorProduct
namespace DimensionGrowth.Fourier

private def cyclicPowerAction {M : Type*} [Monoid M] {p : ℕ} [NeZero p]
    (x : M) (period : x^p = 1) : Multiplicative (ZMod p) →* M where
  toFun a := x ^ a.toAdd.val
  map_one' := by change x^(0 : ZMod p).val = 1; simp
  map_mul' a b := by
    change x^(a.toAdd+b.toAdd).val = _
    rw [ZMod.val_add,←pow_add]
    exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) period

variable {S V : Type} [Field S] [Finite S] [CharP S 2] [Algebra ℤ_[2] S]
    [AddCommGroup V] [Module ℤ_[2] V] [Module.Free ℤ_[2] V] [Module.Finite ℤ_[2] V]
    {p : ℕ} [hp : Fact p.Prime]

/-- On a finite free binary lattice a periodic endomorphism with rational
trace determines each nontrivial eigenvalue multiplicity of the reduction.
Only the period of the geometric endomorphism is used. -/
theorem periodicBinaryDeckRank (odd : Odd p) (T : Module.End ℤ_[2] V) (period : T^p = 1)
    (t : ℚ) (trace : algebraMap ℤ_[2] ℚ_[2] (LinearMap.trace ℤ_[2] V T) = (t : ℚ_[2])) {ζ : S} (prim : IsPrimitiveRoot ζ p) :
    finrank S (S ⊗[ℤ_[2]] V) = finrank S (Module.End.eigenspace (T.baseChange S) 1) +
      (p-1) * finrank S (Module.End.eigenspace (T.baseChange S) ζ) := by
  let G := Multiplicative (ZMod p)
  let g : G := Multiplicative.ofAdd 1
  have gen : ∀ h : G, ∃ n : ℕ, g^n = h := by
    intro h
    refine ⟨h.toAdd.val, Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_pow]
    simp [g,nsmul_eq_mul]
  have order : g^p = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow]
    simp [g,nsmul_eq_mul]
  let ρ := cyclicPowerAction T period
  let u := Units.mk0 ζ (prim.ne_zero hp.out.ne_zero)
  let χ := cyclicPowerAction u (show u^p = 1 from Units.ext prim.pow_eq_one)
  have one : (1 : ZMod p).val = 1 := by
    rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp.out.one_lt]
  have identify : ρ g = T := by change T^(1 : ZMod p).val = T; rw [one,pow_one]
  have value : (χ g).val = ζ := by change (u^((1 : ZMod p).val)).val = _; rw [one,pow_one]; rfl
  let i : Fin p := ⟨1,hp.out.one_lt⟩
  have ni : i ≠ 0 := by intro eq; have := congrArg Fin.val eq; exact Nat.one_ne_zero this
  have card : Fintype.card G = p := (Fintype.card_congr (Multiplicative.toAdd : G ≃ ZMod p)).trans (ZMod.card p)
  have balance := wittDeckEigenspaceRank ρ χ g gen order (card.symm ▸ odd) (value.symm ▸ prim)
    t (identify.symm ▸ trace) i ni
  let D (L : Module.End ℤ_[2] V) (a : S) := finrank S (Module.End.eigenspace (L.baseChange S) a)
  change _ = D (ρ g) 1 + (p-1)*D (ρ g) ((χ g).val^1) at balance
  change _ = D T 1 + (p-1)*D T ζ
  simpa only [identify,value,pow_one] using balance

end DimensionGrowth.Fourier
