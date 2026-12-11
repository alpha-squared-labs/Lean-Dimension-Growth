/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzTameInertia
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzTameInertia

/-! Continuity of the scalar action on any finite discrete module over
the p-adic integers, using a congruence quotient which kills the module. -/
public noncomputable section
namespace DimensionGrowth.Deligne

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

/-- The action of the p-adic integers on a finite discrete module is
jointly continuous for the usual topology on the coefficient ring. -/
theorem continuousSMul_finitePadicModule (M : Type*) [AddCommGroup M] [Module ℤ_[ℓ] M]
    [Finite M] [TopologicalSpace M] [DiscreteTopology M] : ContinuousSMul ℤ_[ℓ] M := by
  let b : ℤ_[ℓ] := Nat.card M
  have nz : b ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let n := b.valuation
  have kill (v : M) : (ℓ : ℤ_[ℓ]) ^ n • v = 0 := by
    have h : b • v = 0 := by rw [show b = (Nat.card M : ℤ_[ℓ]) from rfl, Nat.cast_smul_eq_nsmul, card_nsmul_eq_zero']
    let u := PadicInt.unitCoeff nz
    have h' : (↑u⁻¹ : ℤ_[ℓ]) • b • v = (↑u⁻¹ : ℤ_[ℓ]) • 0 := congrArg (fun y : M ↦ (↑(PadicInt.unitCoeff nz)⁻¹ : ℤ_[ℓ]) • y) h
    rw [← mul_smul, show b = (u:ℤ_[ℓ]) * (ℓ:ℤ_[ℓ]) ^ n from PadicInt.unitCoeff_spec nz,
      ← mul_assoc, Units.inv_mul, one_mul] at h'
    exact h'.trans (smul_zero _)
  let red := PadicInt.toZModPow (p := ℓ) n
  let act (z : ZMod (ℓ ^ n) × M) := z.1.val • z.2
  have eq (a : ℤ_[ℓ]) (v : M) : a • v = act (red a,v) := by
    change a • v = (red a).val • v
    rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], ← sub_eq_zero, ← sub_smul]
    have h : a - ((red a).val : ℤ_[ℓ]) ∈ RingHom.ker red := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    change a - ((red a).val : ℤ_[ℓ]) ∈ RingHom.ker (PadicInt.toZModPow n) at h
    rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at h
    obtain ⟨d,hd⟩ := h
    rw [hd,mul_comm,mul_smul,kill,smul_zero]
  refine ⟨?_⟩
  exact (((continuous_of_discreteTopology : Continuous act).comp
    (((DimensionGrowth.Katz.reduction_continuous n).comp continuous_fst).prodMk continuous_snd))).congr
      fun z ↦ (eq z.1 z.2).symm

end DimensionGrowth.Deligne
