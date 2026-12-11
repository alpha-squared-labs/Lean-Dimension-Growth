/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderFiniteLevels
import Mathlib.LinearAlgebra.FreeModule.PID

/-! For a fixed dyadic character, one integral basis of its character order
gives coordinates on every finite level and identifies each transition
with componentwise reduction in the cyclic coefficient tower. -/
@[expose] public noncomputable section
namespace DimensionGrowth.Katz.ProjectivePencil
open BettiPhaseGraph EllipticArtinSchreier
set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "I" => Ideal.span ({(2:O)} : Set (O))
local notation "P" => Ideal.span ({(2:ℤ_[2])} : Set ℤ_[2])

theorem characterOrder_dyadicFree : Module.Free ℤ_[2] (O) := by
  have inj : Function.Injective (algebraMap ℤ_[2] Coeff) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[2] ℚ_[2] Coeff]
    exact (algebraMap ℚ_[2] Coeff).injective.comp Subtype.coe_injective
  have : FaithfulSMul ℤ_[2] (O) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (fun a b h ↦ inj (congrArg Subtype.val h))
  infer_instance

section QuotientBasis
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {t : Type} [Fintype t]
    (b : Module.Basis t R S) (a : R)
local notation "J₀" => Ideal.span ({a} : Set R)
local notation "J₁" => Ideal.span ({algebraMap R S a} : Set S)

def principalQuotientCoordinates : (S ⧸ (J₁)) ≃ₗ[R] (t → R ⧸ (J₀)) := by
  let π := (J₀).mkQ
  let f : S →ₗ[R] (t → R ⧸ (J₀)) := LinearMap.pi fun i ↦ π.comp (b.coord i)
  have vanish : (J₁).restrictScalars R ≤ LinearMap.ker f := by
    intro z hz
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp (show z ∈ (J₁) from hz)
    rw [← Algebra.smul_def] at hw
    subst z
    apply funext
    intro i
    change (Ideal.Quotient.mk (J₀)) (b.coord i (a • w)) = 0
    rw [map_smul,smul_eq_mul,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right ..)
  let q := ((J₁).restrictScalars R).liftQ f vanish
  apply LinearEquiv.ofBijective q
  constructor
  · apply (injective_iff_map_eq_zero q).mpr
    intro z hz
    obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective («I» := J₁) z
    have div (i : t) : a ∣ b.repr w i := Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hz i))
    choose v hv using div
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    refine ⟨b.equivFun.symm v, ?_⟩
    rw [← Algebra.smul_def]
    apply b.equivFun.injective
    funext i
    rw [map_smul]
    exact (hv i).trans (congrArg (a * ·) (congrFun (b.equivFun.apply_symm_apply v) i).symm)
  · intro w
    choose v hv using fun i ↦ Ideal.Quotient.mk_surjective («I» := J₀) (w i)
    refine ⟨Ideal.Quotient.mk (J₁) (b.equivFun.symm v),funext fun i ↦ ?_⟩
    exact (congrArg (Ideal.Quotient.mk (J₀)) (congrFun (b.equivFun.apply_symm_apply v) i)).trans (hv i)

theorem principalQuotientCoordinates_mk (z : S) (i : t) :
    principalQuotientCoordinates b a (Ideal.Quotient.mk (J₁) z) i =
      Ideal.Quotient.mk (J₀) (b.repr z i) := rfl
variable (m : ℕ)
local notation "L" => Ideal.span ({algebraMap R S a} : Set S)

theorem principalPowerIdeal : (L)^m = Ideal.span ({algebraMap R S (a^m)} : Set S) := by
  rw [map_pow,Ideal.span_singleton_pow]

def principalPowerCoordinates : (S ⧸ (L)^m) ≃ₗ[R] (t → R ⧸ (J₀)^m) := by
  let e := Ideal.quotientEquivAlgOfEq R (principalPowerIdeal (S := S) a m)
  let e' := Ideal.quotientEquivAlgOfEq R (Ideal.span_singleton_pow a m).symm
  exact e.toLinearEquiv.trans ((principalQuotientCoordinates (R := R) (S := S) b (a^m)).trans
    (LinearEquiv.piCongrRight fun _ : t ↦ e'.toLinearEquiv))

theorem principalPowerCoordinates_mk (z : S) (i : t) :
    principalPowerCoordinates b a m (Ideal.Quotient.mk ((L)^m) z) i =
      Ideal.Quotient.mk ((J₀)^m) (b.repr z i) := by
  change (Ideal.quotientEquivAlgOfEq R (Ideal.span_singleton_pow a m).symm)
    (principalQuotientCoordinates b (a^m) ((Ideal.quotientEquivAlgOfEq R (principalPowerIdeal (S := S) a m))
      (Ideal.Quotient.mk _ z)) i) = _
  rw [Ideal.quotientEquivAlgOfEq_mk,principalQuotientCoordinates_mk,Ideal.quotientEquivAlgOfEq_mk]

end QuotientBasis

variable {t : Type} [Fintype t] (b : Module.Basis t ℤ_[2] ↥(characterOrder ι ψ))

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- The original order quotient in one integral basis, at all precisions. -/
def orderLevelCoordinates (m : ℕ) : characterOrderLevel ι ψ m ≃ₗ[ℤ_[2]] (t → ℤ_[2] ⧸ (P)^m) :=
  (Ideal.quotientEquivAlgOfEq ℤ_[2] (show (I)^m = (Ideal.span ({algebraMap ℤ_[2] (O) 2} : Set (O)))^m by rw [map_ofNat])).toLinearEquiv.trans
    (principalPowerCoordinates (R := ℤ_[2]) (S := (O)) b 2 m)

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem orderLevelCoordinates_mk (m : ℕ) (z : O) (i : t) :
    orderLevelCoordinates ι ψ b m (Ideal.Quotient.mk ((I)^m) z) i =
      Ideal.Quotient.mk ((P)^m) (b.repr z i) := by
  let h : (I)^m = (Ideal.span ({algebraMap ℤ_[2] (O) 2} : Set (O)))^m := by rw [map_ofNat]
  change principalPowerCoordinates b 2 m
    ((Ideal.quotientEquivAlgOfEq ℤ_[2] h) ((Ideal.Quotient.mk ((I)^m)) z)) i = _
  rw [Ideal.quotientEquivAlgOfEq_mk,principalPowerCoordinates_mk]

theorem orderLevelCoordinates_transition {m n : ℕ} (le : m ≤ n) (z : characterOrderLevel ι ψ n) (i : t) :
    orderLevelCoordinates ι ψ b m (Ideal.Quotient.factor (Ideal.pow_le_pow_right le : (I)^n ≤ (I)^m) z) i =
      Ideal.Quotient.factor (Ideal.pow_le_pow_right le : (P)^n ≤ (P)^m) (orderLevelCoordinates ι ψ b n z i) := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [Ideal.Quotient.factor_mk,orderLevelCoordinates_mk]

end DimensionGrowth.Katz.ProjectivePencil
