/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimePunctureOrbits
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimePunctureOrbits
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Boundary multiplicities for primitive characters of arbitrary order. -/
public noncomputable section
open Equiv Function Module
open scoped Classical
namespace DimensionGrowth.Fourier
variable {I S : Type*} [Finite I] [Field S] (τ : Perm I)
local notation "Q" => Quotient (Equiv.Perm.SameCycle.setoid τ)
local notation "q" => Quotient.mk (Equiv.Perm.SameCycle.setoid τ)

/-- Cycles whose lengths are multiples of the character order. -/
abbrev CompatiblePunctureOrbits (n : ℕ) :=
  {c : Q // n ∣ minimalPeriod τ c.out}

private theorem powerOfOrbit_eq {x : I} {a b : ℕ} (eq : (τ^a) x = (τ^b) x)
    {μ : S} (period : μ ^ minimalPeriod τ x = 1) : μ^a = μ^b := by
  let d := minimalPeriod τ x
  have fixed : IsPeriodicPt τ (orderOf τ) x := by
    change (τ : I → I)^[orderOf τ] x = x
    rw [← Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  have pos : 0 < d := fixed.minimalPeriod_pos (orderOf_pos τ)
  have same : (τ : I → I)^[a % d] x = (τ : I → I)^[b % d] x := by
    rw [iterate_mod_minimalPeriod_eq,iterate_mod_minimalPeriod_eq,←Perm.coe_pow,←Perm.coe_pow]
    exact eq
  have mods := (iterate_eq_iterate_iff_of_lt_minimalPeriod (Nat.mod_lt a pos) (Nat.mod_lt b pos)).mp same
  have reduce (k : ℕ) : μ^k = μ^(k%d) := by
    conv_lhs => rw [←Nat.mod_add_div k d,pow_add,pow_mul,period,one_pow,mul_one]
  exact (reduce a).trans ((congrArg (μ^·) mods).trans (reduce b).symm)

/-- Evaluation at orbit representatives gives explicit coordinates in the
boundary eigenspace, including cycles of proper composite length. -/
def cyclicBoundaryEigenCoordinates {n : ℕ} {μ : S} (prim : IsPrimitiveRoot μ n) :
    (End.eigenspace (LinearMap.funLeft S S (τ : I → I)) μ) ≃ₗ[S]
      (CompatiblePunctureOrbits τ n → S) := by
  classical
  let ev : End.eigenspace (LinearMap.funLeft S S (τ : I → I)) μ →ₗ[S]
      (CompatiblePunctureOrbits τ n → S) :=
    { toFun := fun v c ↦ v.val c.val.out
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply LinearEquiv.ofBijective ev
  constructor
  · apply (injective_iff_map_eq_zero ev).mpr
    intro v hv
    apply Subtype.ext
    funext i
    let c : Q := q i
    have same : τ.SameCycle c.out i := Quotient.exact c.out_eq
    obtain ⟨k,hk⟩ := same.exists_nat_pow_eq
    have zero : v.val c.out = 0 := by
      by_cases h : n ∣ minimalPeriod τ c.out
      · exact congrFun hv ⟨c,h⟩
      · have per : (τ ^ minimalPeriod τ c.out) c.out = c.out := by
          rw [Perm.coe_pow,iterate_minimalPeriod]
        have e := boundaryEigen_pow τ v (minimalPeriod τ c.out) c.out
        rw [per] at e
        by_contra ne
        exact h ((prim.pow_eq_one_iff_dvd _).mp ((mul_eq_right₀ ne).mp e.symm))
    rw [← hk,boundaryEigen_pow τ,zero,mul_zero]
    rfl
  · intro w
    let value (c : Q) (i : I) : S :=
      if h : n ∣ minimalPeriod τ c.out then
        if e : ∃ k : ℕ, (τ^k) c.out = i then μ^e.choose * w ⟨c,h⟩ else 0
      else 0
    let v (i : I) := value (q i) i
    have valPow (c : Q) (k : ℕ) : v ((τ^k) c.out) =
        μ^k * (if h : n ∣ minimalPeriod τ c.out then w ⟨c,h⟩ else 0) := by
      have cls : q ((τ^k) c.out) = c := (orbitClass_pow τ _ _).trans c.out_eq
      dsimp only [v]
      rw [cls]
      by_cases h : n ∣ minimalPeriod τ c.out
      · have e : ∃ t : ℕ, (τ^t) c.out = (τ^k) c.out := ⟨k,rfl⟩
        simp only [value,dite_eq_left h,dite_eq_left e]
        rw [powerOfOrbit_eq τ e.choose_spec ((prim.pow_eq_one_iff_dvd _).mpr h)]
      · simp [value,h]
    have wt (i : I) : v (τ i) = μ * v i := by
      let c : Q := q i
      have same : τ.SameCycle c.out i := Quotient.exact c.out_eq
      obtain ⟨k,hk⟩ := same.exists_nat_pow_eq
      have step : (τ^(k+1)) c.out = τ i := by rw [pow_succ',Perm.mul_apply,hk]
      rw [←step,valPow,←hk,valPow,pow_succ',mul_assoc]
    refine ⟨⟨v,End.mem_eigenspace_iff.mpr (funext wt)⟩,?_⟩
    funext c
    simpa [ev,c.property] using valPow c.val 0

theorem cyclicBoundaryEigen_finrank {n : ℕ} {μ : S} (prim : IsPrimitiveRoot μ n) :
    finrank S (End.eigenspace (LinearMap.funLeft S S (τ : I → I)) μ) =
      Nat.card (CompatiblePunctureOrbits τ n) := by
  classical
  let := Fintype.ofFinite (CompatiblePunctureOrbits τ n)
  rw [(cyclicBoundaryEigenCoordinates τ prim).finrank_eq,finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]
end DimensionGrowth.Fourier
