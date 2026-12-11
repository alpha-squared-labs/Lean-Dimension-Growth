/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzTameInertia
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Prime.Factorial

/-! Finite-coefficient wild inertia. The first precision is killed by
the uniform cardinality bound. Across a short exact coefficient sequence
a wild element fixing the two outer groups also fixes the middle group. -/

public noncomputable section
namespace DimensionGrowth.Katz
variable {Γ R M : Type*} [Group Γ] [TopologicalSpace Γ] [Ring R] [AddCommGroup M] [Module R M]
variable (ρ : Γ →* Module.End R M)

private def actionPermutation : Γ →* Equiv.Perm M where
  toFun g := {
    toFun := ρ g
    invFun := ρ g⁻¹
    left_inv := fun x ↦ by rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
    right_inv := fun x ↦ by rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self] }
  map_one' := by ext x; exact DFunLike.congr_fun (map_one ρ) x
  map_mul' g h := by ext x; exact DFunLike.congr_fun (map_mul ρ g h) x

variable {p : ℕ} (wild : ∀ U : OpenNormalSubgroup Γ, IsPGroup p (Γ ⧸ U.toSubgroup))
  [Finite M] (cont : ∀ x, IsOpen {g : Γ | ρ g x = x})

omit [TopologicalSpace Γ] in
/-- One exponent for all permutations induced on a finite coefficient module. -/
theorem finiteAction_factorial (g : Γ) :
    ρ (g ^ (Nat.card M).factorial) = 1 := by
  classical
  let _ := Fintype.ofFinite M
  have card : Nat.card (Equiv.Perm M) = (Nat.card M).factorial := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_perm]
  have power := pow_card_eq_one' (x := actionPermutation ρ g)
  rw [card, ← map_pow] at power
  exact LinearMap.ext (Equiv.congr_fun power)

omit [Finite M] in
/-- An endomorphism fixing its first differences acts by translation along them. -/
theorem pow_apply_of_fixed_differences (u : Module.End R M) (stable : ∀ x, u (u x-x) = u x-x)
    (k : ℕ) (x : M) : (u^k) x = x + k • (u x-x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_add,map_nsmul,stable,succ_nsmul]
    abel

include cont in
private theorem actionPermutation_openKer : IsOpen ((actionPermutation ρ).ker : Set Γ) := by
  have eq : ((actionPermutation ρ).ker : Set Γ) = ⋂ x : M, {g : Γ | ρ g x = x} := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker,Set.mem_iInter,Set.mem_ofPred_eq]
    exact ⟨fun h x ↦ Equiv.congr_fun h x,fun h ↦ Equiv.ext h⟩
  exact eq ▸ isOpen_iInter_of_finite cont

include wild cont in
theorem finiteWildAction_power (g : Γ) : ∃ m : ℕ, (ρ g)^(p^m) = 1 := by
  let τ := actionPermutation ρ
  let U : OpenNormalSubgroup Γ := ⟨⟨τ.ker,actionPermutation_openKer ρ cont⟩,inferInstance⟩
  have group : IsPGroup p τ.range := (wild U).of_equiv (QuotientGroup.quotientKerEquivRange τ)
  obtain ⟨m,hm⟩ := group ⟨τ g,g,rfl⟩
  have hp : τ (g^(p^m)) = 1 := (map_pow ..).trans (congrArg Subtype.val hm)
  exact ⟨m,by rw [← map_pow]; exact LinearMap.ext (Equiv.congr_fun hp)⟩

include wild cont in
theorem finiteWildAction_fixed [Fact p.Prime] (small : Nat.card M < p) (g : Γ) : ρ g = 1 := by
  classical
  let _ := Fintype.ofFinite M
  let τ := actionPermutation ρ
  obtain ⟨m,hm⟩ := finiteWildAction_power ρ wild cont g
  have hτ : (τ g)^(p^m) = 1 := by
    rw [← map_pow]
    exact Equiv.ext (fun x ↦ DFunLike.congr_fun ((map_pow ρ ..).trans hm) x)
  have hcard : p.Coprime (Nat.card (Equiv.Perm M)) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm]
    exact (Fact.out : p.Prime).coprime_factorial_of_lt (by simpa only [Nat.card_eq_fintype_card] using small)
  have fixed : τ g = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hcard.pow_left m)
    (orderOf_dvd_of_pow_eq_one hτ) (orderOf_dvd_natCard _))
  exact LinearMap.ext (Equiv.congr_fun fixed)

omit [Finite M] in
/-- If the difference of the action and identity takes values in fixed
vectors killed by an ℓ-power, its p-power order forces the action to
be the identity. This applies when these vectors come from a previous
precision of cohomology. -/
theorem fixed_of_fixed_differences (u : Module.End R M) {P L : ℕ} (coprime : P.Coprime L)
    (order : u^P = 1) (stable : ∀ x, u (u x-x) = u x-x) (ann : ∀ x, L • (u x-x) = 0) : u = 1 := by
  ext x
  let z := u x-x
  have zero : P • z = 0 := by
    have h := pow_apply_of_fixed_differences u stable P x
    rw [order,one_apply_eq_self] at h
    exact (add_eq_left.mp h.symm)
  have hz : addOrderOf z = 1 := Nat.eq_one_of_dvd_coprimes coprime
    (addOrderOf_dvd_of_nsmul_eq_zero zero) (addOrderOf_dvd_of_nsmul_eq_zero (ann x))
  exact sub_eq_zero.mp (show z = 0 by simpa only [hz,one_nsmul] using addOrderOf_nsmul_eq_zero z)

end DimensionGrowth.Katz
