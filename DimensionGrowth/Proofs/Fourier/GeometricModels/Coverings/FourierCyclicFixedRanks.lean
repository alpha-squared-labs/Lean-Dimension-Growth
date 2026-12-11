/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSplitPeriodicDimension
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Recover the character ranks of a cyclic action from the fixed ranks for
its subgroups. The divisor sums can also be compared for virtual characters. -/
public noncomputable section
open Module Polynomial
namespace DimensionGrowth.Fourier
variable {S V : Type*} [Field S] [AddCommGroup V] [Module S V] [FiniteDimensional S V]

private theorem splitKernelRank (T : End S V) (s : Finset S) :
    finrank S (LinearMap.ker (aeval T (∏ x ∈ s, (X - C x)))) =
      ∑ x ∈ s, finrank S (T.eigenspace x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have zero : LinearMap.ker (aeval T (∏ x ∈ (∅ : Finset S), (X - C x))) = ⊥ := by
      rw [Finset.prod_empty, map_one]; exact LinearMap.ker_id
    exact (congrArg (fun W : Submodule S V ↦ finrank S W) zero).trans (by simp)
  | @insert a s fresh ih =>
    have cop : IsCoprime (X - C a) (∏ x ∈ s, (X - C x)) :=
      IsCoprime.prod_right fun x hx ↦ isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ fresh (h ▸ hx)))
    have dis := disjoint_ker_aeval_of_isCoprime T cop
    have add := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (aeval T (X - C a)))
      (LinearMap.ker (aeval T (∏ x ∈ s, (X - C x))))
    rw [dis.eq_bot,finrank_bot,add_zero] at add
    have single : LinearMap.ker (aeval T (X - C a)) = T.eigenspace a := by
      rw [End.eigenspace_def]; simp [Algebra.algebraMap_eq_smul_one]
    rw [Finset.prod_insert fresh,←sup_ker_aeval_eq_ker_aeval_mul_of_coprime T cop,add,single,ih,
      Finset.sum_insert fresh]

/-- Fixed vectors of the d-th power count once each weight whose order
divides d. It suffices that the coefficient field contain a primitive root. -/
theorem fixedRank_eq_sum_primitive (T : End S V) {d : ℕ} (pos : 0 < d) {ζ : S}
    (root : IsPrimitiveRoot ζ d) :
    finrank S ((T^d).eigenspace 1) =
      ∑ n ∈ d.divisors, ∑ x ∈ primitiveRoots n S, finrank S (T.eigenspace x) := by
  classical
  have e := splitKernelRank T (nthRootsFinset d (1:S))
  rw [←X_pow_sub_one_eq_prod pos root] at e
  have ker : LinearMap.ker (aeval T ((X:S[X])^d - 1)) = (T^d).eigenspace 1 := by
    rw [End.eigenspace_def]; simp
  rw [ker,IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,Finset.sum_biUnion] at e
  · exact e
  · intro i _ j _ h
    exact IsPrimitiveRoot.disjoint h

/-- An integer-valued discrepancy per character order vanishes if its Euler
totient weighted sum vanishes on every divisor of the group order. -/
theorem cyclicEuler_eq_of_subgroupTests {m : ℕ} (delta : ℕ → ℤ)
    (tests : ∀ d, d ∣ m → 0 < d → ∑ n ∈ d.divisors, (n.totient : ℤ) * delta n = 0)
    {d : ℕ} (dvd : d ∣ m) (pos : 0 < d) : delta d = 0 := by
  classical
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have keep : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,pos.ne'⟩
    have erase : ∑ n ∈ d.divisors.erase d, (n.totient : ℤ) * delta n = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hn
      have div := (Nat.mem_divisors.mp mem).1
      have lt := lt_of_le_of_ne (Nat.le_of_dvd pos div) ne
      rw [ih n lt (div.trans dvd) (Nat.pos_of_mem_divisors mem),mul_zero]
    have total := Finset.sum_erase_add (s := d.divisors) (fun n : ℕ ↦ (n.totient : ℤ) * delta n) keep
    rw [erase,zero_add,tests d dvd pos] at total
    exact (mul_eq_zero.mp total).resolve_left (by exact_mod_cast (Nat.totient_pos.mpr pos).ne')
end DimensionGrowth.Fourier
