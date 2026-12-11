/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.OtherPrimeSum
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! Add the specified prime to the other-prime estimate for the very same
nonzero integral ideal. The specified prime can also have norm above the cutoff. -/

public noncomputable section
open UniqueFactorizationMonoid
open scoped BigOperators Classical
namespace DimensionGrowth

private theorem powerOrder_eq_count {K : Type} [Field K] [NumberField K] (I P : Ideal (Integers K))
    (nz : I ≠ ⊥) (prime : P.IsPrime) :
    sSup {j : ℕ | I ≤ P^j} = (normalizedFactors I).count P := by
  let := prime
  have fm := Ideal.finiteMultiplicity prime.ne_top nz
  rw [Ideal.count_normalizedFactors_eq_multiplicity]
  have ord (j : ℕ) : I ≤ P^j ↔ j ≤ multiplicity P I := Ideal.dvd_iff_le.symm.trans fm.pow_dvd_iff_le_multiplicity
  exact IsGreatest.csSup_eq ⟨(ord _).mpr le_rfl,fun j hj ↦ (ord j).mp hj⟩

theorem specifiedPrime_add_otherOrders {K : Type} [Field K] [NumberField K] (I P : Ideal (Integers K))
    (nz : I ≠ ⊥) (np : P ≠ ⊥) (prime : P.IsPrime) (X : ℝ) :
    let S := {J : Ideal (Integers K) | J ≠ ⊥ ∧ J.IsPrime ∧ J ≠ P ∧ (J.absNorm:ℝ) ≤ X}
    let order := fun J ↦ ((sSup {j : ℕ | I ≤ J^j} : ℕ):ℝ)
    order P*Real.log P.absNorm + (∑ᶠ J ∈ S, order J*Real.log J.absNorm) ≤ Real.log I.absNorm := by
  intro S order
  have finite : S.Finite := (primesUpTo_finite K X).subset (fun J h ↦ ⟨h.1,h.2.1,h.2.2.2⟩)
  let T := insert P finite.toFinset
  let F := normalizedFactors I
  let U := T ∪ F.toFinset
  have inT (J) (hj : J ∈ T) : J ≠ ⊥ ∧ J.IsPrime := by
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact ⟨np,prime⟩
    · exact ⟨(finite.mem_toFinset.mp h).1,(finite.mem_toFinset.mp h).2.1⟩
  have pos (J : Ideal (Integers K)) (hj : J ∈ U) : 0 < (J.absNorm:ℝ) := by
    have nJ : J ≠ ⊥ := by
      rcases Finset.mem_union.mp hj with h | h
      · exact (inT _ h).1
      · exact ne_zero_of_mem_normalizedFactors (Multiset.mem_toFinset.mp h)
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nJ)
  have prod : I = ∏ J ∈ U, J^F.count J :=
    (Ideal.prod_normalizedFactors_eq_self nz).symm.trans
      (Finset.prod_multiset_count_of_subset F U Finset.subset_union_right)
  have norms : (I.absNorm:ℝ) = ∏ J ∈ U, (J.absNorm:ℝ)^F.count J := by
    simpa only [map_prod,map_pow,Nat.cast_prod,Nat.cast_pow] using
      congrArg (fun J : Ideal (Integers K) ↦ (J.absNorm:ℝ)) prod
  have sum : Real.log I.absNorm = ∑ J ∈ U, (F.count J:ℝ)*Real.log J.absNorm := by
    rw [norms, Real.log_prod (fun J hj ↦ (pow_pos (pos J hj) _).ne')]
    simp only [Real.log_pow]
  have outside : P ∉ finite.toFinset := fun h ↦ (finite.mem_toFinset.mp h).2.2.1 rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ finite,
    ← Finset.sum_insert (f := fun J ↦ order J * Real.log J.absNorm) outside,sum]
  calc
    (∑ J ∈ T, order J*Real.log J.absNorm) = ∑ J ∈ T, (F.count J:ℝ)*Real.log J.absNorm := by
      apply Finset.sum_congr rfl
      intro J hJ
      rw [show order J = (F.count J:ℝ) from congrArg (Nat.cast : ℕ → ℝ)
        (powerOrder_eq_count I J nz (inT J hJ).2)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun J hJ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast
        (show 1 ≤ J.absNorm by exact_mod_cast pos J hJ))))

end DimensionGrowth
