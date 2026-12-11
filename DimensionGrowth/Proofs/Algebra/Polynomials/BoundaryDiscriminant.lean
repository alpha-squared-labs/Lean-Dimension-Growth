/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import TauCeti.RingTheory.Polynomial.Resultant.FormDiscriminant
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.MultiplicationMinors
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Polynomial.ContentIdeal
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.LocalProperties.Basic

/-! The finite-place discriminant estimate in the strong coefficient-height cutoff. Squared differences
of integral roots in a local splitting ring each contribute the extended
ideal of the original prime. The discriminant descends with the exact
number of pairs. Its global content contributes separately. -/

public noncomputable section
open Polynomial NumberField
open scoped BigOperators Classical
namespace DimensionGrowth

theorem formDiscr_mem_contentPow {K : Type} [Field K] [NumberField K]
    (f : Polynomial (Integers K)) (n : ℕ) : f.formDiscr n ∈ f.contentIdeal^(2*n-2) := by
  apply Ideal.mem_of_localization_maximal
  intro P hP
  let R := Localization.AtPrime P
  let φ := algebraMap (Integers K) R
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Integers K) (NeZero.ne P) R
  let F := f.map φ
  let z := Submodule.IsPrincipal.generator F.contentIdeal
  have span : Ideal.span {z} = F.contentIdeal := Ideal.span_singleton_generator _
  obtain ⟨H,eq⟩ := (C_dvd_iff_dvd_coeff z F).mpr fun i ↦
    (Submodule.IsPrincipal.mem_iff_generator_dvd F.contentIdeal).mp (F.coeff_mem_contentIdeal i)
  change φ (f.formDiscr n) ∈ Ideal.map φ _
  rw [← formDiscr_map,Ideal.map_pow,← contentIdeal_map_eq_map_contentIdeal]
  change F.formDiscr n ∈ F.contentIdeal^_
  rw [← span,Ideal.span_singleton_pow,Ideal.mem_span_singleton,eq,formDiscr_C_mul]
  exact dvd_mul_right .. 

private theorem boundaryPairCount (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 4) :
    ∑ i : Fin n, (Finset.Ioi i).card = n.choose 2 := by
  interval_cases n <;> decide

/-- A single base-prime ideal occurs in every squared difference. Its
extension can be a ramified power of the maximal ideal. -/
theorem boundaryFormDiscr_mem {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.FaithfullyFlat R S] (J : Ideal R) (f : Polynomial R)
    (lo : 2 ≤ f.natDegree) (hi : f.natDegree ≤ 4)
    (r : Fin f.natDegree → S) (roots : f.IsRootEnumeration r)
    (depth : ∀ i j, i < j → (r i-r j)^2 ∈ J.map (algebraMap R S)) :
    f.formDiscr f.natDegree ∈ J^(f.natDegree.choose 2) := by
  let φ := algebraMap R S
  let I := J.map φ
  have row (i : Fin f.natDegree) :
      (∏ j ∈ Finset.Ioi i, (r i-r j)^2) ∈ I^(Finset.Ioi i).card := by
    simpa only [Finset.prod_const] using Ideal.prod_mem_prod (I := fun _ ↦ I)
      (fun j (hj : j ∈ Finset.Ioi i) ↦ depth i j (Finset.mem_Ioi.mp hj))
  have pairs := Ideal.prod_mem_prod (s := Finset.univ) (I := fun i : Fin f.natDegree ↦ I^(Finset.Ioi i).card)
    (fun i _ ↦ row i)
  rw [Finset.prod_pow_eq_pow_sum,boundaryPairCount _ lo hi] at pairs
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (J^(f.natDegree.choose 2))]
  change φ (f.formDiscr f.natDegree) ∈ Ideal.map φ _
  rw [Ideal.map_pow,formDiscr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq_of_natDegree_eq rfl roots]
  exact (I^_).mul_mem_left _ pairs

end DimensionGrowth
