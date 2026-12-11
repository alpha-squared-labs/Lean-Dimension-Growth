/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Lattices
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Algebra.Polynomial.OfFn

/-! Integral representatives primitive at a prescribed prime of a
number field. The common multiplier may depend on the tuple and prime.
This suffices for projective heights and for discriminant divisibility. -/

public noncomputable section
open NumberField Polynomial
open scoped Classical
namespace DimensionGrowth

private theorem dividesCoordinates {R ι : Type*} [CommRing R] [PreValuationRing R]
    (x : ι → R) (s : Finset ι) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, x i ∣ x j := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact ⟨a,by simp,by simp⟩
    obtain ⟨i,hi,div⟩ := ih ne
    rcases ValuationRing.dvd_total (x a) (x i) with h | h
    · refine ⟨a,Finset.mem_insert_self ..,fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact dvd_refl _
      · exact h.trans (div j hj)
    · refine ⟨i,Finset.mem_insert_of_mem hi,fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact h
      · exact div j hj

/-- A nonzero finite tuple can be scaled into the integers with some
coordinate a unit at P, even when its global coordinate ideal is nonprincipal. -/
theorem primePrimitiveTuple {K ι : Type} [Field K] [NumberField K] [Finite ι]
    (x : ι → K) (nx : x ≠ 0) (P : Ideal (Integers K)) [P.IsPrime] (nP : P ≠ ⊥) :
    ∃ (z : ι → Integers K) (a : K), a ≠ 0 ∧ (∀ i, (z i : K) = a*x i) ∧ ∃ i, z i ∉ P := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨t,nt⟩ := Function.ne_iff.mp nx
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (Integers K)) x
  choose w hw using hb
  let L := Localization.AtPrime P
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Integers K) nP L
  let ψ := algebraMap (Integers K) L
  have inj : Function.Injective ψ := IsLocalization.injective L P.primeCompl_le_nonZeroDivisors
  have nb : (b.val:K) ≠ 0 := by simp
  have first (i) : (w i:K) = (b.val:K)*x i := by simpa [Algebra.smul_def] using hw i
  have nt' : ψ (w t) ≠ 0 := (map_ne_zero_iff _ inj).mpr (fun h ↦
    (mul_ne_zero nb nt) ((first t).symm.trans (by simp [h])))
  obtain ⟨k,_,minimum⟩ := dividesCoordinates (ψ ∘ w) Finset.univ ⟨t,Finset.mem_univ _⟩
  choose y hy using fun i ↦ minimum i (Finset.mem_univ _)
  have nk : ψ (w k) ≠ 0 := fun h ↦ nt' (by simpa [Function.comp_def,h] using hy t)
  have yk : y k = 1 := mul_left_cancel₀ nk ((hy k).symm.trans (mul_one _).symm)
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite P.primeCompl y
  choose z hz using hd
  have value (i) : ψ (z i) = ψ d.val*y i := by simpa only [Algebra.smul_def] using hz i
  have unit : z k = d.val := inj (by rw [value,yk,mul_one])
  have wk : (w k:K) ≠ 0 := (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr
    ((map_ne_zero_iff _ inj).mp nk)
  have nd : (d.val:K) ≠ 0 := by
    apply (map_ne_zero_iff (algebraMap (Integers K) K) RingOfIntegers.coe_injective).mpr
    exact fun h ↦ d.property (h ▸ P.zero_mem)
  refine ⟨z,(d.val:K)*(b.val:K)/(w k:K),div_ne_zero (mul_ne_zero nd nb) wk,fun i ↦ ?_,
    k,unit ▸ d.property⟩
  have cross : w k*z i = d.val*w i := by
    apply inj
    simp only [map_mul,value]
    rw [show ψ (w i) = ψ (w k)*y i from hy i]
    ring
  have eqn := congrArg (algebraMap (Integers K) K) cross
  simp only [map_mul] at eqn
  change (w k:K)*(z i:K) = (d.val:K)*(w i:K) at eqn
  rw [first i] at eqn
  field_simp [wk]
  linear_combination eqn

/-- A polynomial over K has a proportional integral equation with
nonzero reduction at any prescribed nonzero prime. -/
theorem primePrimitivePolynomial {K : Type} [Field K] [NumberField K]
    (f : K[X]) (nf : f ≠ 0) (P : Ideal (Integers K)) [P.IsPrime] (nP : P ≠ ⊥) :
    ∃ (h : Polynomial (Integers K)) (a : K), a ≠ 0 ∧ h.map (algebraMap (Integers K) K) = C a*f ∧
      ∃ i, h.coeff i ∉ P := by
  let x (i : Fin (f.natDegree+1)) := f.coeff i.val
  have nx : x ≠ 0 := fun h ↦ (leadingCoeff_ne_zero.mpr nf) (congrFun h (Fin.last _))
  obtain ⟨z,a,na,eq,k,hk⟩ := primePrimitiveTuple x nx P nP
  refine ⟨ofFn _ z,a,na,?_,k.val,by rwa [ofFn_coeff_eq_val_of_lt _ k.isLt]⟩
  ext i
  rw [coeff_map,coeff_C_mul]
  by_cases hi : i < f.natDegree+1
  · rw [ofFn_coeff_eq_val_of_lt _ hi]
    exact eq ⟨i,hi⟩
  · rw [ofFn_coeff_eq_zero_of_ge _ (by omega),map_zero,coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]

end DimensionGrowth
