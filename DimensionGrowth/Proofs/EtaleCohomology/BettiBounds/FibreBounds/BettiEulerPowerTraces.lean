/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionEulerBound
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneCurveTraceWeights
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Tactic

/-! Recover the geometric Euler characteristic from the degree of the
arithmetic L-function using the traces of positive Frobenius powers. -/
@[expose] public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

/-- On a finite set of nonzero roots a linear relation among all positive
power sums holds in degree zero as well, including repeated roots. -/
theorem powerTrace_mass_zero {I : Type*} (s : Finset I) (z w : I → ℂ) (units : ∀ i ∈ s, z i ≠ 0)
    (powers : ∀ n : ℕ, ∑ i ∈ s, w i * z i^(n+1) = 0) : ∑ i ∈ s, w i = 0 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha] at powers ⊢
    have step (n : ℕ) : ∑ i ∈ s, (w i*(z i-z a))*z i^(n+1) = 0 := by
      have eq : ∑ i ∈ s, (w i*(z i-z a))*z i^(n+1) =
          (∑ i ∈ s,w i*z i^(n+2)) - (∑ i ∈ s,w i*z i^(n+1))*z a := by
        rw [Finset.sum_mul,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [eq]
      linear_combination powers (n+1) - (z a)*powers n
    have mass := ih (fun i ↦ w i*(z i-z a)) (fun i hi ↦ units i (Finset.mem_insert_of_mem hi)) step
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at mass
    have first := powers 0
    simp only [zero_add,pow_one] at first
    apply (mul_eq_zero.mp (show (w a+∑ i ∈ s,w i)*z a = 0 by linear_combination first-mass)).resolve_right
    exact units a (Finset.mem_insert_self ..)

/-- Power sums of the reciprocal roots, with their multiplicities. -/
def reciprocalPowerSum (P : ℂ[X]) (n : ℕ) : ℂ := ∑ a : P.reverse.roots, (a:ℂ)^n

private theorem reverse_root_ne_zero (P : ℂ[X]) (norm : P.coeff 0 = 1) (a : P.reverse.roots) : (a:ℂ) ≠ 0 := by
  have nz : P ≠ 0 := fun h ↦ by simp [h] at norm
  have ev : P.reverse.IsRoot (a:ℂ) := Polynomial.isRoot_of_mem_roots Multiset.coe_mem
  intro za
  rw [za,zero_isRoot_iff_coeff_zero_eq_zero,coeff_zero_reverse] at ev
  exact (leadingCoeff_ne_zero.mpr nz) ev

private theorem reciprocalPowerSum_zero (P : ℂ[X]) (norm : P.coeff 0 = 1) :
    reciprocalPowerSum P 0 = P.natDegree := by
  have low : P.natTrailingDegree = 0 := (natTrailingDegree_eq_zero_of_constantCoeff_ne_zero (by simp [norm] : P.coeff 0 ≠ 0))
  simp [reciprocalPowerSum,← (IsAlgClosed.splits P.reverse).natDegree_eq_card_roots,reverse_natDegree,low]

/-- Positive trace sums determine the difference of the denominator and
numerator degrees despite cancellations in an arithmetic rational function. -/
theorem euler_of_spectral_traces {I : Type*} [Fintype I] (a : I → ℂ) (nz : ∀ i, a i ≠ 0)
    (weight : I → ℤ) (P Q : ℂ[X]) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (trace : ∀ n : ℕ, ∑ i, (weight i:ℂ)*a i^(n+1) =
      reciprocalPowerSum Q (n+1) - reciprocalPowerSum P (n+1)) :
    ∑ i, weight i = (Q.natDegree : ℤ) - P.natDegree := by
  classical
  let J := I ⊕ (P.reverse.roots ⊕ Q.reverse.roots)
  let z : J → ℂ := Sum.elim a (Sum.elim (fun p ↦ (p:ℂ)) (fun q ↦ (q:ℂ)))
  let w : J → ℂ := Sum.elim (fun i ↦ (weight i:ℂ)) (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1))
  have nonzero (j : J) : z j ≠ 0 := by
    rcases j with i | (p | q)
    · exact nz i
    · exact reverse_root_ne_zero P p0 p
    · exact reverse_root_ne_zero Q q0 q
  have all (n : ℕ) : ∑ j, w j*z j^(n+1) = 0 := by
    simp only [J,Fintype.sum_sum_type,w,z,Sum.elim_inl,Sum.elim_inr,one_mul,neg_one_mul,Finset.sum_neg_distrib]
    have t := trace n
    unfold reciprocalPowerSum at t
    linear_combination t
  have mass := powerTrace_mass_zero Finset.univ z w (fun j _ ↦ nonzero j) all
  have count (R : ℂ[X]) (h : R.coeff 0 = 1) : (Fintype.card R.reverse.roots : ℂ) = R.natDegree := by
    simpa [reciprocalPowerSum] using reciprocalPowerSum_zero R h
  simp only [J,Fintype.sum_sum_type,w,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,mul_neg,count P p0,count Q q0] at mass
  exact_mod_cast (show (∑ i, (weight i:ℂ)) = (Q.natDegree:ℂ)-P.natDegree by linear_combination mass)

/-- Over any coefficient field embedded in the complex numbers, the
alternating trace formula in positive degrees identifies the Euler
characteristic with minus the reduced rational L-function degree. -/
theorem sectionEuler_eq_neg_lFunctionDegree {K : Type*} [Field K] (ι : K →+* ℂ)
    (V : ℕ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, FiniteDimensional K (V i)]
    (F : ∀ i, V i ≃ₗ[K] V i) (d : ℕ) (P Q : ℂ[X]) (p0 : P.coeff 0 = 1) (q0 : Q.coeff 0 = 1)
    (trace : ∀ n : ℕ, (∑ i ∈ Finset.range (d+1), (-1:ℂ)^i *
      ι (LinearMap.trace K (V i) ((F i).toLinearMap^(n+1)))) =
      reciprocalPowerSum Q (n+1) - reciprocalPowerSum P (n+1)) :
    sectionEuler (fun i ↦ Module.finrank K (V i)) d =
      -(algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q).intDegree := by
  classical
  let poly (i : ℕ) := (F i).toLinearMap.charpoly.map ι
  let I := (i : Fin (d+1)) × (poly i).roots
  let z (j : I) : ℂ := j.2
  let w (j : I) : ℤ := (-1)^j.1.val
  have units (j : I) : z j ≠ 0 := by
    intro bad
    have root : (poly j.1).IsRoot (z j) := isRoot_of_mem_roots Multiset.coe_mem
    rw [bad,zero_isRoot_iff_coeff_zero_eq_zero] at root
    change ((F j.1).toLinearMap.charpoly.map ι).coeff 0 = 0 at root
    rw [coeff_map,map_eq_zero] at root
    obtain ⟨v,nv,hv⟩ := (LinearMap.charpoly_constantCoeff_eq_zero_iff _).mp root
    exact nv ((F j.1).injective (hv.trans (map_zero (F j.1)).symm))
  have card (i : ℕ) : Fintype.card (poly i).roots = Module.finrank K (V i) := by
    rw [Multiset.card_coe,← (IsAlgClosed.splits (poly i)).natDegree_eq_card_roots]
    exact (Polynomial.natDegree_map _).trans (F i).toLinearMap.charpoly_natDegree
  have geom (n : ℕ) : ∑ j, (w j:ℂ)*z j^(n+1) = reciprocalPowerSum Q (n+1) - reciprocalPowerSum P (n+1) := by
    rw [← trace n,← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp only [w,z,Int.cast_pow,Int.cast_neg,Int.cast_one,← Finset.mul_sum]
    congr 1
    rw [Stacks.EtaleCohomology.map_trace_pow_eq_sum_roots_map_pow,Finset.sum_eq_multiset_sum]
    exact congrArg Multiset.sum (Multiset.map_univ _ (fun a : ℂ ↦ a^(n+1)))
  have mass := euler_of_spectral_traces z units w P Q p0 q0 geom
  have size : ∑ j, w j = sectionEuler (fun i ↦ Module.finrank K (V i)) d := by
    rw [Fintype.sum_sigma,sectionEuler,← Fin.sum_univ_eq_sum_range]
    simp only [w,Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have unit (T : ℂ[X]) (h : T.coeff 0 = 1) : algebraMap ℂ[X] (RatFunc ℂ) T ≠ 0 := by
    intro zero
    have b : T = 0 := IsFractionRing.injective ℂ[X] (RatFunc ℂ) (zero.trans (map_zero _).symm)
    simp [b] at h
  rw [RatFunc.intDegree_div (unit P p0) (unit Q q0),RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial,
    neg_sub,← size,mass]

end DimensionGrowth.BettiPhaseGraph
