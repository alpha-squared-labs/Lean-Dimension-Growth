/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Geometry
public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import TauCeti.RingTheory.MvPolynomial.Groebner.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.Data.Finsupp.Weight

/-! Hilbert polynomials in the homogeneous-coordinate convention of the height and projection reductions.
A finite Gröbner basis determines whether an exponent is standard by comparing
each of its coordinates with finitely many fixed integers. On each resulting
piece the remaining exponents vary freely. -/

public noncomputable section
open MvPolynomial MonomialOrder
namespace DimensionGrowth

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- A finite coordinatewise truncation of a monomial exponent. -/
@[expose] def capExponent {n : ℕ} (B : ℕ) (a : Fin n →₀ ℕ) : Fin n → Fin (B+1) :=
  fun i ↦ ⟨min (a i) B, Nat.lt_succ_of_le (min_le_right ..)⟩

/-- A finite list of truncated exponents tests membership in the set of
standard monomials of the entire ideal. -/
theorem standardMonomial_patterns {k : Type*} [Field k] {n : ℕ} (m : MonomialOrder (Fin n))
    (I : Ideal (Poly k n)) : ∃ (B : ℕ) (T : Finset (Fin n → Fin (B+1))),
      ∀ a, a ∈ m.standardMonomials I ↔ capExponent B a ∈ T := by
  classical
  obtain ⟨G,hG⟩ := m.exists_finset_isGroebnerBasis I
  let B := G.sup (fun g ↦ Finset.univ.sup (m.degree g : Fin n → ℕ))
  have bound {g} (hg : g ∈ G) (i) : m.degree g i ≤ B :=
    (Finset.le_sup (f := (m.degree g : Fin n → ℕ)) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun g ↦ Finset.univ.sup (m.degree g : Fin n → ℕ)) hg)
  let T := Finset.univ.filter fun c : Fin n → Fin (B+1) ↦
    ∀ g ∈ G, g ≠ 0 → ¬ ∀ i, m.degree g i ≤ (c i : ℕ)
  refine ⟨B,T,fun a ↦ ?_⟩
  rw [mem_standardMonomials_iff, Finset.mem_filter]
  constructor
  · intro h
    exact ⟨Finset.mem_univ _, fun g hg hn hle ↦ h g (hG.subset hg) hn
      (fun i ↦ (hle i).trans (min_le_left ..))⟩
  · rintro ⟨_,h⟩ p hp hn hle
    obtain ⟨g,hg,hg0,hgp⟩ := hG.exists_degree_le_degree hp hn
    exact h g hg hg0 fun i ↦ le_min ((hgp i).trans (hle i)) (bound hg i)

abbrev FreeExponent {n B : ℕ} (c : Fin n → Fin (B+1)) := {i : Fin n // (c i : ℕ) = B}

@[expose] def patternWeight {n B : ℕ} (c : Fin n → Fin (B+1)) := ∑ i, (c i : ℕ)

private def expandExponent {n B : ℕ} (c : Fin n → Fin (B+1)) (u : FreeExponent c →₀ ℕ) :
    Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦
      (c i : ℕ) + if h : (c i : ℕ) = B then u ⟨i,h⟩ else 0

private def residualExponent {n B : ℕ} (c : Fin n → Fin (B+1)) (a : Fin n →₀ ℕ) :
    FreeExponent c →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ a i.val - B

private theorem cap_expand {n B : ℕ} (c : Fin n → Fin (B+1)) (u : FreeExponent c →₀ ℕ) :
    capExponent B (expandExponent c u) = c := by
  funext i
  apply Fin.ext
  by_cases h : (c i : ℕ) = B
  · simp [capExponent, expandExponent, h]
  · simpa [capExponent, expandExponent, h] using (Nat.le_of_lt_succ (c i).isLt)

private theorem residual_expand {n B : ℕ} (c : Fin n → Fin (B+1)) (u : FreeExponent c →₀ ℕ) :
    residualExponent c (expandExponent c u) = u := by
  ext i
  simp [residualExponent, expandExponent, i.property]

private theorem expand_residual {n B : ℕ} {c : Fin n → Fin (B+1)} {a : Fin n →₀ ℕ}
    (ha : capExponent B a = c) : expandExponent c (residualExponent c a) = a := by
  ext i
  have h : min (a i) B = (c i : ℕ) := congrArg Fin.val (congrFun ha i)
  by_cases hi : (c i : ℕ) = B
  · simp [expandExponent, residualExponent, hi]
    omega
  · simpa [expandExponent, hi] using (show (c i : ℕ) = a i by omega)

private theorem degree_expand {n B : ℕ} (c : Fin n → Fin (B+1)) (u : FreeExponent c →₀ ℕ) :
    (expandExponent c u).degree = patternWeight c + u.degree := by
  classical
  simp only [Finsupp.degree_eq_sum, expandExponent, Finsupp.equivFunOnFinite_symm_apply_apply,
    Finset.sum_add_distrib, patternWeight, add_right_inj]
  let f (i : Fin n) := if h : (c i : ℕ) = B then u ⟨i,h⟩ else 0
  have on (i : FreeExponent c) : f i.val = u i := by simp [f, i.property]
  have off (i : {i : Fin n // ¬(c i : ℕ) = B}) : f i.val = 0 := by simp [f, i.property]
  change ∑ i, f i = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ (c i : ℕ) = B) f]
  simp only [on, off, Finset.sum_const_zero, add_zero]

private theorem patternWeight_le {n B : ℕ} (c : Fin n → Fin (B+1)) : patternWeight c ≤ n*B := by
  simpa [patternWeight] using Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Fin n) _ ↦ Nat.le_of_lt_succ (c i).isLt)

/-- For each surviving pattern its contribution in a large degree is the
number of monomials in exactly the coordinates at the truncation threshold. -/
theorem hilbertFunction_patterns {k : Type*} [Field k] {n : ℕ} (I : Ideal (Poly k n))
    (hI : I.IsHomogeneous (weightedHomogeneousSubmodule k (1 : Fin n → ℕ)))
    (m : MonomialOrder (Fin n)) {B : ℕ} (T : Finset (Fin n → Fin (B+1)))
    (test : ∀ a, a ∈ m.standardMonomials I ↔ capExponent B a ∈ T) (t : ℕ) (ht : n*B ≤ t) :
    hilbertFunction I t = ∑ c ∈ T, (Fintype.card (FreeExponent c)).multichoose (t-patternWeight c) := by
  classical
  let E := {a : Fin n →₀ ℕ // a ∈ m.standardMonomials I ∧ a.degree = t}
  let D := (c : T) × {u : FreeExponent c.val →₀ ℕ // u.degree = t-patternWeight c.val}
  let f : D → E := fun ⟨c,u⟩ ↦ ⟨expandExponent c.val u.val,
    (test _).mpr (by rw [cap_expand]; exact c.property), by
      rw [degree_expand, u.property, Nat.add_sub_of_le ((patternWeight_le c.val).trans ht)]⟩
  have inj : Function.Injective f := by
    rintro ⟨c,u⟩ ⟨c',v⟩ he
    have eq : expandExponent c.val u.val = expandExponent c'.val v.val := congrArg Subtype.val he
    obtain rfl : c = c' := Subtype.ext ((cap_expand _ _).symm.trans
      ((congrArg (capExponent B) eq).trans (cap_expand _ _)))
    obtain rfl : u = v := Subtype.ext ((residual_expand _ _).symm.trans
      ((congrArg (residualExponent c.val) eq).trans (residual_expand _ _)))
    rfl
  have surj : Function.Surjective f := by
    intro a
    let c : T := ⟨capExponent B a.val,(test _).mp a.property.1⟩
    have eq : expandExponent c.val (residualExponent c.val a.val) = a.val := expand_residual rfl
    have he := congrArg Finsupp.degree eq
    rw [degree_expand, a.property.2] at he
    exact ⟨⟨c,residualExponent c.val a.val,by omega⟩, Subtype.ext eq⟩
  have hcard : hilbertFunction I t = Nat.card E := by
    rw [hilbertFunction, ← weightedHomogeneousSubmodule_one, m.finrank_map_weightedHomogeneousSubmodule hI]
    apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro a
    change (_ ∧ Finsupp.weight (1 : Fin n → ℕ) a = t) ↔ (_ ∧ a.degree = t)
    rw [Finsupp.degree_eq_weight_one]
    rfl
  have (c : T) : Finite {u : FreeExponent c.val →₀ ℕ // u.degree = t-patternWeight c.val} :=
    Finsupp.finite_degree_eq _
  rw [hcard, ← Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩), Nat.card_sigma]
  calc
    _ = ∑ c : T, (Fintype.card (FreeExponent c.val)).multichoose (t-patternWeight c.val) :=
      Finset.sum_congr rfl fun c _ ↦ Finsupp.ncard_setOf_degree_eq _
    _ = _ := Finset.sum_coe_sort T (fun c ↦
      (Fintype.card (FreeExponent c)).multichoose (t-patternWeight c))

/-- Each surviving pattern with `j+1` free coordinates contributes a
translate of the projective `j`-space Hilbert polynomial. -/
@[expose] def patternPolynomial {n B : ℕ} (c : Fin n → Fin (B+1)) : Polynomial ℚ :=
  match Fintype.card (FreeExponent c) with
  | 0 => 0
  | j+1 => Polynomial.preHilbertPoly ℚ j (patternWeight c)

private theorem patternPolynomial_eval {n B : ℕ} (c : Fin n → Fin (B+1))
    {t : ℕ} (ht : n*B < t) : (patternPolynomial c).eval (t : ℚ) =
      (Fintype.card (FreeExponent c)).multichoose (t-patternWeight c) := by
  have h := (patternWeight_le c).trans_lt ht
  cases hc : Fintype.card (FreeExponent c) with
  | zero =>
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt h)
    simp [patternPolynomial, hc, hv]
  | succ j =>
    rw [patternPolynomial, hc, Polynomial.preHilbertPoly_eq_choose_add_sub ℚ j (by omega),
      Nat.multichoose_eq, show j+1+(t-patternWeight c)-1 = (t-patternWeight c)+j by omega,
      show t+j-patternWeight c = (t-patternWeight c)+j by omega, Nat.choose_symm_add]

theorem hilbertPolynomial_of_patterns {k : Type*} [Field k] {n : ℕ} (I : Ideal (Poly k n))
    (hI : I.IsHomogeneous (weightedHomogeneousSubmodule k (1 : Fin n → ℕ)))
    (m : MonomialOrder (Fin n)) {B : ℕ} (T : Finset (Fin n → Fin (B+1)))
    (test : ∀ a, a ∈ m.standardMonomials I ↔ capExponent B a ∈ T) :
    ∀ t > n*B, (∑ c ∈ T, patternPolynomial c).eval (t : ℚ) = hilbertFunction I t := by
  intro t ht
  rw [Polynomial.eval_finsetSum, hilbertFunction_patterns I hI m T test t ht.le, Nat.cast_sum]
  exact Finset.sum_congr rfl fun c _ ↦ patternPolynomial_eval c ht

/-- Every polynomial in the coordinates that are free in a surviving
pattern injects into the quotient, even if the original ideal is reducible. -/
theorem patternCoordinates_independent {k : Type*} [Field k] {n : ℕ} (I : Ideal (Poly k n))
    (m : MonomialOrder (Fin n)) {B : ℕ} (T : Finset (Fin n → Fin (B+1)))
    (test : ∀ a, a ∈ m.standardMonomials I ↔ capExponent B a ∈ T)
    {c : Fin n → Fin (B+1)} (hc : c ∈ T) :
    AlgebraicIndependent k (fun i : FreeExponent c ↦ Ideal.Quotient.mkₐ k I (X i.val)) := by
  classical
  apply algebraicIndependent_iff.mpr
  intro p h
  let v : FreeExponent c → Fin n := Subtype.val
  let g := rename v p
  have comp : (Ideal.Quotient.mkₐ k I).comp (rename v) =
      aeval (fun i : FreeExponent c ↦ Ideal.Quotient.mkₐ k I (X i.val)) := by ext; simp [v]
  have hg : g ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp ((DFunLike.congr_fun comp p).trans h)
  by_contra hn
  have gn := (map_ne_zero_iff _ (rename_injective _ Subtype.val_injective)).mpr hn
  have lead : m.degree g ∈ g.support := m.degree_mem_support gn
  let u : FreeExponent c →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i ↦ m.degree g i.val)
  have full : expandExponent c u ∈ m.standardMonomials I := (test _).mpr (by rw [cap_expand]; exact hc)
  apply (mem_standardMonomials_iff.mp full) g hg gn
  intro i
  by_cases hi : (c i : ℕ) = B
  · simp [expandExponent, u, hi]
  · have hz : m.degree g i = 0 := by
      by_contra hn'
      have hv : i ∈ g.vars := by
        rw [vars_eq_support_biUnion_support, Finset.mem_biUnion]
        exact ⟨_,lead,Finsupp.mem_support_iff.mpr hn'⟩
      obtain ⟨j,_,hj⟩ := mem_vars_rename v p hv
      exact hi (hj ▸ j.property)
    simp [hz]

end DimensionGrowth
