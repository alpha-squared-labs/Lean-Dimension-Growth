/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertMonomials
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveDimension
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Comparing the projective Hilbert-polynomial degree with the Krull
dimension of a homogeneous coordinate domain, also over nonclosed fields. -/

public noncomputable section
open MvPolynomial Filter
open scoped Polynomial
namespace DimensionGrowth

attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem gradedIdeal_of_components {k : Type*} [Field k] {n : ℕ} {I : Ideal (Poly k n)}
    (h : ∀ g ∈ I, ∀ t : ℕ, homogeneousComponent t g ∈ I) :
    I.IsHomogeneous (weightedHomogeneousSubmodule k (1 : Fin n → ℕ)) := by
  intro t p hp
  change ((weightedDecomposition k (1 : Fin n → ℕ)).decompose' p t : Poly k n) ∈ I
  rw [weightedDecomposition.decompose'_apply]
  exact h p hp t

/-- Two rational polynomials agreeing in all sufficiently large integral
degrees coincide, including when one of them vanishes identically. -/
theorem hilbertPolynomial_unique {P Q : ℚ[X]} {T : ℕ}
    (h : ∀ t ≥ T, P.eval (t : ℚ) = Q.eval (t : ℚ)) : P = Q := by
  let f (j : ℕ) : ℚ := ((j+T : ℕ) : ℚ)
  have inj : Function.Injective f := by
    intro i j he
    change ((i+T : ℕ) : ℚ) = ((j+T : ℕ) : ℚ) at he
    have h' : i+T = j+T := by exact_mod_cast he
    omega
  exact P.eq_of_infinite_eval_eq Q ((Set.infinite_range_of_injective inj).mono
    (by rintro _ ⟨i,rfl⟩; exact h _ (Nat.le_add_left ..)))

private theorem natDegree_le_of_le_eventually {P Q : ℚ[X]} (hp : 0 < P.leadingCoeff) {T : ℕ}
    (h : ∀ t ≥ T, P.eval (t : ℚ) ≤ Q.eval (t : ℚ)) : P.natDegree ≤ Q.natDegree := by
  by_contra! hd
  have pos : 0 < (P-Q).leadingCoeff := by
    rwa [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hd)]
  obtain ⟨t,ht,hh⟩ := ((eventually_ge_atTop T).and (eventually_pos_eval_nat _ pos)).exists
  rw [Polynomial.eval_sub, sub_pos] at hh
  exact hh.not_ge (h t ht)

/-- A transcendence basis can be chosen from the actual homogeneous
coordinate functions of the given embedding. -/
theorem independent_projective_coordinates {k : Type*} [Field k] {n : ℕ}
    (I : Ideal (Poly k n)) [I.IsPrime] :
    ∃ (r : ℕ) (a : Fin r → Fin n), ringKrullDim (Poly k n ⧸ I) = r ∧
      AlgebraicIndependent k (fun i ↦ Ideal.Quotient.mkₐ k I (X (a i))) := by
  classical
  let A := Poly k n ⧸ I
  let : IsDomain A := inferInstanceAs (IsDomain (Poly k n ⧸ I))
  let q := Ideal.Quotient.mkₐ k I
  let x (i : Fin n) : A := q (X i)
  have gen : Algebra.adjoin k (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
    have eq : aeval (R := k) x = q := by ext i; simp [x]
    rw [eq]
    exact Ideal.Quotient.mk_surjective
  let : Algebra.IsIntegral (Algebra.adjoin k (Set.range x)) A :=
    Algebra.isIntegral_of_surjective fun a ↦ ⟨⟨a,gen ▸ Algebra.mem_top⟩,rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) A := Algebra.IsIntegral.isAlgebraic
  obtain ⟨S,hS,basis⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range x)
  let : Finite S := ((Set.finite_range x).subset hS).to_subtype
  let := Fintype.ofFinite S
  let e := (Fintype.equivFin S).symm
  choose a ha using fun i ↦ hS (e i).property
  refine ⟨_,a,?_,?_⟩
  · rw [finiteType_dimension_eq_trdeg (k := k), ← basis.cardinalMk_eq_trdeg]
    simp
  · have ind := basis.1.comp e e.injective
    have eq : (fun i ↦ x (a i)) = Subtype.val ∘ e := funext ha
    rwa [← eq] at ind

private theorem free_le_dimension {k : Type*} [Field k] {n r B : ℕ} {I : Ideal (Poly k n)} [I.IsPrime]
    (dim : ringKrullDim (Poly k n ⧸ I) = r) (m : MonomialOrder (Fin n))
    (T : Finset (Fin n → Fin (B+1))) (test : ∀ a, a ∈ m.standardMonomials I ↔ capExponent B a ∈ T)
    (c : Fin n → Fin (B+1)) (hc : c ∈ T) : Fintype.card (FreeExponent c) ≤ r := by
  have ind := patternCoordinates_independent I m T test hc
  have bound := Cardinal.toNat_le_toNat ind.lift_cardinalMk_le_trdeg
    (Cardinal.lift_lt_aleph0.mpr trdeg_lt_aleph0_of_finiteType)
  rw [finiteType_dimension_eq_trdeg (k := k)] at dim
  have eq : (Algebra.trdeg k (Poly k n ⧸ I)).toNat = r := by exact_mod_cast dim
  simpa [eq] using bound

/-- Independent degree-one coordinates inject the full homogeneous piece
of their polynomial ring into the piece used in the Hilbert function. -/
theorem hilbertFunction_ge_independent {k : Type*} [Field k] {n r : ℕ} (I : Ideal (Poly k n))
    (a : Fin r → Fin n) (hi : AlgebraicIndependent k (fun i ↦ Ideal.Quotient.mkₐ k I (X (a i))))
    (t : ℕ) : r.multichoose t ≤ hilbertFunction I t := by
  let L := (Ideal.Quotient.mkₐ k I).comp (rename a)
  let U := homogeneousSubmodule (Fin r) k t
  let V := (homogeneousSubmodule (Fin n) k t).map (Ideal.Quotient.mkₐ k I).toLinearMap
  have linj : Function.Injective L := by
    have h : L = aeval (fun i ↦ Ideal.Quotient.mkₐ k I (X (a i))) := by ext i; simp [L]
    rwa [h]
  let f : U →ₗ[k] V := (L.toLinearMap.comp U.subtype).codRestrict V fun p ↦
    ⟨rename a p.val, IsHomogeneous.rename_isHomogeneous (f := a) p.property, rfl⟩
  have inj : Function.Injective f := fun x y he ↦ Subtype.ext (linj (congrArg Subtype.val he))
  simpa [U, V, hilbertFunction] using LinearMap.finrank_le_finrank_of_injective inj

/-- In this project's conventions the affine cone over an integral
projective d-fold has Krull dimension d+1. No geometric integrality or
assumption on the characteristic is needed. -/
theorem coneDimension_of_dimDegree {k : Type*} [Field k] {n d δ : ℕ}
    (I : Ideal (Poly k n)) (hI : IsProjectiveIdeal I) (degree : DimDegree I d δ) :
    ringKrullDim (Poly k n ⧸ I) = ↑(d+1) := by
  classical
  let : I.IsPrime := hI.2.1
  obtain ⟨r,a,dim,ind⟩ := independent_projective_coordinates I
  obtain ⟨P,hP,hd,_,t₀,ht₀⟩ := degree
  let m := MonomialOrder.degLex (σ := Fin n)
  obtain ⟨B,T,test⟩ := standardMonomial_patterns m I
  have poly : P = ∑ c ∈ T, patternPolynomial c := by
    apply hilbertPolynomial_unique (T := max t₀ (n*B+1))
    intro t ht
    rw [ht₀ t ((le_max_left ..).trans ht), hilbertPolynomial_of_patterns I
      (gradedIdeal_of_components hI.1) m T test t (by omega)]
  have bound := free_le_dimension dim m T test
  cases r with
  | zero =>
    apply False.elim (hP ?_)
    rw [poly]
    exact Finset.sum_eq_zero fun c hc ↦ by simp [patternPolynomial, Nat.eq_zero_of_le_zero (bound c hc)]
  | succ s =>
    have upper : d ≤ s := by
      rw [← hd,poly]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun c hc ↦ ?_
      have h := bound c hc
      cases eq : Fintype.card (FreeExponent c) with
      | zero => simp [patternPolynomial, eq]
      | succ j =>
        simp only [patternPolynomial, eq, Polynomial.natDegree_preHilbertPoly]
        omega
    have lower : s ≤ d := by
      have h := natDegree_le_of_le_eventually (P := Polynomial.preHilbertPoly ℚ s 0)
        (Q := P) (T := t₀) (by rw [Polynomial.leadingCoeff_preHilbertPoly]; positivity) (by
          intro t ht
          rw [ht₀ t ht, Polynomial.preHilbertPoly_eq_choose_add_sub _ _ (by omega), Nat.sub_zero]
          have le := hilbertFunction_ge_independent I a ind t
          rw [Nat.multichoose_eq, show s+1+t-1 = t+s by omega, Nat.choose_symm_add] at le
          exact_mod_cast le)
      simpa [hd, Polynomial.natDegree_preHilbertPoly] using h
    exact (upper.antisymm lower) ▸ dim

end DimensionGrowth
