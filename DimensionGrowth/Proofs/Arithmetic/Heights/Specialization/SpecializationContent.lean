/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Integral interpolation and the product of the contents at distinct
integer specializations. The product estimate holds at once at all
prime ideals and allows an arbitrary subset of the evaluation nodes. -/

@[expose] public noncomputable section
open Matrix
namespace DimensionGrowth

universe u

/-- If any more than d nodes recover I additively and J belongs to
every node ideal, their product contains the indicated mixed power.
Only d copies of J are needed, independently of the number of nodes. -/
theorem specialization_ideal_product {R α : Type*} [CommSemiring R] (s : Finset α) (d : ℕ)
    (I J : Ideal R) (L : α → Ideal R) (hd : d ≤ s.card)
    (common : ∀ i ∈ s, J ≤ L i)
    (recover : ∀ t ⊆ s, d < t.card → I ≤ ∑ i ∈ t, L i) :
    J ^ d * I ^ (s.card-d) ≤ ∏ i ∈ s, L i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases hd.eq_or_lt with eq | lt
    · rw [← eq,Nat.sub_self,pow_zero,mul_one,eq,← Finset.prod_const]
      exact Finset.prod_le_prod common
    · let q := s.card-d-1
      have sub (i) (hi : i ∈ s) : J^d * I^q ≤ ∏ j ∈ s.erase i, L j := by
        have hc := Finset.card_erase_of_mem hi
        have hq : q = (s.erase i).card - d := by dsimp [q]; omega
        rw [hq]
        exact ih _ (Finset.erase_ssubset hi) (by omega)
          (fun j hj ↦ common j (Finset.mem_of_mem_erase hj))
          (fun t ht ↦ recover t (ht.trans (Finset.erase_subset _ _)))
      calc
        _ = (J^d * I^q)*I := by rw [show s.card-d = q+1 by dsimp [q]; omega,pow_succ,mul_assoc]
        _ ≤ (J^d * I^q)*(∑ i ∈ s, L i) := Ideal.mul_mono_right (recover s (by rfl) lt)
        _ = ∑ i ∈ s, (J^d * I^q)*L i := Finset.mul_sum ..
        _ ≤ ∏ i ∈ s, L i := by
          rw [Ideal.sum_eq_sup]
          exact Finset.sup_le fun i hi ↦ (Ideal.mul_mono_left (sub i hi)).trans_eq (Finset.prod_erase_mul _ _ hi)

/-- The determinant and all interpolation numerators are integers
independent of the polynomial and of the coefficient ring. -/
theorem integerNodes_interpolate {d : ℕ} (t : Fin (d+1) → ℤ) (distinct : Function.Injective t) :
    ∃ (D : ℤ) (A : Matrix (Fin (d+1)) (Fin (d+1)) ℤ), D ≠ 0 ∧
      ∀ (R : Type u) [CommRing R] (p : Polynomial R), p.natDegree ≤ d → ∀ j : Fin (d+1),
        (D : R) * p.coeff j = ∑ i, (A j i : R) * p.eval (t i : R) := by
  let V := Matrix.vandermonde t
  refine ⟨V.det,V.adjugate,Matrix.det_vandermonde_ne_zero_iff.mpr distinct,?_⟩
  intro R _ p hd j
  let ι := Int.castRingHom R
  let W := V.map ι
  let x (i : Fin (d+1)) := p.coeff i
  have values (i : Fin (d+1)) : (W *ᵥ x) i = p.eval (t i : R) := by
    rw [Polynomial.eval_eq_sum_range' (n := d+1) (by omega),← Fin.sum_univ_eq_sum_range]
    change (∑ l, W i l * x l) = _
    apply Finset.sum_congr rfl
    intro l _
    change ι (t i ^ l.val) * p.coeff l = _
    rw [map_pow,mul_comm]
    rfl
  have id : W.adjugate *ᵥ (W *ᵥ x) = W.det • x := by
    rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
  have mapD : ι V.det = W.det := ι.map_det _
  have mapA : V.adjugate.map ι = W.adjugate := ι.map_adjugate _
  have h := congrFun id.symm j
  change W.det * p.coeff j = ∑ i, W.adjugate j i * (W *ᵥ x) i at h
  rw [← mapD,← mapA] at h
  simpa only [values,Matrix.map_apply,ι,Int.coe_castRingHom] using h

theorem specialization_subset_nodes {α : Type*} (s : Finset α) (n : ℕ) (h : n ≤ s.card) :
    ∃ f : Fin n → α, Function.Injective f ∧ ∀ i, f i ∈ s := by
  classical
  obtain ⟨u,us,card⟩ := Finset.exists_subset_card_eq h
  let e := Fintype.equivFinOfCardEq (by simpa using card : Fintype.card u = n)
  exact ⟨fun i ↦ (e.symm i).val,Subtype.val_injective.comp e.symm.injective,fun i ↦ us (e.symm i).property⟩

/-- A single nonzero integer clears the interpolation denominators
for every sufficiently large subset of a fixed finite list. -/
theorem integerNodes_content (T : Finset ℤ) (d : ℕ) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ (s : Finset ℤ), s ⊆ T → d < s.card →
      ∀ (R : Type u) [CommRing R] (I : Ideal R) (p : Polynomial R), p.natDegree ≤ d →
        (∀ t ∈ s, p.eval (t:R) ∈ I) → ∀ j : Fin (d+1), (D:R)*p.coeff j ∈ I := by
  classical
  let U := T.powerset.filter (fun s ↦ d < s.card)
  have each (s : U) : ∃ D : ℤ, D ≠ 0 ∧ ∀ (R : Type u) [CommRing R] (I : Ideal R)
      (p : Polynomial R), p.natDegree ≤ d → (∀ t ∈ s.val, p.eval (t:R) ∈ I) →
        ∀ j : Fin (d+1), (D:R)*p.coeff j ∈ I := by
    obtain ⟨f,inj,mem⟩ := specialization_subset_nodes s.val (d+1) (Finset.mem_filter.mp s.property).2
    obtain ⟨D,A,nD,id⟩ := integerNodes_interpolate f inj
    refine ⟨D,nD,?_⟩
    intro R _ I p hd van j
    rw [id R p hd j]
    exact I.sum_mem fun i _ ↦ I.mul_mem_left _ (van _ (mem i))
  choose den nz bound using each
  refine ⟨∏ s, den s,Finset.prod_ne_zero_iff.mpr (fun i _ ↦ nz i),?_⟩
  intro s sub card R _ I p hd van j
  let i : U := ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,card⟩⟩
  obtain ⟨e,eq⟩ := Finset.dvd_prod_of_mem den (Finset.mem_univ i)
  rw [eq,Int.cast_mul,mul_comm (den i : R),mul_assoc]
  exact I.mul_mem_left _ (bound i R I p hd van j)

def polynomialTupleContent {R α : Type*} [CommRing R] (g : α → Polynomial R) (d : ℕ) : Ideal R :=
  Ideal.span (Set.range (fun z : α × Fin (d+1) ↦ (g z.1).coeff z.2))

def polynomialValueContent {R α : Type*} [CommRing R] (g : α → Polynomial R) (t : ℤ) : Ideal R :=
  Ideal.span (Set.range (fun i ↦ (g i).eval (t:R)))

/-- Over the original ring the common Bézout constant occurs only to
the d-th power in the estimate for the product of all contents. -/
theorem integralSpecializations_content_product (T : Finset ℤ) (d : ℕ) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ (R : Type u) [CommRing R] (m : ℕ) (g u : Fin m → Polynomial R) (r : R),
      (∀ i, (g i).natDegree ≤ d) → (∑ i, u i * g i) = Polynomial.C r →
      ∀ s ⊆ T, d ≤ s.card →
        (Ideal.span {r})^d * (Ideal.span {(D:R)} * polynomialTupleContent g d)^(s.card-d) ≤
          ∏ t ∈ s, polynomialValueContent g t := by
  obtain ⟨D,nD,interpolate⟩ := integerNodes_content.{u} T d
  refine ⟨D,nD,?_⟩
  intro R _ m g u r deg identity s subset size
  apply specialization_ideal_product s d _ _ _ size
  · intro t _
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have h := congrArg (Polynomial.evalRingHom (t:R)) identity
    change (Polynomial.evalRingHom (t:R)) (∑ i, u i * g i) = _ at h
    rw [map_sum] at h
    simp only [Polynomial.coe_evalRingHom,Polynomial.eval_C] at h
    rw [← h]
    exact (polynomialValueContent g t).sum_mem fun j _ ↦ by
      rw [Polynomial.eval_mul]
      exact (polynomialValueContent g t).mul_mem_left _ (Ideal.subset_span (Set.mem_range_self j))
  · intro t sub ht
    rw [polynomialTupleContent,Ideal.span_mul_span,Ideal.span_le]
    rintro _ ⟨_,hx,_,⟨⟨i,j⟩,rfl⟩,rfl⟩
    obtain rfl := Set.mem_singleton_iff.mp hx
    apply interpolate t (sub.trans subset) ht R _ (g i) (deg i) _ j
    intro n hn
    rw [Ideal.sum_eq_sup]
    exact (Finset.le_sup (f := polynomialValueContent g) hn) (Ideal.subset_span (Set.mem_range_self i))

end DimensionGrowth
