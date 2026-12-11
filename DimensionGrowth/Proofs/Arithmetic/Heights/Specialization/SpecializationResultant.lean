/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.BigOperators

/-! A bounded integral combination separates all roots of one
polynomial. The resulting integral Bézout constant has a uniform
archimedean bound independent of the number of specialization nodes. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem rootSeparatingCombination {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {m d : ℕ} (g : Fin m → Polynomial k) (i : Fin m) (nz : g i ≠ 0)
    (deg : (g i).natDegree ≤ d) (free : ∀ t : k, ∃ j, (g j).eval t ≠ 0) :
    ∃ u : Fin m → Fin (d+1), IsCoprime (g i) (∑ j, Polynomial.C ((u j).val : k) * g j) := by
  classical
  let roots := (g i).roots.toFinset
  let L (t : k) : Poly k m := linForm (fun j ↦ (g j).eval t)
  have atL (t : k) (x : Vec k m) : eval x (L t) = ∑ j, (g j).eval t * x j := by simp [L,linForm]
  have nL (t : k) : L t ≠ 0 := by
    obtain ⟨j,hj⟩ := free t
    intro zero
    have h := atL t (Pi.single j 1)
    exact hj (by simpa [zero,Pi.single_apply,mul_ite] using h.symm)
  have dL (t : k) : (L t).totalDegree ≤ 1 :=
    (show (L t).IsHomogeneous 1 from (homogeneousSubmodule _ _ 1).sum_mem
      fun j _ ↦ (isHomogeneous_X k j).C_mul _).totalDegree_le
  have size : roots.card ≤ d := ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans deg
  let P := ∏ t ∈ roots, L t
  have dP : P.totalDegree ≤ d := (totalDegree_finsetProd ..).trans
    ((Finset.sum_le_sum fun t _ ↦ dL t).trans (by simpa using size))
  obtain ⟨u,hu⟩ := boundedPolynomialValue P (Finset.prod_ne_zero_iff.mpr fun t _ ↦ nL t) dP
  refine ⟨u,(Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k (g i) _).mpr fun t ↦ ?_⟩
  by_cases h : (g i).eval t = 0
  · right
    have ht : t ∈ roots := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr h)
    have hit : eval (fun j ↦ ((u j).val : k)) (L t) ≠ 0 := by
      intro bad
      exact hu ((map_prod _ _ _).trans (Finset.prod_eq_zero ht bad))
    rw [atL] at hit
    simpa [map_sum,map_mul,Polynomial.aeval_def,mul_comm] using hit
  · exact Or.inl (by simpa [Polynomial.aeval_def] using h)

/-- The archimedean determinant bound also applies when specialization lowers a degree. -/
theorem paddedResultant_abs_bound {R : Type*} [CommRing R] [Nontrivial R]
    (f g : Polynomial R) (m l : ℕ) {d : ℕ} (hf : m ≤ d) (hg : l ≤ d)
    (v : AbsoluteValue R ℝ) {W : ℝ} (one : 1 ≤ W)
    (cf : ∀ j, v (f.coeff j) ≤ W) (cg : ∀ j, v (g.coeff j) ≤ W) :
    v (f.resultant g m l) ≤ ((2*d+1).factorial : ℝ) * W^(2*d+1) := by
  let n := m + l
  have entry (i j : Fin n) : v (f.sylvester g m l i j) ≤ W := by
    cases j using Fin.addCases with
    | left j => simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left]; split <;> simp [cg,zero_le_one.trans one]
    | right j => simp only [Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right]; split <;> simp [cf,zero_le_one.trans one]
  have h := Matrix.det_le entry
  simp only [Fintype.card_fin,nsmul_eq_mul] at h
  have hn : n ≤ 2*d+1 := by dsimp [n]; omega
  exact h.trans (mul_le_mul (by exact_mod_cast Nat.factorial_le hn) (pow_le_pow_right₀ one hn)
    (pow_nonneg (zero_le_one.trans one) _) (by positivity))

/-- The integral Bézout identity before taking any evaluations. The
exponent in the bound depends only on the degree. -/
theorem boundedIntegralResultant {R k : Type} [CommRing R] [IsDomain R]
    [Field k] [IsAlgClosed k] [CharZero k] (ι : R →+* k) (inj : Function.Injective ι)
    {m d : ℕ} (g : Fin m → Polynomial R) (deg : ∀ i, (g i).natDegree ≤ d)
    (free : ∀ t : k, ∃ j, ((g j).map ι).eval t ≠ 0) :
    ∃ r : R, r ≠ 0 ∧ (∃ u : Fin m → Polynomial R, ∑ i, u i * g i = Polynomial.C r) ∧
      ∀ (v : AbsoluteValue R ℝ) (H : ℝ), 1 ≤ H → (∀ i j, v ((g i).coeff j) ≤ H) →
        v r ≤ ((2*d+1).factorial : ℝ) * (((m:ℝ)*(d+1)+1)*H)^(2*d+1) := by
  classical
  obtain ⟨i,hi⟩ := free 0
  let p := g i
  have nz : p ≠ 0 := by intro h; exact hi (by change (p.map ι).eval 0 = 0; rw [h]; simp)
  have scale (H : ℝ) (hH : 1 ≤ H) : H ≤ (((m:ℝ)*(d+1)+1)*H) := by
    nlinarith [mul_nonneg (show 0 ≤ (m:ℝ)*(d+1) by positivity) (zero_le_one.trans hH)]
  by_cases constant : p.natDegree = 0
  · have eq := Polynomial.eq_C_of_natDegree_eq_zero constant
    have nr : p.coeff 0 ≠ 0 := fun z ↦ nz (eq.trans (z ▸ Polynomial.C_0))
    refine ⟨p.coeff 0,nr,⟨Pi.single i 1,?_⟩,?_⟩
    · simpa [Pi.single_apply,ite_mul,p] using eq
    · intro v H hH box
      let W := (((m:ℝ)*(d+1)+1)*H)
      have hW : 1 ≤ W := hH.trans (scale H hH)
      calc
        _ ≤ H := box i 0
        _ ≤ W := scale H hH
        _ = W^1 := (pow_one _).symm
        _ ≤ W^(2*d+1) := pow_le_pow_right₀ hW (by omega)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.factorial_pos (2*d+1))
  let G (j : Fin m) := (g j).map ι
  obtain ⟨u,cp⟩ := rootSeparatingCombination G i (Polynomial.map_ne_zero_iff inj |>.mpr nz)
    ((Polynomial.natDegree_map_le ..).trans (deg i)) free
  let q := ∑ j, Polynomial.C ((u j).val : R) * g j
  have eqMap : q.map ι = ∑ j, Polynomial.C ((u j).val : k) * G j := by
    simp [q,G,Polynomial.map_sum]
  have dq : q.natDegree ≤ d := Polynomial.natDegree_sum_le_of_forall_le _ _
    fun j _ ↦ (Polynomial.natDegree_C_mul_le ..).trans (deg j)
  have nr : p.resultant q ≠ 0 := by
    intro zero
    have eq := Polynomial.resultant_map_map p q p.natDegree q.natDegree ι
    rw [zero,map_zero,← Polynomial.natDegree_map_eq_of_injective inj (p := p),
      ← Polynomial.natDegree_map_eq_of_injective inj (p := q)] at eq
    exact (Polynomial.resultant_eq_zero_iff.mp eq).2 (eqMap.symm ▸ cp)
  obtain ⟨a,b,_,_,id⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant p q le_rfl le_rfl (Or.inl constant)
  refine ⟨p.resultant q,nr,⟨fun j ↦ (if j = i then a else 0) + b * Polynomial.C ((u j).val : R),?_⟩,?_⟩
  · calc
      _ = a * p + b * q := by simp [p,q,ite_mul,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
      _ = _ := by rwa [mul_comm a p,mul_comm b q]
  · intro v H one cf
    have zeroH := zero_le_one.trans one
    apply paddedResultant_abs_bound p q _ _ (deg i) dq v (one.trans (scale H one)) (fun j ↦ (cf i j).trans (scale H one))
    intro l
    change v ((∑ j, Polynomial.C ((u j).val : R) * g j).coeff l) ≤ _
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul]
    refine (v.sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin m, ((d:ℝ)+1)*H := Finset.sum_le_sum fun j _ ↦ by
        rw [map_mul]
        exact mul_le_mul ((v.apply_nat_le_self _).trans (by exact_mod_cast (u j).isLt.le)) (cf j l)
          (apply_nonneg ..) (by positivity)
      _ ≤ _ := by simp; nlinarith

end DimensionGrowth
