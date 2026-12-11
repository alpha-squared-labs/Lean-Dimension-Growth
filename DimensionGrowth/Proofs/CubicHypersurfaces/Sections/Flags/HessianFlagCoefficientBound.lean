/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ConicChowGrid
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.NumberTheory.Height.MvPolynomial

/-! Joint projective height of the coefficients of all order-s Hessian minors.
The coefficient indices chosen after specializing the cubic may repeat and
may include monomials absent from every minor. -/

public noncomputable section
open MvPolynomial Matrix
open scoped BigOperators
namespace DimensionGrowth

private abbrev MinorIndex (n s : ℕ) := (Fin s → Fin n) × (Fin s → Fin n)

private def minorPolynomial {R : Type*} [CommRing R] {n s : ℕ} (F : Poly R n)
    (t : MinorIndex n s) : Poly R n :=
  (Matrix.of (fun i j ↦ pderiv (t.1 i) (pderiv (t.2 j) F))).det

private theorem map_minorPolynomial {R S : Type*} [CommRing R] [CommRing S] {n s : ℕ}
    (φ : R →+* S) (F : Poly R n) (t : MinorIndex n s) :
    MvPolynomial.map φ (minorPolynomial F t) = minorPolynomial (MvPolynomial.map φ F) t := by
  unfold minorPolynomial
  rw [(MvPolynomial.map φ).map_det]
  congr 1
  ext i j : 1
  change (MvPolynomial.map φ) _ = pderiv _ (pderiv _ _)
  rw [pderiv_map, pderiv_map]
  rfl

private theorem minorPolynomial_smul {K : Type} [Field K] {n s : ℕ}
    (a : K) (F : Poly K n) (t : MinorIndex n s) :
    minorPolynomial (a • F) t = a^s • minorPolynomial F t := by
  let M := Matrix.of (fun i j ↦ pderiv (t.1 i) (pderiv (t.2 j) F))
  have scale : Matrix.of (fun i j ↦ pderiv (t.1 i) (pderiv (t.2 j) (a • F))) = a • M := by
    ext i j : 1
    simp [M, Matrix.smul_apply]
  simp only [minorPolynomial, scale, Matrix.det_smul_of_tower, Fintype.card_fin, M]

private theorem homogeneous_of_scaling {K ι : Type} [Field K] [Infinite K]
    (P : MvPolynomial ι K) (s : ℕ) (scale : ∀ (a : K) (v : ι → K),
      eval (a • v) P = a^s * eval v P) : P.IsHomogeneous s := by
  classical
  let T := insert s (Finset.range (P.totalDegree+1))
  have expansion : ∑ d ∈ T, homogeneousComponent d P = P := by
    by_cases hs : s ∈ Finset.range (P.totalDegree+1)
    · simpa only [T, Finset.insert_eq_of_mem hs] using sum_homogeneousComponent P
    · have high : P.totalDegree < s := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hs
      rw [show T = _ from rfl, Finset.sum_insert hs, homogeneousComponent_eq_zero s P high,
        zero_add, sum_homogeneousComponent]
  suffices h : homogeneousComponent s P = P from h ▸ homogeneousComponent_mem s P
  apply MvPolynomial.funext
  intro v
  have identity : (∑ d ∈ T, Polynomial.monomial d (eval v (homogeneousComponent d P))) =
      Polynomial.monomial s (eval v P) := by
    apply Polynomial.funext
    intro a
    simp only [Polynomial.eval_finsetSum,Polynomial.eval_monomial]
    calc
      _ = ∑ d ∈ T, eval (a • v) (homogeneousComponent d P) := Finset.sum_congr rfl (fun d _ ↦
        (mul_comm ..).trans ((homogeneousComponent_mem d P).eval_smul a v).symm)
      _ = eval (a • v) P := by rw [← map_sum, expansion]
      _ = _ := (scale a v).trans (mul_comm ..)
  have h := congrArg (fun q : Polynomial K ↦ q.coeff s) identity
  simpa [Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply,T] using h

/-- All coefficient functionals use one constant fixed by the field, the
original coordinate dimension, and the order of the Hessian minors.
The two row and column maps can select repeated coordinates. -/
theorem hessianFlag_coefficients_height (K : Type) [Field K] [NumberField K] (n s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Poly K n, F.IsHomogeneous 3 →
      ∀ (u : Type) [Fintype u] (indices : u → Fin n →₀ ℕ),
        Height.mulHeight (fun t : ((Fin s → Fin n) × (Fin s → Fin n)) × u ↦
          ((Matrix.of (fun i j ↦ pderiv (t.1.1 i) (pderiv (t.1.2 j) F))).det).coeff (indices t.2)) ≤
          C * (coeffHeight F)^s := by
  classical
  let D : Finset (Fin n →₀ ℕ) := (Finsupp.finite_of_degree_le 3).toFinset
  let U : Poly (MvPolynomial D K) n := ∑ d : D, monomial d.val (X d)
  let specialized (v : D → K) : Poly K n := ∑ d : D, monomial d.val (v d)
  have spec (v : D → K) : MvPolynomial.map (eval v) U = specialized v := by
    simp [U,specialized,MvPolynomial.map_monomial]
  have scalar (a : K) (v : D → K) : specialized (a • v) = a • specialized v := by
    simp only [specialized, Finset.smul_sum, smul_monomial, Pi.smul_apply]
  have value (t : MinorIndex n s) (d : Fin n →₀ ℕ) (v : D → K) :
      eval v ((minorPolynomial U t).coeff d) = (minorPolynomial (specialized v) t).coeff d := by
    rw [← MvPolynomial.coeff_map, map_minorPolynomial, spec]
  have graded (t : MinorIndex n s) (d : Fin n →₀ ℕ) :
      ((minorPolynomial U t).coeff d).IsHomogeneous s := by
    apply homogeneous_of_scaling
    intro a v
    rw [value, value, scalar, minorPolynomial_smul]
    simp
  let S := Finset.univ.biUnion fun t : MinorIndex n s ↦ (minorPolynomial U t).support
  let P (i : MinorIndex n s × Option S) : MvPolynomial D K :=
    i.2.elim 0 fun d ↦ (minorPolynomial U i.1).coeff d.val
  have hom (i : MinorIndex n s × Option S) : (P i).IsHomogeneous s := by
    rcases i with ⟨t, _ | d⟩
    · exact isHomogeneous_zero ..
    · exact graded t d.val
  obtain ⟨C, hC, bound⟩ := Height.mulHeight_eval_le' hom
  refine ⟨C,hC,?_⟩
  intro F cubic u _ indices
  let v (d : D) := F.coeff d.val
  have supported : F.support ⊆ D := by
    intro d hd
    simpa only [D, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.degree_eq_sum,
      Finsupp.sum_fintype d (fun _ a ↦ a) (fun _ ↦ rfl)] using (le_totalDegree hd).trans cubic.totalDegree_le
  have recover : specialized v = F := by
    rw [show specialized v = ∑ d ∈ D, monomial d (F.coeff d) from
      Finset.sum_coe_sort D (fun d ↦ monomial d (F.coeff d))]
    exact ((F.as_sum).trans (Finset.sum_subset supported (fun d _ out ↦ by simp [notMem_support_iff.mp out]))).symm
  have ht : Height.mulHeight v = coeffHeight F := (Finsupp.mulHeight_eq_of_support_subset F.coeff D supported).symm
  let select (j : u) : Option S := if h : indices j ∈ S then some ⟨indices j,h⟩ else none
  let key (a : MinorIndex n s × u) := (a.1, select a.2)
  have agree (a : MinorIndex n s × u) :
      eval v (P (key a)) = (minorPolynomial F a.1).coeff (indices a.2) := by
    by_cases h : indices a.2 ∈ S
    · simp only [key,select,dite_eq_left h,P,Option.elim_some,value,recover]
    · have absent : indices a.2 ∉ (minorPolynomial U a.1).support := fun mem ↦
        h (Finset.mem_biUnion.mpr ⟨a.1, Finset.mem_univ _, mem⟩)
      rw [← recover, ← value, notMem_support_iff.mp absent]
      simp only [P,key,select,dite_eq_right h,Option.elim_none]
  change Height.mulHeight (fun t : MinorIndex n s × u ↦ (minorPolynomial F t.1).coeff (indices t.2)) ≤ _
  rw [← funext agree, ← ht]
  exact (Height.mulHeight_comp_le key (fun i ↦ eval v (P i))).trans (bound v)

end DimensionGrowth
