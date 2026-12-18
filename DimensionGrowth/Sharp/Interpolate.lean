/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.DegreeFunction
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m d e r : ℕ} {f g : Vec k n → k}

variable [Infinite k]

theorem polyFunctional (P : Vec k n → Poly k m) (cap : ∀ z, (P z).totalDegree ≤ e)
    (val : ∀ y, Deg d (fun z ↦ eval y (P z))) (l : Dual k (Poly k m)) :
    Deg d (fun z ↦ l (P z)) := by
  let S := restrictTotalDegree (Fin m) k e
  let q (z) : S := ⟨P z,(mem_restrictTotalDegree ..).mpr (cap z)⟩
  let a (w : Vec k m) := (aeval w : Poly k m →ₐ[k] k).toLinearMap.comp S.subtype
  have sep (v : S) (h : ∀ i, a i v = 0) : v = 0 := by
    apply Subtype.ext
    apply MvPolynomial.funext
    intro y
    change eval y v.val = eval y 0
    rw [map_zero,←aeval_eq_eval]
    exact h y
  have h (w) : Deg d (fun z ↦ a w (q z)) := by
    change Deg d (fun z ↦ aeval w (P z))
    simpa only [aeval_eq_eval] using val w
  exact fromSamples a sep q h (l.comp S.subtype)

theorem univariateCoeff (P : Vec k n → Polynomial k) (cap : ∀ z, (P z).natDegree ≤ e)
    (val : ∀ t, Deg d (fun z ↦ (P z).eval t)) (i : ℕ) :
    Deg d (fun z ↦ (P z).coeff i) := by
  let S := Polynomial.degreeLT k (e+1)
  let q (z) : S := ⟨P z,Polynomial.mem_degreeLT.mpr
    (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (cap z))))⟩
  let a (w : k) := (Polynomial.aeval w : Polynomial k →ₐ[k] k).toLinearMap.comp S.subtype
  have sep (v : S) (h : ∀ i, a i v = 0) : v = 0 := by
    apply Subtype.ext
    apply Polynomial.funext
    intro y
    change Polynomial.eval y v.val = Polynomial.eval y 0
    rw [Polynomial.eval_zero]
    exact h y
  have h (w) : Deg d (fun z ↦ a w (q z)) := by
    change Deg d (fun z ↦ Polynomial.aeval w (P z))
    exact val w
  exact fromSamples a sep q h ((Polynomial.lcoeff k i).comp S.subtype)

theorem parametricPolynomial (P : Vec k n → Poly k m) (cap : ∀ z, (P z).totalDegree ≤ e)
    (val : ∀ y, Deg d (fun z ↦ eval y (P z))) :
    ∃ U : Poly (Poly k n) m, U.totalDegree ≤ e ∧ (∀ i, (U.coeff i).totalDegree ≤ d) ∧
      ∀ z, MvPolynomial.map (eval z) U = P z := by
  have co (i : Fin m →₀ ℕ) : Deg d (fun z ↦ (P z).coeff i) :=
    polyFunctional P cap val (MvPolynomial.lcoeff _ i)
  choose A b eq using co
  have fin : Set.Finite {f : Fin m →₀ ℕ | ∀ a, f a ≤ e} :=
    (Set.Finite.pi' fun _ ↦ Set.finite_le_nat _).preimage DFunLike.coe_injective.injOn
  let U := ∑ i ∈ fin.toFinset, monomial i (A i)
  have coeff (i) : U.coeff i = A i := by
    have use : i ∉ fin.toFinset → A i = 0 := by
      intro miss
      apply MvPolynomial.funext
      intro z
      rw [eq,map_zero]
      by_contra ne
      apply miss
      exact fin.mem_toFinset.mpr ((mem_restrictDegree ..).mp
        (restrictTotalDegree_le_restrictDegree _ _ _ ((mem_restrictTotalDegree ..).mpr (cap z))) i
        (MvPolynomial.mem_support_iff.mpr ne))
    simp [U,coeff_sum,coeff_monomial]
    intro j hj
    exact (use (fun h ↦ (not_le.mpr hj) (fin.mem_toFinset.mp h j))).symm
  refine ⟨U,?_,fun i ↦ by rw [coeff];exact b i,?_⟩
  · apply Finset.sup_le
    intro i hi
    rw [MvPolynomial.mem_support_iff,coeff] at hi
    obtain ⟨z,hz⟩ : ∃ z, (P z).coeff i ≠ 0 := by
      by_contra! h
      exact hi (MvPolynomial.funext fun z ↦ by simp only [eq,h,map_zero])
    exact (le_totalDegree (MvPolynomial.mem_support_iff.mpr hz)).trans (cap z)
  intro z
  ext i
  rw [coeff_map,coeff,eq]

end DimensionGrowth.SharpTest

