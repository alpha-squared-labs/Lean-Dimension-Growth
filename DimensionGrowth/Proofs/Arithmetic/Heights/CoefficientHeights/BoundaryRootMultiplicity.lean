/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Multiset.Fintype
import Mathlib.Algebra.Polynomial.BigOperators

/-! Factor the affine boundary polynomial over the ground field. The
linear part counts roots with multiplicity before factoring the residual
polynomial, including when that residual polynomial is a unit. -/

public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth

private theorem enumerateMultiset {k : Type*} (s : Multiset k) :
    ∃ t : Fin s.card → k, Finset.univ.val.map t = s := by
  classical
  let iso : Fin s.card ≃ s := Fintype.equivOfCardEq (by simp)
  refine ⟨(fun i : s ↦ (i:k)) ∘ iso,?_⟩
  rw [← Multiset.map_map,Multiset.map_univ_val_equiv,Multiset.map_univ_coe]

theorem boundaryPolynomial_factors {K : Type} [Field K] (p : K[X]) (np : p ≠ 0) :
    ∃ (α : Fin p.roots.card → K) (n : ℕ) (f : Fin n → K[X]) (a : K),
      a ≠ 0 ∧ (∀ i, p.IsRoot (α i)) ∧ (∀ i, Irreducible (f i) ∧ 2 ≤ (f i).natDegree ∧ f i ∣ p) ∧
      p.roots.card + ∑ i, (f i).natDegree = p.natDegree ∧
      p = C a * ((∏ i, (X-C (α i))) * ∏ i, f i) := by
  classical
  obtain ⟨q,pq,pdeg,noRoots⟩ := exists_prod_multiset_X_sub_C_mul p
  have nq : q ≠ 0 := fun z ↦ np (by simpa [z] using pq.symm)
  obtain ⟨α,enumRoots⟩ := enumerateMultiset p.roots
  have linear : (∏ i, (X-C (α i))) = (p.roots.map (fun x ↦ X-C x)).prod := by
    change (Finset.univ.val.map (fun i ↦ (X-C (α i) : K[X]))).prod = _
    have mapped := congrArg (fun s : Multiset K ↦ (s.map fun x ↦ (X-C x : K[X])).prod) enumRoots
    simpa only [Multiset.map_map,Function.comp_def] using mapped
  obtain ⟨s,irrs,u,unitEq⟩ := WfDvdMonoid.exists_factors q nq
  obtain ⟨a,unit,coeUnit⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨f,enum⟩ := enumerateMultiset s
  have product : ∏ i, f i = s.prod := congrArg Multiset.prod enum
  have residual : C a * (∏ i, f i) = q := by rw [product,coeUnit,mul_comm,unitEq]
  have mem (i) : f i ∈ s := enum ▸ Multiset.mem_map_of_mem f (Finset.mem_univ_val i)
  have irr (i) := irrs (f i) (mem i)
  have divides (i) : f i ∣ q := residual ▸ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f (Finset.mem_univ i)) _
  refine ⟨α,s.card,f,a,unit.ne_zero,fun i ↦ isRoot_of_mem_roots (enumRoots ▸
    Multiset.mem_map_of_mem α (Finset.mem_univ_val i)),fun i ↦ ?_,?_,?_⟩
  · have notOne : (f i).natDegree ≠ 1 := by
      intro one
      obtain ⟨x,root⟩ := exists_root_of_natDegree_eq_one one
      have inq := (mem_roots nq).mpr (dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr root).trans (divides i)))
      simp [noRoots] at inq
    exact ⟨irr i,by have := (irr i).natDegree_pos; omega,(divides i).trans (pq ▸ dvd_mul_left ..)⟩
  · rw [← residual,natDegree_C_mul unit.ne_zero,natDegree_prod _ _ (fun i _ ↦ (irr i).ne_zero)] at pdeg
    exact pdeg
  · refine pq.symm.trans ?_
    rw [← residual,linear]
    ring

end DimensionGrowth
