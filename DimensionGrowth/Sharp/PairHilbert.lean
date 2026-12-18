/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDegree
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.MvPolynomial.Finrank

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.ComponentDegrees
import Mathlib.Tactic

/-! Exact endpoint. Adapted from ComponentDegrees. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpShift

private abbrev gradedPiece {k : Type*} [Field k] {n : ℕ} (I : Ideal (Poly k n)) (t : ℕ) :=
  (homogeneousSubmodule (Fin n) k t).map (Ideal.Quotient.mkₐ k I).toLinearMap

private theorem homogeneous_representatives {k : Type*} [Field k] {n : ℕ}
    (I : Ideal (Poly k n)) (t : ℕ) :
    ∃ s : gradedPiece I t →ₗ[k] homogeneousSubmodule (Fin n) k t,
      ∀ x, Ideal.Quotient.mkₐ k I (s x).val = x.val := by
  let H := homogeneousSubmodule (Fin n) k t
  let q := Ideal.Quotient.mkₐ k I
  let π := (q.toLinearMap.comp H.subtype).codRestrict (gradedPiece I t)
    fun a ↦ ⟨a.val,a.property,rfl⟩
  have surj : Function.Surjective π := by
    rintro ⟨_,p,hp,rfl⟩
    exact ⟨⟨p,hp⟩,rfl⟩
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  exact ⟨s,fun x ↦ congrArg Subtype.val (DFunLike.congr_fun hs x)⟩


theorem hilbertInequality {k : Type} [Field k] {n r : ℕ}
    (I P Q : Ideal (Poly k n)) (sub : I ≤ P) (hp : IsProjectiveIdeal P)
    (g : Poly k n) (hom : g.IsHomogeneous r) (mem : g ∈ P)
    (detect : ∀ s, s*g ∈ I → s ∈ Q) (t : ℕ) :
    hilbertFunction P t + hilbertFunction Q t ≤ hilbertFunction I (t+r) := by
  obtain ⟨i,ni⟩ := hp.2.2
  obtain ⟨u,hu⟩ := homogeneous_representatives P t
  obtain ⟨v,hv⟩ := homogeneous_representatives Q t
  let H := homogeneousSubmodule (Fin n) k t
  let U := H.subtype.comp (u.comp (LinearMap.fst k (gradedPiece P t) (gradedPiece Q t)))
  let V := H.subtype.comp (v.comp (LinearMap.snd k (gradedPiece P t) (gradedPiece Q t)))
  let A := (LinearMap.mulRight k (X i^r)).comp U + (LinearMap.mulRight k g).comp V
  let q := Ideal.Quotient.mkₐ k I
  let μ := (q.toLinearMap.comp A).codRestrict (gradedPiece I (t+r)) fun x ↦ by
    refine ⟨A x,?_,rfl⟩
    exact ((show (u x.1).val.IsHomogeneous t from (u x.1).property).mul
      (isHomogeneous_X_pow i r)).add ((show (v x.2).val.IsHomogeneous t from (v x.2).property).mul hom)
  have ker (x : gradedPiece P t × gradedPiece Q t) (hx : μ x = 0) : x = 0 := by
    have zero := congrArg Subtype.val hx
    change q (A x) = 0 at zero
    have hm : (u x.1).val * X i^r + (v x.2).val * g ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp zero
    have mx : (u x.1).val ∈ P := (hp.2.1.mem_or_mem
      ((P.add_mem_iff_left (P.mul_mem_left (v x.2).val mem)).mp (sub hm))).resolve_right
      (fun h ↦ ni (hp.2.1.mem_of_pow_mem _ h))
    have zx : x.1 = 0 := Subtype.ext ((hu x.1).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr mx))
    rw [zx,map_zero,Submodule.coe_zero,zero_mul,zero_add] at hm
    exact Prod.ext zx (Subtype.ext ((hv x.2).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (detect _ hm))))
  have inj : Function.Injective μ := fun x y h ↦ sub_eq_zero.mp
    (ker (x-y) ((μ.map_sub x y).trans (sub_eq_zero.mpr h)))
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod] at bound
  exact bound

theorem degreeSum {k ι : Type*} [Field k] [Fintype ι] {n d δ : ℕ}
    (I : Ideal (Poly k n)) (degree : DimDegree I d δ) (P : ι → Ideal (Poly k n))
    (D : ℕ) (bound : ∀ t, ∑ i, hilbertFunction (P i) t ≤ hilbertFunction I (t+D))
    (e : ι → ℕ) (he : ∀ i, DimDegree (P i) d (e i)) :
    ∑ i, e i ≤ δ := by
  classical
  obtain ⟨Q,_,dq,cq,T,hT⟩ := degree
  choose p _ dp cp s hs using he
  let A := (∑ i, p i) - Polynomial.taylor (D:ℚ) Q
  have deg : A.natDegree ≤ d := (Polynomial.natDegree_sub_le ..).trans (max_le
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (dp i).le) (by simp [dq]))
  have coeff : A.coeff d * (d.factorial : ℚ) = (∑ i, e i : ℕ) - (δ : ℚ) := by
    have eq : (Polynomial.taylor (D:ℚ) Q).coeff d = Q.leadingCoeff := by
      rw [← dq, Polynomial.coeff_taylor_natDegree]
    simp only [A, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, eq, sub_mul, Finset.sum_mul,
      Nat.cast_sum]
    rw [cq]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by simpa [Polynomial.leadingCoeff,dp] using cp i
  by_contra! bad
  have lc : 0 < A.coeff d := by
    have : 0 < A.coeff d * (d.factorial : ℚ) := coeff ▸ sub_pos.mpr (by exact_mod_cast bad)
    exact pos_of_mul_pos_left this (by positivity)
  have lead : 0 < A.leadingCoeff := by
    rwa [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero deg lc.ne']
  obtain ⟨t,ht,hpos⟩ := ((Filter.eventually_ge_atTop (T+∑ i, s i)).and (eventually_pos_eval_nat A lead)).exists
  have each (i : ι) : s i ≤ t := (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (s j))
    (Finset.mem_univ i)).trans ((Nat.le_add_left ..).trans ht)
  have hQ : T ≤ t+D := by omega
  simp only [A, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.taylor_apply,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    ← Nat.cast_add, hT _ hQ, hs _ _ (each _), ← Nat.cast_sum, sub_pos] at hpos
  exact (bound t).not_gt (by exact_mod_cast hpos)


theorem degreePair {k : Type} [Field k] {n r d e a b : ℕ}
    (I P Q : Ideal (Poly k n)) (sub : I ≤ P) (hp : IsProjectiveIdeal P)
    (di : DimDegree I d e) (dp : DimDegree P d a) (dq : DimDegree Q d b)
    (g : Poly k n) (hom : g.IsHomogeneous r) (mem : g ∈ P)
    (detect : ∀ s, s*g ∈ I → s ∈ Q) : a+b ≤ e := by
  have h := degreeSum I di ![P,Q] r (fun t ↦ by
    rw [Fin.sum_univ_two]
    exact hilbertInequality I P Q sub hp g hom mem detect t) ![a,b]
    (fun i ↦ by fin_cases i; exact dp; exact dq)
  rw [Fin.sum_univ_two] at h
  exact h

end DimensionGrowth.SharpShift
