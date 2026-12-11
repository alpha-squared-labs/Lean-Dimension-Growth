/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.FiniteFields.FrobeniusLinearFixedPoints
public import Mathlib.Algebra.Polynomial.Roots

/-! A linear prescription for the coordinatewise action of a field automorphism
has at most as many solutions as a space of the same dimension over its fixed field. -/
public noncomputable section
open Module Submodule Finset Polynomial
open scoped Classical
namespace DimensionGrowth

theorem semilinearSystem_card {k I : Type} [Field k] [Fintype k] [Fintype I]
    (σ : k ≃+* k) (L : (I → k) →ₗ[k] (I → k)) (S : Finset (I → k))
    (fixed : ∀ x ∈ S, ∀ j, σ (x j) = L x j) :
    S.card ≤ (Fintype.card {a : k // σ a = a}) ^ Fintype.card I := by
  let d := finrank k (span k (S : Set (I → k)))
  obtain ⟨v,on,sp,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq k (S : Set (I → k))
  have rep (x : S) : ∃ a : Fin d → k, ∑ i, a i • v i = x.val := by
    apply (Submodule.mem_span_range_iff_exists_fun k).mp
    rw [sp]
    exact Submodule.subset_span x.property
  choose coeff expansion using rep
  have coeff_fixed (x : S) (i : Fin d) : σ (coeff x i) = coeff x i := by
    have image : ∑ i, coeff x i • L (v i) = L x.val := by
      simpa only [map_sum,map_smul] using congrArg L (expansion x)
    have root : ∑ i, σ.symm (coeff x i) • v i = x.val := by
      funext j
      apply σ.injective
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,
        RingEquiv.apply_symm_apply,fixed _ x.property,fixed _ (on _)]
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun image j
    have same := Fintype.linearIndependent_iffₛ.mp ind _ _ (root.trans (expansion x).symm) i
    exact (congrArg σ same).symm.trans (σ.apply_symm_apply _)
  let test (x : S) (i : Fin d) : {a : k // σ a = a} := ⟨coeff x i, coeff_fixed x i⟩
  have inj : Function.Injective test := by
    intro x y h
    apply Subtype.ext
    rw [←expansion x,←expansion y]
    exact sum_congr rfl fun i _ ↦ congrArg (· • v i) (congrArg Subtype.val (congrFun h i))
  have rank : d ≤ Fintype.card I := by simpa only [Fintype.card_fin,finrank_pi] using ind.fintype_card_le_finrank
  have nonzero : Nonempty {a : k // σ a = a} := ⟨⟨0,map_zero _⟩⟩
  have count := Fintype.card_le_of_injective test inj
  exact (show S.card ≤ _^d by simpa [Fintype.card_fun] using count).trans
    (Nat.pow_le_pow_right (Fintype.card_pos_iff.mpr nonzero) rank)

theorem frobenius_fixedScalars_card {k : Type} [Field k] [Fintype k] (σ : k ≃+* k)
    (D : ℕ) (large : 1 < D) (power : ∀ a : k, σ a = a^D) :
    Fintype.card {a : k // σ a = a} ≤ D := by
  let P : k[X] := X^D-X
  have deg : P.natDegree = D := by
    rw [show P = X^D-X from rfl, natDegree_sub_eq_left_of_natDegree_lt (by simpa using large), natDegree_X_pow]
  have nz : P ≠ 0 := by intro z; simp [z] at deg; omega
  rw [Fintype.card_subtype,←deg]
  apply card_le_degree_of_subset_roots
  intro x hx
  apply (mem_roots nz).mpr
  have fixed := (mem_filter.mp hx).2
  simpa [P,Polynomial.IsRoot,power,sub_eq_zero] using (show x^D=x by rwa [←power])

end DimensionGrowth
