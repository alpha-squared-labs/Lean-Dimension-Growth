/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Ring.GeomSum

/-! Exactness of a single deck weight in the compact localization sequence. -/
public noncomputable section
open Module
namespace DimensionGrowth.Fourier
variable {S B V W : Type*} [Field S] [AddCommGroup B] [Module S B]
    [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S W]

/-- A periodic equivariant map lifts each weight in its image to the same
weight, including over finite coefficient fields. -/
theorem periodicEigenLift (f : V →ₗ[S] W) (T : End S V) (U : End S W)
    (square : ∀ x, f (T x) = U (f x)) {n : ℕ} (hn : (n : S) ≠ 0)
    (period : T ^ n = 1) {μ : S} (root : μ^n = 1)
    (y : U.eigenspace μ) (image : y.val ∈ LinearMap.range f) :
    ∃ x : T.eigenspace μ, f x.val = y.val := by
  obtain ⟨z,hz⟩ := image
  have nonzero : μ ≠ 0 := by
    intro h
    have npos : n ≠ 0 := fun h ↦ hn (by simp [h])
    simp [h,npos] at root
  let A := μ⁻¹ • T
  let G : End S V := ∑ i ∈ Finset.range n, A^i
  have per : A^n = 1 := by simp [A,smul_pow,period,inv_pow,root]
  have annihilate : (A-1)*G = 0 := (mul_geom_sum A n).trans (by rw [per,sub_self])
  have fixed : A (G z) = G z := by
    apply sub_eq_zero.mp
    exact congrArg (fun e : End S V ↦ e z) annihilate
  have eig : T (G z) = μ • G z := by
    simpa [A,smul_smul,nonzero] using congrArg (μ • ·) fixed
  have eval (i : ℕ) : f ((A^i) z) = y.val := by
    induction i with
    | zero => exact hz
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp]
      change f (μ⁻¹ • T _) = _
      rw [map_smul,square,ih,Module.End.mem_eigenspace_iff.mp y.property,smul_smul,inv_mul_cancel₀ nonzero,one_smul]
  have sum : f (G z) = (n:S) • y.val := by
    simp only [G,LinearMap.sum_apply,map_sum,eval,Finset.sum_const,Finset.card_range,Nat.cast_smul_eq_nsmul]
  refine ⟨⟨(n:S)⁻¹ • G z,Module.End.mem_eigenspace_iff.mpr ?_⟩,?_⟩
  · rw [map_smul,eig,smul_comm]
  · rw [map_smul,sum,inv_smul_smul₀ hn]

/-- A nontrivial periodic weight has additive dimension across the boundary,
compact and ordinary terms. Only the constant boundary functions may be lost. -/
theorem periodicLocalization_finrank (δ : B →ₗ[S] V) (f : V →ₗ[S] W)
    (A : End S B) (T : End S V) (U : End S W)
    (exactness : Function.Exact δ f) (onto : Function.Surjective f)
    (left : ∀ x, δ (A x) = T (δ x)) (right : ∀ x, f (T x) = U (f x))
    (fixed : ∀ x, δ x = 0 → A x = x) {n : ℕ} (hn : (n : S) ≠ 0)
    (pa : A^n = 1) (pt : T^n = 1) {μ : S} (root : μ^n = 1) (non : μ ≠ 1)
    [Module.Finite S (A.eigenspace μ)] [Module.Finite S (U.eigenspace μ)] :
    finrank S (T.eigenspace μ) = finrank S (A.eigenspace μ) + finrank S (U.eigenspace μ) := by
  let d := (δ.domRestrict (A.eigenspace μ)).codRestrict (T.eigenspace μ) fun x ↦
    Module.End.mem_eigenspace_iff.mpr ((left x).symm.trans
      ((congrArg δ (Module.End.mem_eigenspace_iff.mp x.property)).trans (δ.map_smul _ _)))
  let t := (f.domRestrict (T.eigenspace μ)).codRestrict (U.eigenspace μ) fun x ↦
    Module.End.mem_eigenspace_iff.mpr ((right x).symm.trans
      ((congrArg f (Module.End.mem_eigenspace_iff.mp x.property)).trans (f.map_smul _ _)))
  have inj : Function.Injective d := (injective_iff_map_eq_zero d).mpr fun x hx ↦ by
    have same : A x = x := fixed x (congrArg Subtype.val hx)
    have z : (μ-1) • x.val = 0 := by
      rw [sub_smul,one_smul,←Module.End.mem_eigenspace_iff.mp x.property,same,sub_self]
    exact Subtype.ext ((smul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr non))
  have sur : Function.Surjective t := fun y ↦ by
    obtain ⟨x,hx⟩ := periodicEigenLift f T U right hn pt root y (onto y.val)
    exact ⟨x,Subtype.ext hx⟩
  have ex : Function.Exact d t := fun x ↦ by
    constructor
    · intro hx
      obtain ⟨b,hb⟩ := periodicEigenLift δ A T left hn pa root x ((exactness _).mp (congrArg Subtype.val hx))
      exact ⟨b,Subtype.ext hb⟩
    · rintro ⟨b,rfl⟩
      exact Subtype.ext ((exactness _).mpr ⟨b.val,rfl⟩)
  have ker := LinearMap.exact_iff.mp ex
  have : Module.Finite S t.ker := ker ▸ inferInstanceAs (Module.Finite S (LinearMap.range d))
  have : Module.Finite S ((T.eigenspace μ) ⧸ t.ker) := Module.Finite.equiv t.quotKerEquivRange.symm
  have : Module.Finite S (T.eigenspace μ) := Module.Finite.of_submodule_quotient t.ker
  have rk := t.finrank_range_add_finrank_ker
  rw [ker,LinearMap.finrank_range_of_inj inj,LinearMap.range_eq_top.mpr sur,finrank_top] at rk
  omega
end DimensionGrowth.Fourier
