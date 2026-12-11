/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The trace on a finite projective module computed on a finite free
retract, with arbitrary scalar extension. See TauCeti, LinearAlgebra/Trace/Projective,
and the Stacks Project, §64.4. -/
@[expose] public noncomputable section
open scoped TensorProduct
namespace DimensionGrowth.FiniteProjectiveTrace

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The trace computed on one finite free retract. -/
def onRetract {F : Type*} [AddCommGroup F] [Module R F]
    (i : M →ₗ[R] F) (p : F →ₗ[R] M) (u : Module.End R M) : R :=
  LinearMap.trace R F (i ∘ₗ u ∘ₗ p)

theorem independent {F G : Type*} [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]
    [Module.Finite R F] [Module.Free R F] [Module.Finite R G] [Module.Free R G]
    (i : M →ₗ[R] F) (p : F →ₗ[R] M) (ip : p ∘ₗ i = LinearMap.id)
    (j : M →ₗ[R] G) (q : G →ₗ[R] M) (jq : q ∘ₗ j = LinearMap.id) (u : Module.End R M) :
    onRetract i p u = onRetract j q u := by
  have cyclic := LinearMap.trace_comp_comm' (j ∘ₗ p) (i ∘ₗ u ∘ₗ q)
  have a : (i ∘ₗ u ∘ₗ q) ∘ₗ (j ∘ₗ p) = i ∘ₗ u ∘ₗ p :=
    LinearMap.ext fun x ↦ congrArg (fun y ↦ i (u y)) (DFunLike.congr_fun jq (p x))
  have b : (j ∘ₗ p) ∘ₗ (i ∘ₗ u ∘ₗ q) = j ∘ₗ u ∘ₗ q :=
    LinearMap.ext fun x ↦ congrArg j (DFunLike.congr_fun ip (u (q x)))
  simpa only [onRetract,a,b] using cyclic

variable [Module.Finite R M] [Module.Projective R M]

theorem exists_retract : ∃ (n : ℕ) (p : (Fin n → R) →ₗ[R] M) (i : M →ₗ[R] (Fin n → R)),
    p ∘ₗ i = LinearMap.id := by
  obtain ⟨n,p,sur⟩ := Module.Finite.exists_fin' R M
  obtain ⟨i,ip⟩ := Module.projective_lifting_property p LinearMap.id sur
  exact ⟨n,p,i,ip⟩

/-- Trace in the base ring, including components where the module has
different ranks. -/
def value (u : Module.End R M) : R :=
  let s := exists_retract (R := R) (M := M)
  onRetract s.choose_spec.choose_spec.choose s.choose_spec.choose u

theorem value_eq {F : Type*} [AddCommGroup F] [Module R F] [Module.Free R F] [Module.Finite R F]
    (i : M →ₗ[R] F) (p : F →ₗ[R] M) (split : p ∘ₗ i = LinearMap.id) (u : Module.End R M) :
    value u = onRetract i p u := by
  let s := exists_retract (R := R) (M := M)
  exact independent _ _ s.choose_spec.choose_spec.choose_spec i p split u

theorem value_baseChange (A : Type*) [CommRing A] [Algebra R A] (u : Module.End R M) :
    value (u.baseChange A) = algebraMap R A (value u) := by
  obtain ⟨n,p,i,h⟩ := exists_retract (R := R) (M := M)
  have split : p.baseChange A ∘ₗ i.baseChange A = LinearMap.id := by
    rw [← LinearMap.baseChange_comp,h,LinearMap.baseChange_id]
  rw [value_eq _ _ split,value_eq i p h,onRetract,onRetract,← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_comp,LinearMap.trace_baseChange]

theorem value_conj {N : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N]
    [Module.Projective R N] (e : M ≃ₗ[R] N) (u : Module.End R M) :
    value (e.conj u) = value u := by
  obtain ⟨n,p,i,h⟩ := exists_retract (R := R) (M := M)
  have split : (e.toLinearMap ∘ₗ p) ∘ₗ (i ∘ₗ e.symm.toLinearMap) = LinearMap.id := by
    ext x
    exact (congrArg e (DFunLike.congr_fun h (e.symm x))).trans (e.apply_symm_apply x)
  rw [value_eq _ _ split,value_eq i p h,onRetract,onRetract]
  congr 1
  ext x
  simp

theorem value_of_free [Module.Free R M] (u : Module.End R M) :
    value u = LinearMap.trace R M u := by
  rw [value_eq LinearMap.id LinearMap.id rfl,onRetract,LinearMap.id_comp,LinearMap.comp_id]

end DimensionGrowth.FiniteProjectiveTrace
