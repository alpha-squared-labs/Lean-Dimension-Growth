/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightEndomorphismCoinvariants
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationTensor
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DeligneConjectureConclusions
import Mathlib.LinearAlgebra.Matrix.Vec

/-! The scalar identity in the flattened matrix representation of an endomorphism
system survives the geometric coinvariants, with its original arithmetic action. -/
public noncomputable section
open Matrix Module Representation Stacks.EtaleCohomology
open scoped Kronecker
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {E G : Type*} [Field E] [Group G] {r : ℕ}
    (ρ : G →* GL (Fin r) E)
local notation "T" => kroneckerRepresentation (contragredient ρ) ρ

private def flattenEnd (M : Matrix (Fin r) (Fin r) E) : Fin (r*r) → E :=
  M.vec ∘ finProdFinEquiv.symm

private theorem flattenedAction (g : G) (M : Matrix (Fin r) (Fin r) E) :
    matrixRepresentation T g (flattenEnd M) = flattenEnd ((ρ g).val * M * (ρ g)⁻¹.val) := by
  rw [matrixRepresentation_apply,kroneckerRepresentation_val,Matrix.reindex_apply,Matrix.submatrix_mulVec_equiv]
  change ((_ ⊗ₖ _) *ᵥ ((M.vec ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv)) ∘ _ = _
  rw [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id,contragredient_val,kronecker_mulVec_vec,transpose_transpose]
  rfl

/-- The scalar identity is fixed by conjugation and its trace is the rank. -/
theorem matrixEndomorphism_fixedTrace :
    ∃ (u : Fin (r*r) → E) (tr : (Fin (r*r) → E) →ₗ[E] E), tr u = (r : E) ∧
      (∀ g, matrixRepresentation T g u = u) ∧
      ∀ g v, tr (matrixRepresentation T g v) = tr v := by
  let u := flattenEnd (1 : Matrix (Fin r) (Fin r) E)
  let tr : (Fin (r*r) → E) →ₗ[E] E := ∑ a : Fin r, LinearMap.proj (R:=E) (φ:=fun _ : Fin (r*r) ↦ E) (finProdFinEquiv (a,a))
  have calcTr (M : Matrix (Fin r) (Fin r) E) : tr (flattenEnd M) = M.trace := by
    simp [tr,flattenEnd,Matrix.trace,Matrix.diag,Matrix.vec]
  have fixed (g : G) : matrixRepresentation T g u = u := by
    rw [flattenedAction,Matrix.mul_one,Units.mul_inv]
  have invariant (g : G) (v : Fin (r*r) → E) : tr (matrixRepresentation T g v) = tr v := by
    let M : Matrix (Fin r) (Fin r) E := fun a b ↦ v (finProdFinEquiv (b,a))
    have eq : flattenEnd M = v := funext fun i ↦ congrArg v (finProdFinEquiv.apply_symm_apply i)
    rw [←eq,flattenedAction,calcTr,calcTr,Matrix.trace_mul_cycle,Units.inv_mul,Matrix.one_mul]
  exact ⟨u,tr,by rw [calcTr,Matrix.trace_one,Fintype.card_fin],fixed,invariant⟩

/-- For any normal subgroup, the Frobenius action on the actual matrix
coinvariants of the endomorphism representation has eigenvalue one. -/
theorem matrixEndomorphismCoinvariants_fixed [CharZero E] (rank : 0 < r) (H : Subgroup G) [H.Normal] (φ : G) :
    (coinvariantsFrobenius H T φ).HasEigenvalue 1 := by
  obtain ⟨u,tr,traceId,fixed,invariant⟩ := matrixEndomorphism_fixedTrace ρ
  let R := (matrixRepresentation T).comp H.subtype
  let functional := Coinvariants.lift R tr fun h ↦ LinearMap.ext (invariant h.val)
  let w := Coinvariants.mk R u
  have nz : w ≠ 0 := by
    intro eq
    have hu : tr u = 0 := (congrArg functional eq).trans (map_zero functional)
    rw [traceId] at hu
    exact (Nat.cast_ne_zero.mpr rank.ne') hu
  apply Module.End.hasEigenvalue_of_hasEigenvector (x:=w)
  refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_,nz⟩
  rw [one_smul]
  change Coinvariants.mk R (matrixRepresentation T φ u) = _
  rw [fixed]

end DimensionGrowth
