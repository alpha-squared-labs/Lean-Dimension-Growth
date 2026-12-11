/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightMatrixEndomorphisms
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RestrictScalarsLinearEquiv
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Splitting the scalar line in the restriction of scalars of an End system. -/

public noncomputable section
open Matrix Module Stacks.EtaleCohomology
namespace DimensionGrowth

private theorem scalarLineMatrices {F : Type*} [Field F] {G : Type*} [Group G] {m : ℕ}
    (σ : G →* GL (Fin m) F) (w : Fin m → F) (t : (Fin m → F) →ₗ[F] F)
    (hw : ∀ g, (σ g).val *ᵥ w = w) (tAct : ∀ g v, t ((σ g).val *ᵥ v) = t v) (ht : t w = 1) :
    ∃ (I : Matrix (Fin m) (Fin 1) F) (P : Matrix (Fin 1) (Fin m) F),
      (∀ g, (σ g).val * I = I) ∧ (∀ g, P * (σ g).val = P) ∧ P*I = 1 := by
  let inc : (Fin 1 → F) →ₗ[F] (Fin (m) → F) :=
    (LinearMap.toSpanSingleton F _ w) ∘ₗ LinearMap.proj 0
  let pr : (Fin (m) → F) →ₗ[F] (Fin 1 → F) := LinearMap.pi fun _ ↦ t
  refine ⟨inc.toMatrix',pr.toMatrix',?_,?_,?_⟩
  · intro g
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul,LinearMap.mulVecLin_toMatrix']
    apply LinearMap.ext
    intro v
    change (σ g).val.mulVecLin (v 0 • w) = _
    rw [map_smul,Matrix.mulVecLin_apply,hw]
    rfl
  · intro g
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul,LinearMap.mulVecLin_toMatrix']
    apply LinearMap.ext
    intro v
    funext i
    exact tAct g v
  · apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul,LinearMap.mulVecLin_toMatrix',LinearMap.mulVecLin_toMatrix',Matrix.mulVecLin_one]
    apply LinearMap.ext
    intro v
    funext i
    change t (v 0 • w) = v i
    rw [map_smul,ht,smul_eq_mul,mul_one,Subsingleton.elim i 0]

/-- The un-restricted End representation also admits the scalar matrix retract. -/
theorem matrixEnd_scalarRetract {F : Type*} [Field F] [CharZero F] {G : Type*} [Group G] {r : ℕ}
    (ρ : G →* GL (Fin r) F) (pos : 0 < r) :
    let σ := kroneckerRepresentation (contragredient ρ) ρ
    ∃ (I : Matrix (Fin (r*r)) (Fin 1) F) (P : Matrix (Fin 1) (Fin (r*r)) F),
      (∀ g, (σ g).val * I = I) ∧ (∀ g, P * (σ g).val = P) ∧ P*I = 1 := by
  intro σ
  obtain ⟨w,tr,traceId,fixed,invariant⟩ := matrixEndomorphism_fixedTrace ρ
  apply scalarLineMatrices σ w ((r:F)⁻¹ • tr) fixed
  · exact fun g v ↦ congrArg ((r:F)⁻¹ * ·) (invariant g v)
  · simp only [LinearMap.smul_apply,smul_eq_mul,traceId,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr pos.ne' : (r : F) ≠ 0)]

/-- After any coefficient restriction the identity and a linear functional on
the matrix trace split off the trivial one-dimensional representation. -/
theorem restrictScalarsEnd_scalarRetract {F E : Type*} [Field F] [Field E] [CharZero E]
    [Algebra F E] {d r : ℕ} (b : Module.Basis (Fin d) F E) (pos : 0 < r)
    {G : Type*} [Group G] (ρ : G →* GL (Fin r) E) :
    let σ := restrictScalarsRep b (kroneckerRepresentation (contragredient ρ) ρ)
    ∃ (I : Matrix (Fin (r*r*d)) (Fin 1) F) (P : Matrix (Fin 1) (Fin (r*r*d)) F),
      (∀ g, (σ g).val * I = I) ∧ (∀ g, P * (σ g).val = P) ∧ P*I = 1 := by
  intro σ
  let T := kroneckerRepresentation (contragredient ρ) ρ
  let e := restrictScalarsEquiv b (r*r)
  obtain ⟨u,tr,htr,fixed,invariant⟩ := matrixEndomorphism_fixedTrace ρ
  obtain ⟨l,hl⟩ := Projective.exists_dual_eq_one F (Nat.cast_ne_zero.mpr pos.ne' : (r : E) ≠ 0)
  let w := e.symm u
  let t : (Fin (r*r*d) → F) →ₗ[F] F := l ∘ₗ tr.restrictScalars F ∘ₗ e.toLinearMap
  have act (g : G) (v : Fin (r*r*d) → F) :
      e ((σ g).val *ᵥ v) = matrixRepresentation T g (e v) := restrictScalarsEquiv_mulVec b (T g).val v
  have hw (g : G) : (σ g).val *ᵥ w = w := by
    apply e.injective
    rw [act,show e w = u from e.apply_symm_apply _,fixed]
  have ht : t w = 1 := by
    change l (tr (e (e.symm u))) = 1
    rw [e.apply_symm_apply,htr,hl]
  apply scalarLineMatrices σ w t hw _ ht
  intro g v
  change l (tr (e ((σ g).val *ᵥ v))) = l (tr (e v))
  rw [act,invariant]

end DimensionGrowth
