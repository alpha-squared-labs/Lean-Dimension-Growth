/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! For a cubic with zero geometric residual, any rational frame of the
whole free plane has a residual that can be absorbed by a rational shear. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {f t : ℕ}

private theorem dot_from_basis {K : Type} [Field K] (A : Vec K f →ₗ[K] Vec K f)
    (u v : Vec K f) :
    dot (A u) v = dot u (fun i ↦ dot (A (Pi.single i 1)) v) := by
  have expand : ∑ i, u i • Pi.single i (1:K) = u := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite,Pi.smul_apply,smul_eq_mul]
  have transformed : (∑ i, u i • A (Pi.single i 1)) = A u := by
    simpa only [map_sum,map_smul] using congrArg A expand
  rw [←transformed]
  change (∑ i, u i • A (Pi.single i 1)) ⬝ᵥ v = _
  simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul]
  rfl

/-- A linear retraction of the coefficient extension descends the
off-diagonal block. The same linear map works for every rational point,
also over finite fields where evaluation need not determine a cubic. -/
theorem endpointPure_rationalShear (E : Endpoint k (f+t) f t) (pure : E.G = 0)
    (e : Vec k (f+t) ≃ₗ[k] (Vec k f × Vec k t))
    (A : Vec (Alg k) f ≃ₗ[Alg k] Vec (Alg k) f)
    (h : Vec k t → Vec k f) (g : Vec k t → k)
    (constant : ∀ x, eval (e.symm (0,x)) E.F = g x)
    (coeff : ∀ x i, let z := E.frame (extendVec (algebraMap k (Alg k)) (e.symm (0,x)))
      algebraMap k (Alg k) (h x i) = dot (A (Pi.single i 1)) (fun j ↦ eval z.2 (E.H j))) :
    ∃ B : Vec k t →ₗ[k] Vec k f, ∀ x, g x = dot (B x) (h x) := by
  let K := Alg k
  let ι := algebraMap k K
  let inc : Vec k (f+t) →ₗ[k] Vec K (f+t) :=
    LinearMap.pi fun i ↦ (Algebra.linearMap k K).comp (LinearMap.proj i)
  let source := e.symm.toLinearMap.comp (LinearMap.inr k (Vec k f) (Vec k t))
  let frame := (E.frame.toLinearMap.restrictScalars k).comp (inc.comp source)
  let block := (A.symm.toLinearMap.restrictScalars k).comp ((LinearMap.fst k (Vec K f) (Vec K t)).comp frame)
  obtain ⟨ρ,left⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ι.injective)
  have retract (a : k) : ρ (ι a) = a := DFunLike.congr_fun left a
  let B : Vec k t →ₗ[k] Vec k f := LinearMap.pi fun i ↦ ρ.comp ((LinearMap.proj i).comp block)
  refine ⟨B,fun x ↦ ?_⟩
  let z := E.frame (extendVec ι (e.symm (0,x)))
  let H := fun j ↦ eval z.2 (E.H j)
  have raw : ι (g x) = dot z.1 H := by
    rw [←constant x,show ι (eval (e.symm (0,x)) E.F) =
      eval (extendVec ι (e.symm (0,x))) (geometric E.F) from MvPolynomial.map_eval ..,
      E.eqn,pure,map_zero,add_zero]
  have expanded : dot z.1 H = dot (block x) (extendVec ι (h x)) := by
    have value := dot_from_basis A.toLinearMap (block x) H
    have undo : A (block x) = z.1 := A.apply_symm_apply _
    rw [show A.toLinearMap (block x) = z.1 from undo] at value
    exact value.trans (congrArg (dot (block x)) (funext (fun i ↦ (coeff x i).symm)))
  calc
    g x = ρ (ι (g x)) := (retract _).symm
    _ = ρ (dot (block x) (extendVec ι (h x))) := congrArg ρ (raw.trans expanded)
    _ = dot (B x) (h x) := by
      change ρ (∑ i, block x i * ι (h x i)) = ∑ i, ρ (block x i) * h x i
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm (block x i),←Algebra.smul_def,ρ.map_smul,smul_eq_mul,mul_comm]

end DimensionGrowth
