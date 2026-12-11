/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularConicFrame
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Funext

/-! The coordinate automorphism Z = λ E W over the full ratio conic.
The frame is defined over the geometric coefficient field. -/
@[expose] public noncomputable section
open MvPolynomial Algebra.TensorProduct
open scoped TensorProduct
namespace DimensionGrowth.CubicRatio
set_option autoImplicit false
variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] {m : ℕ}
private def frameSubstitution (E : Vec K m ≃ₗ[K] Vec K m) : Poly K m ≃ₐ[K] Poly K m :=
  AlgEquiv.ofAlgHom (linearPullback E.toLinearMap) (linearPullback E.symm.toLinearMap)
    (by apply AlgHom.ext; intro P; apply MvPolynomial.funext; intro x
        simp only [AlgHom.comp_apply,eval_linearPullback,LinearEquiv.coe_toLinearMap,E.symm_apply_apply,AlgHom.id_apply])
    (by apply AlgHom.ext; intro P; apply MvPolynomial.funext; intro x
        simp only [AlgHom.comp_apply,eval_linearPullback,LinearEquiv.coe_toLinearMap,E.apply_symm_apply,AlgHom.id_apply])

private def scaleSubstitution (u : Aˣ) : Poly A m ≃ₐ[A] Poly A m := by
  let h (v : Aˣ) := aeval (R:=A) (fun i : Fin m ↦ C (v:A) * X i : Fin m → Poly A m)
  have inv (v : Aˣ) : (h v).comp (h v⁻¹) = AlgHom.id A (Poly A m) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [h,AlgHom.comp_apply,aeval_X,map_mul,aeval_C,MvPolynomial.algebraMap_eq,AlgHom.id_apply]
    rw [←mul_assoc,←map_mul,Units.inv_mul,map_one,one_mul]
  exact AlgEquiv.ofAlgHom (h u) (h u⁻¹) (inv u) (by simpa only [inv_inv] using inv u⁻¹)

private def liftedFrame (E : Vec K m ≃ₗ[K] Vec K m) : Poly A m ≃ₐ[A] Poly A m :=
  let e := MvPolynomial.algebraTensorAlgEquiv (σ:=Fin m) K A
  e.symm.trans ((Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) (frameSubstitution E)).trans e)

private theorem liftedFrame_X (E : Vec K m ≃ₗ[K] Vec K m) (i : Fin m) :
    liftedFrame (A:=A) E (X i) = MvPolynomial.map (algebraMap K A) (linForm (E.toLinearMap.toMatrix' i)) := by
  let e := MvPolynomial.algebraTensorAlgEquiv (σ:=Fin m) K A
  have eq : X i = e (1 ⊗ₜ[K] X i) := by simp [e,algebraTensorAlgEquiv_tmul]
  rw [eq]
  change e ((Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) (frameSubstitution E)) (e.symm (e _))) = _
  rw [e.symm_apply_apply,Algebra.TensorProduct.congr_apply,Algebra.TensorProduct.map_tmul]
  change e (1 ⊗ₜ[K] linearPullback E.toLinearMap (X i)) = _
  rw [show linearPullback E.toLinearMap (X i) = _ from aeval_X _ i]
  simp [e,algebraTensorAlgEquiv_tmul]

/-- The conic-coordinate substitution preserves the full spatial polynomial
algebra and sends each original coordinate to its λ-scaled frame form. -/
theorem singularConic_spatialFrameCoordinates (E : Vec K m ≃ₗ[K] Vec K m) (u : Aˣ) :
    ∃ f : Poly A m ≃ₐ[A] Poly A m, ∀ i : Fin m,
      f (X i) = C (u:A) * MvPolynomial.map (algebraMap K A) (linForm (E.toLinearMap.toMatrix' i)) := by
  refine ⟨(scaleSubstitution u).trans (liftedFrame E),fun i ↦ ?_⟩
  change liftedFrame E ((aeval (fun j : Fin m ↦ C (u:A)*X j : Fin m → Poly A m)) (X i)) = _
  rw [aeval_X,map_mul,liftedFrame_X]
  exact congrArg (· * _) ((liftedFrame (A:=A) E).commutes (u:A))

end DimensionGrowth.CubicRatio
