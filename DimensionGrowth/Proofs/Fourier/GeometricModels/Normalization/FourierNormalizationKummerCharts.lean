/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationMarkCoordinate
import TauCeti.RingTheory.AdjoinRoot.Basic

/-! Changing the étale chart and changing a Kummer coordinate by a
unit preserves the computed relative smooth model. -/
@[expose] public noncomputable section
open Polynomial
open scoped TensorProduct
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S R A : Type} [CommRing S] [CommRing R] [CommRing A]

/-- Pulling an affine root chart over `R` back by an étale map out
of `R` preserves smoothness over the parameter ring `S`. -/
theorem normalizationRoot_smoothEtaleChange [Algebra S R] [Algebra S A] [Algebra R A]
    [IsScalarTower S R A] [Algebra.Etale R A] (p : R[X]) (sm : Algebra.Smooth S (AdjoinRoot p)) :
    Algebra.Smooth S (AdjoinRoot (p.map (algebraMap R A))) := by
  let T := AdjoinRoot p
  have : Algebra.Smooth S (T ⊗[R] A) := Algebra.Smooth.comp S T _
  let swap := ((Algebra.TensorProduct.comm R T A).restrictScalars S)
  let cmp := (AdjoinRoot.algebraTensorAlgEquiv A p).restrictScalars S
  exact Algebra.Smooth.of_equiv (swap.trans cmp)

local notation "P" m:arg t:arg => (Polynomial.X^m-Polynomial.C t)
private theorem binomialRootPower (m : ℕ) (t : A) :
    (AdjoinRoot.root (P m t))^m = algebraMap A (AdjoinRoot (P m t)) t :=
  AdjoinRoot.root_X_pow_sub_C_pow m t

private def scaleKummerHom (m : ℕ) {s t : A} (u : Aˣ) (eqn : s=(u:A)^m*t) :
    AdjoinRoot (P m s) →ₐ[A] AdjoinRoot (P m t) :=
  AdjoinRoot.liftAlgHom (P m s) (Algebra.ofId A _) (algebraMap A _ u * AdjoinRoot.root (P m t)) (by
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero]
    change _ = algebraMap A _ s
    rw [mul_pow,binomialRootPower,eqn,map_mul,map_pow])

/-- Rescaling the Kummer root by a given unit gives an algebra
isomorphism extending across the divisor, with its action on the root. -/
theorem normalizationRoot_scale (m : ℕ) {s t : A} (u : Aˣ) (eqn : s=(u:A)^m*t) :
    ∃ e : AdjoinRoot (P m s) ≃ₐ[A] AdjoinRoot (P m t),
      e (AdjoinRoot.root (P m s))=algebraMap A _ u*AdjoinRoot.root (P m t) := by
  have back : t=(↑u⁻¹:A)^m*s := by rw [eqn,←mul_assoc,←mul_pow,Units.inv_mul,one_pow,one_mul]
  let f := scaleKummerHom m u eqn
  let v := scaleKummerHom m u⁻¹ back
  have on (m : ℕ) {s t : A} (w : Aˣ) (h : s=(w:A)^m*t) :
      scaleKummerHom m w h (AdjoinRoot.root (P m s))=algebraMap A _ w*AdjoinRoot.root (P m t) :=
    AdjoinRoot.liftAlgHom_root ..
  have hf : f (AdjoinRoot.root (P m s))=algebraMap A _ u*AdjoinRoot.root (P m t) := on m u eqn
  have hv : v (AdjoinRoot.root (P m t))=algebraMap A _ (↑u⁻¹:A)*AdjoinRoot.root (P m s) := on m u⁻¹ back
  refine ⟨AlgEquiv.ofAlgHom f v ?_ ?_,hf⟩
  · apply AdjoinRoot.algHom_ext
    change f (v (AdjoinRoot.root _))=AdjoinRoot.root _
    rw [hv,map_mul f,f.commutes,hf,←mul_assoc,←map_mul,Units.inv_mul,map_one,one_mul]
  · apply AdjoinRoot.algHom_ext
    change v (f (AdjoinRoot.root _))=AdjoinRoot.root _
    rw [hf,map_mul v,v.commutes,hv,←mul_assoc,←map_mul,Units.mul_inv,map_one,one_mul]

/-- After extracting the unit root on an étale chart, this gives
relative smoothness of the actual chart with the Stacks parameter. -/
theorem normalizationRoot_smoothWithUnit [Algebra S A] [Algebra (S[X]) A] [IsScalarTower S (S[X]) A]
    [Algebra.Etale (S[X]) A] (g : S[X]) (sep : g.Separable) (m : ℕ) (pos : 0 < m) (tame : IsUnit (m:S))
    (φ : A) (u : Aˣ) (eqn : φ=(u:A)^m*algebraMap (S[X]) A g) :
    Algebra.Smooth S (AdjoinRoot (P m φ)) := by
  have hp : (P m g).map (algebraMap (S[X]) A)=P m (algebraMap (S[X]) A g) := by simp
  have sm : Algebra.Smooth S (AdjoinRoot (P m (algebraMap (S[X]) A g))) := by
    rw [←hp]
    exact normalizationRoot_smoothEtaleChange (A:=A) (P m g) (markedKummer_smooth g sep m pos tame)
  obtain ⟨e,_⟩ := normalizationRoot_scale m u eqn
  exact Algebra.Smooth.of_equiv (e.symm.restrictScalars S)

end DimensionGrowth.Fourier
