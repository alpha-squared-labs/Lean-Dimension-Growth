/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Polynomial.Derivation
public import TauCeti.RingTheory.Derivation.FormallyEtale

/-! The parameter derivative and its chain rule on an étale chart of a curve. -/

@[expose] public noncomputable section
open Polynomial
namespace DimensionGrowth.CurveInterpolation

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]
  [IsScalarTower k k[X] A] [Algebra.Etale k[X] A]

/-- The derivative in an étale parameter, obtained by the unique extension
of the polynomial derivative. -/
def etaleParameterDerivative : Derivation k A A :=
  ((Algebra.linearMap k[X] A).compDer (derivative' : Derivation k k[X] k[X])).extendOfFormallyEtale A

@[simp] theorem etaleParameterDerivative_algebraMap (p : k[X]) :
    etaleParameterDerivative (k := k) (algebraMap k[X] A p) = algebraMap k[X] A p.derivative := by
  rw [etaleParameterDerivative,Derivation.extendOfFormallyEtale_algebraMap]
  rfl

/-- Chain rule on a formally étale curve coordinate. The restriction of a
derivation along any chart evaluation is determined by its value on the
single parameter. -/
theorem etaleParameter_chainRule {W : Type} [CommRing W] [Algebra k W]
    (v : A →ₐ[k] W) (δ : Derivation k W W) (a : A) :
    δ (v a) = δ (v (algebraMap k[X] A X)) * v (etaleParameterDerivative (k := k) a) := by
  let := v.toRingHom.toAlgebra
  let : IsScalarTower k A W := .of_algebraMap_eq' v.comp_algebraMap.symm
  let : Algebra k[X] W := (v.toRingHom.comp (algebraMap k[X] A)).toAlgebra
  let : IsScalarTower k[X] A W := .of_algebraMap_eq' rfl
  let : IsScalarTower k k[X] W := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k A W,IsScalarTower.algebraMap_apply k k[X] A,
      ← IsScalarTower.algebraMap_apply k[X] A W]
  let d₁ := δ.compAlgebraMap A
  let d₂ : Derivation k A W := δ (v (algebraMap k[X] A X)) •
    (Algebra.linearMap A W).compDer (etaleParameterDerivative (k := k))
  have base : d₁.compAlgebraMap k[X] = d₂.compAlgebraMap k[X] := by
    apply Polynomial.derivation_ext
    change δ (v (algebraMap k[X] A X)) = δ (v (algebraMap k[X] A X)) *
      v (etaleParameterDerivative (k := k) (algebraMap k[X] A X))
    simp
  have same : d₁ = d₂ := Derivation.eq_of_formallyUnramified (S := k[X]) fun p ↦
    DFunLike.congr_fun base p
  exact DFunLike.congr_fun same a

end DimensionGrowth.CurveInterpolation
