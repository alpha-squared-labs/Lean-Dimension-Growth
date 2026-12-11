/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusFractionCoordinates
import all DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSchemePullback
public import Mathlib.RingTheory.Localization.Away.Basic

/-! Affine coordinates of the punctured binary cubic ratio line and the regular-pencil ratio conic. -/
@[expose] public noncomputable section
open Polynomial
namespace DimensionGrowth.RatioChart
variable {k : Type} [Field k] (U : k) (c : Bool)
local notation "R" => LaurentPolynomial k
local notation "S" => ratioTorusSource U c
local notation "P" => X^2-(X-C (ratioTorusCoefficient U c))
abbrev rho : S := AdjoinRoot.root (P)

def lambda : (S)ˣ := Units.map (algebraMap (R) (S)) (unitOfInvertible (LaurentPolynomial.T 1 : R))

def value {A : Type} [CommRing A] [Algebra k A] (v : Aˣ) : A :=
  if c then algebraMap k A U * (v:A)^2 else algebraMap k A U * (↑v⁻¹:A)

theorem relation : rho U c * (1-rho U c) = value U c (lambda U c) := by
  have h := AdjoinRoot.eval₂_root (P)
  simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] at h
  have eq : rho U c*(1-rho U c) = algebraMap (R) (S) (ratioTorusCoefficient U c) := by
    change AdjoinRoot.root (P)^2-(AdjoinRoot.root (P)-algebraMap (R) (S) (ratioTorusCoefficient U c))=0 at h
    change AdjoinRoot.root (P)*(1-AdjoinRoot.root (P))=_
    linear_combination -h
  rw [eq]
  cases c
  · change algebraMap (R) _ (LaurentPolynomial.C U * LaurentPolynomial.T (-1))=_
    change algebraMap (R) _ _ = algebraMap k (ratioTorusSource U false) U * _
    rw [map_mul,IsScalarTower.algebraMap_apply k (R) (ratioTorusSource U false)]
    rfl
  · change algebraMap (R) _ (LaurentPolynomial.C U * LaurentPolynomial.T 1^2)=_
    change algebraMap (R) _ _ = algebraMap k (ratioTorusSource U true) U * _
    rw [map_mul,map_pow,IsScalarTower.algebraMap_apply k (R) (ratioTorusSource U true)]
    rfl

variable {A : Type} [CommRing A] [Algebra k A]
def evalLaurent (v : Aˣ) : (R) →+* A := LaurentPolynomial.eval₂ (algebraMap k A) v
private theorem evalCoefficient (v : Aˣ) :
    evalLaurent v (ratioTorusCoefficient U c) = value U c v := by
  cases c <;> simp [ratioTorusCoefficient,evalLaurent,value]

theorem equation (v : Aˣ) (r : A) (h : r*(1-r)=value U c v) :
    (P).eval₂ (evalLaurent v) r=0 := by
  simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,evalCoefficient,←h]
  ring

def fromCoordinates (v : Aˣ) (r : A) (h : r*(1-r)=value U c v) : (S) →ₐ[k] A :=
  let ev : (R) →+* A := evalLaurent v
  have root : (P).eval₂ ev r=0 := equation U c v r h
  { AdjoinRoot.lift ev r root with
    commutes' := fun a ↦ by
      rw [IsScalarTower.algebraMap_apply k (R) (S)]
      exact (AdjoinRoot.lift_of root).trans (LaurentPolynomial.eval₂_C (algebraMap k A) v a) }

@[simp] theorem fromCoordinates_rho (v : Aˣ) (r : A) (h : r*(1-r)=value U c v) :
    fromCoordinates U c v r h (rho U c) = r := AdjoinRoot.lift_root (equation U c v r h)

@[simp] theorem fromCoordinates_lambda (v : Aˣ) (r : A) (h : r*(1-r)=value U c v) :
    Units.map (fromCoordinates U c v r h) (lambda U c)=v := by
  apply Units.ext
  change AdjoinRoot.lift _ _ (equation U c v r h) (AdjoinRoot.of (P) (LaurentPolynomial.T 1))=_
  rw [AdjoinRoot.lift_of]
  exact (LaurentPolynomial.eval₂_T _ _ 1).trans (by simp)

theorem hom_ext {f g : (S) →ₐ[k] A}
    (hv : Units.map f.toRingHom.toMonoidHom (lambda U c)=Units.map g.toRingHom.toMonoidHom (lambda U c)) (hr : f (rho U c)=g (rho U c)) : f=g := by
  apply AlgHom.toRingHom_injective
  apply AdjoinRoot.ringHom_ext ?_ hr
  apply IsLocalization.ringHom_ext (Submonoid.powers (X:k[X]))
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_C]
    exact (f.commutes a).trans (g.commutes a).symm
  · simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_X]
    exact congrArg Units.val hv

variable (d : k[X])
abbrev Chart := Localization.Away d
def parameter : Chart d := algebraMap k[X] (Chart d) X

def fromParameter (r : A) (h : IsUnit (aeval r d)) : Chart d →ₐ[k] A :=
  IsLocalization.Away.liftAlgHom d h

@[simp] theorem fromParameter_parameter (r : A) (h : IsUnit (aeval r d)) :
    fromParameter d r h (parameter d) = r :=
  (IsLocalization.Away.lift_eq d h X).trans (aeval_X _)

theorem parameter_hom_ext {f g : Chart d →ₐ[k] A} (h : f (parameter d)=g (parameter d)) : f=g := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  apply Polynomial.ringHom_ext (fun a ↦ (f.commutes a).trans (g.commutes a).symm) h

end DimensionGrowth.RatioChart
