/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticFullTorsionAlgebra
public import Mathlib.RingTheory.TensorProduct.Pi

/-! Base change of the finite algebras representing the elliptic torsion
charts. The primitive layers remember the two affine coordinates. -/

@[expose] public noncomputable section
open Polynomial
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open scoped TensorProduct Classical
namespace DimensionGrowth.EllipticHalving

section Adjoin
variable {R S A A' : Type} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing A] [Algebra R A] [CommRing A'] [Algebra S A']
  (g : S ⊗[R] A ≃ₐ[S] A')
local notation "ι" => (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A)
def baseChartRingMap : A →+* A' := g.toRingEquiv.toRingHom.comp (ι).toRingHom

variable (P : A[X]) (Q : A'[X]) (eq : P.map (baseChartRingMap g) = Q)

def adjoinChartEquiv : S ⊗[R] AdjoinRoot P ≃ₐ[S] AdjoinRoot Q :=
  let P' := P.map (ι).toRingHom
  (AdjoinRoot.tensorAlgEquiv P P' rfl).trans (AdjoinRoot.mapAlgEquiv g P' Q
    (by change Associated ((P.map (ι).toRingHom).map g.toRingEquiv.toRingHom) Q
        rw [Polynomial.map_map]
        change Associated (P.map (baseChartRingMap g)) Q
        rw [eq]))

@[simp] theorem adjoinChartEquiv_root :
    baseChartRingMap (adjoinChartEquiv g P Q eq) (AdjoinRoot.root P) = AdjoinRoot.root Q := by
  let P' := P.map (ι).toRingHom
  have dv : Q ∣ P'.map g.toRingEquiv.toRingHom := by
    rw [show P'.map g.toRingEquiv.toRingHom = P.map (baseChartRingMap g) from Polynomial.map_map .., eq]
  let f := AdjoinRoot.map g.toRingEquiv.toRingHom P' Q dv
  exact (congrArg f (AdjoinRoot.tensorAlgEquiv_root P P' rfl)).trans (AdjoinRoot.map_root _ _ _ _)

@[simp] theorem adjoinChartEquiv_of (x : A) :
    baseChartRingMap (adjoinChartEquiv g P Q eq) (AdjoinRoot.of P x) =
      AdjoinRoot.of Q (baseChartRingMap g x) := by
  let P' := P.map (ι).toRingHom
  have dv : Q ∣ P'.map g.toRingEquiv.toRingHom := by
    rw [show P'.map g.toRingEquiv.toRingHom = P.map (baseChartRingMap g) from Polynomial.map_map .., eq]
  let f := AdjoinRoot.map g.toRingEquiv.toRingHom P' Q dv
  exact (congrArg f (AdjoinRoot.tensorAlgEquiv_of P P' rfl (x := x))).trans (AdjoinRoot.map_of _ _ _ _ _)

theorem baseChartRingMap_algebraMap (r : R) :
    baseChartRingMap g (algebraMap R A r) = algebraMap S A' (algebraMap R S r) := by
  change g ((ι) (algebraMap R A r)) = _
  rw [(ι).commutes, IsScalarTower.algebraMap_apply R S (S ⊗[R] A), g.commutes]

end Adjoin

variable {R S : Type} [CommRing R] [Nontrivial R] [CommRing S] [Nontrivial S] [Algebra R S]
  (a b c i : R) (half : 2*i=1) (smooth : (curve a b c).IsElliptic)
local notation "j" => algebraMap R S
local notation "W" => curve (j a) (j b) (j c)

include smooth in
omit [Nontrivial R] [Nontrivial S] in
theorem baseChart_smooth : (W).IsElliptic := by rw [← map_curve]; infer_instance
include half in
omit [Nontrivial R] [Nontrivial S] in
theorem baseChart_half : 2 * j i = 1 := by simpa only [map_mul,map_ofNat,map_one] using congrArg j half

local notation "hs" => baseChart_smooth (S := S) a b c smooth
local notation "hi" => baseChart_half (S := S) i half
local notation "L" => tower a b c i half smooth
local notation "M" => tower (j a) (j b) (j c) (j i) hi hs

structure PrimitiveBaseChart (n : ℕ) where
  equiv : S ⊗[R] (L n).Carrier ≃ₐ[S] (M n).Carrier
  x_eq : baseChartRingMap equiv (L n).x = (M n).x
  y_eq : baseChartRingMap equiv (L n).y = (M n).y

omit [Nontrivial R] [Nontrivial S] [Algebra R S] in
theorem cubic_map (p : R →+* S) : (cubic a b c).map p = cubic (p a) (p b) (p c) := by
  simp [cubic]

omit [Nontrivial R] [Nontrivial S] [Algebra R S] in
theorem tangent_map (p : R →+* S) (u v : R) :
    (tangent a b u v).map p = tangent (p a) (p b) (p u) (p v) := by
  simp [tangent,map_ofNat]

def primitiveBaseChart : (n : ℕ) → PrimitiveBaseChart (S := S) a b c i half smooth n
  | 0 => by
    let g := Algebra.TensorProduct.rid R S S
    have base : baseChartRingMap g = j := RingHom.ext fun r ↦ baseChartRingMap_algebraMap g r
    let P := cubic a b c
    let Q := cubic (j a) (j b) (j c)
    have eq : P.map (baseChartRingMap g) = Q := by rw [base]; exact cubic_map a b c j
    let f := adjoinChartEquiv g P Q eq
    exact ⟨f,adjoinChartEquiv_root g P Q eq,(baseChartRingMap f).map_zero⟩
  | n+1 => by
    let prev := primitiveBaseChart n
    let g := prev.equiv
    let u := baseChartRingMap g
    let P := tangent (algebraMap R (L n).Carrier a) (algebraMap R (L n).Carrier b) (L n).x (L n).y
    let Q := tangent (algebraMap S (M n).Carrier (j a)) (algebraMap S (M n).Carrier (j b)) (M n).x (M n).y
    have pol : P.map u = Q := by
      change (tangent _ _ _ _).map (baseChartRingMap prev.equiv) = tangent _ _ _ _
      rw [tangent_map, baseChartRingMap_algebraMap, baseChartRingMap_algebraMap, prev.x_eq, prev.y_eq]
    let f := adjoinChartEquiv g P Q pol
    let v := baseChartRingMap f
    let dx := AdjoinRoot.of P (algebraMap R (L n).Carrier i) *
      (AdjoinRoot.root P ^ 2 - (3 * AdjoinRoot.of P (L n).x + AdjoinRoot.of P (algebraMap R (L n).Carrier a)))
    let dy := AdjoinRoot.of Q (algebraMap S (M n).Carrier (j i)) *
      (AdjoinRoot.root Q ^ 2 - (3 * AdjoinRoot.of Q (M n).x + AdjoinRoot.of Q (algebraMap S (M n).Carrier (j a))))
    have delta : v dx = dy := by
      dsimp only [dx,dy]
      simp only [v, f, map_mul,map_sub,map_pow,map_ofNat,map_add,adjoinChartEquiv_root,adjoinChartEquiv_of,
        baseChartRingMap_algebraMap, prev.x_eq, g]
    refine ⟨f,?_,?_⟩
    · change v (AdjoinRoot.of P (L n).x + dx) = AdjoinRoot.of Q (M n).x + dy
      rw [map_add, delta, show v (AdjoinRoot.of P (L n).x) = AdjoinRoot.of Q (M n).x by
        rw [show v (AdjoinRoot.of P (L n).x) = _ from adjoinChartEquiv_of g P Q pol _, prev.x_eq]]
    · change v (AdjoinRoot.root P * dx - AdjoinRoot.of P (L n).y) = AdjoinRoot.root Q * dy - AdjoinRoot.of Q (M n).y
      rw [map_sub,map_mul,adjoinChartEquiv_root g P Q pol,delta,adjoinChartEquiv_of g P Q pol,prev.y_eq]

local notation "B" => fullAlgebra a b c i half smooth
local notation "C" => fullAlgebra (j a) (j b) (j c) (j i) hi hs

/-- All torsion, including the identity component, commutes with extension
of the coefficient ring. The equivalence restricts to the coordinate
comparison on each primitive component. -/
def fullAlgebraBaseChart : (n : ℕ) → S ⊗[R] B n ≃ₐ[S] C n
  | 0 => Algebra.TensorProduct.rid R S S
  | n+1 => (Algebra.TensorProduct.prodRight R S S (B n) (L n).Carrier).trans
      ((fullAlgebraBaseChart n).prodCongr (primitiveBaseChart (S := S) a b c i half smooth n).equiv)

end DimensionGrowth.EllipticHalving
