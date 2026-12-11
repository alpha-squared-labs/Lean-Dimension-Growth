/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollDivisors
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Polynomial.Nilpotent

/-! Reducedness of the actual two cover algebras in the classification for a spanning singular component.
On a nonzero-entry chart the Segre cover contributes a free invertible
parameter. On the symmetric chart one adjoins a square root of a unit.
The base ring may be reduced and reducible. -/

public noncomputable section
open Polynomial
namespace DimensionGrowth

/-- A split multiplicative-group chart over any reduced base is reduced. -/
theorem segreScroll_laurentReduced (R : Type*) [CommRing R] [IsReduced R] :
    IsReduced (Localization.Away (X : R[X])) := by
  let _ : IsReduced R[X] := ⟨fun P nil ↦ by
    ext i
    exact ((Polynomial.isNilpotent_iff.mp nil) i).eq_zero.trans (Polynomial.coeff_zero i).symm⟩
  exact isReduced_localizationPreserves (Submonoid.powers (X : R[X])) _ inferInstance

private theorem symmetricChart_quadraticReduced (R : Type*) [CommRing R] [IsReduced R]
    (a : R) (unit : IsUnit a) (two : IsUnit (2:R)) : IsReduced (QuadraticAlgebra R a 0) := by
  apply (isReduced_iff_pow_one_lt 2 one_lt_two).mpr
  intro z zero
  have real := congrArg QuadraticAlgebra.re zero
  have imag := congrArg QuadraticAlgebra.im zero
  simp only [pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.re_zero] at real
  simp only [pow_two,QuadraticAlgebra.im_mul,zero_mul,add_zero,QuadraticAlgebra.im_zero] at imag
  have cross : z.re*z.im=0 := two.mul_right_eq_zero.mp (by linear_combination imag)
  have re : z.re=0 := isNilpotent_iff_eq_zero.mp (show IsNilpotent z.re from ⟨4,by
    linear_combination z.re^2*real-a*z.re*z.im*cross⟩)
  have im : z.im=0 := isNilpotent_iff_eq_zero.mp (show IsNilpotent z.im from ⟨2,unit.mul_right_eq_zero.mp (by
    rw [re] at real
    linear_combination real)⟩)
  exact QuadraticAlgebra.ext re im

/-- Adjoining a square root of a unit over a reduced base with 2
invertible preserves reducedness. The resulting divisor may split. -/
theorem conicScroll_doubleCoverReduced (R : Type*) [CommRing R] [IsReduced R]
    (a : R) (unit : IsUnit a) (two : IsUnit (2:R)) : IsReduced (AdjoinRoot (X^2-C a)) := by
  let Q := QuadraticAlgebra R a 0
  let : IsReduced Q := symmetricChart_quadraticReduced R a unit two
  let W : R[X] := X^2-C a
  let ω : Q := QuadraticAlgebra.omega
  have root : W.eval₂ (Algebra.ofId R Q) ω=0 := by
    change (X^2-C a).eval₂ (algebraMap R (QuadraticAlgebra R a 0)) QuadraticAlgebra.omega=0
    rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,QuadraticAlgebra.omega_pow_two_eq_add,zero_smul,add_zero,
      ←Algebra.algebraMap_eq_smul_one,sub_self]
  let forward := AdjoinRoot.liftAlgHom W (Algebra.ofId R Q) ω root
  let x := AdjoinRoot.root W
  have sq : x*x=a • (1:AdjoinRoot W)+(0:R) • x := by
    have h := AdjoinRoot.eval₂_root W
    rw [zero_smul,add_zero,←Algebra.algebraMap_eq_smul_one,AdjoinRoot.algebraMap_eq]
    simpa only [x,W,eval₂_sub,eval₂_pow,eval₂_mul,eval₂_X,eval₂_C,sub_eq_zero,pow_two] using h
  let back : Q →ₐ[R] AdjoinRoot W := QuadraticAlgebra.lift ⟨x,sq⟩
  have inv : back.comp forward=AlgHom.id R (AdjoinRoot W) := by
    apply AdjoinRoot.algHom_ext
    simp [back,forward,ω,x,QuadraticAlgebra.lift]
  have left : Function.LeftInverse back forward := fun y ↦ DFunLike.congr_fun inv y
  exact isReduced_of_injective forward left.injective

end DimensionGrowth
