/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Polynomial.IsIntegral

/-! Reordering one frequency variable past the remaining vector coordinates. -/
public noncomputable section
namespace DimensionGrowth.Fourier
open MvPolynomial
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
variable (R : Type) [CommRing R] (m : ℕ)
local notation "V" n:arg A:arg => MvPolynomial (Fin n) A
local notation "W" n:arg A:arg => V n (V n A)

/-- Move the outer line variable into the coefficient ring of the vector polynomial. -/
@[expose] def blockLineEquiv : Polynomial (V m R) ≃ₐ[R] V m (Polynomial R) :=
  (optionEquivLeft R (Fin m)).symm.trans (optionEquivRight R (Fin m))

@[simp] theorem blockLineEquiv_X : blockLineEquiv R m Polynomial.X = MvPolynomial.C Polynomial.X := by
  simp [blockLineEquiv]

@[simp] theorem blockLineEquiv_C_X (i : Fin m) :
    blockLineEquiv R m (Polynomial.C (MvPolynomial.X i)) = MvPolynomial.X i := by simp [blockLineEquiv]

@[simp] theorem blockLineEquiv_C_C (r : R) :
    blockLineEquiv R m (Polynomial.C (MvPolynomial.C r)) = MvPolynomial.C (Polynomial.C r) := by simp [blockLineEquiv]

@[simp] theorem blockLineEquiv_C (p : V m R) :
    blockLineEquiv R m (Polynomial.C p) = MvPolynomial.map Polynomial.C p := by
  let f := (blockLineEquiv R m).toRingHom.comp Polynomial.C
  have h : f = MvPolynomial.map Polynomial.C := MvPolynomial.ringHom_ext
    (fun r => by simp [f]) (fun i => by simp [f])
  exact DFunLike.congr_fun h p

/-- Move the distinguished frequency past both of the remaining vector blocks. -/
@[expose] def blockPlaneEquiv : Polynomial (W m R) ≃+* W m (Polynomial R) :=
  (blockLineEquiv (V m R) m).toRingEquiv.trans (MvPolynomial.mapEquiv (Fin m) (blockLineEquiv R m).toRingEquiv)

@[simp] theorem blockPlaneEquiv_X : blockPlaneEquiv R m Polynomial.X = MvPolynomial.C (MvPolynomial.C Polynomial.X) := by
  simp [blockPlaneEquiv, MvPolynomial.mapEquiv_apply]

@[simp] theorem blockPlaneEquiv_C_X (i : Fin m) :
    blockPlaneEquiv R m (Polynomial.C (MvPolynomial.X i)) = MvPolynomial.X i := by
  simp [blockPlaneEquiv, MvPolynomial.mapEquiv_apply]

@[simp] theorem blockPlaneEquiv_C_C (p : V m R) :
    blockPlaneEquiv R m (Polynomial.C (MvPolynomial.C p)) = MvPolynomial.C (MvPolynomial.map Polynomial.C p) := by
  simp [blockPlaneEquiv,MvPolynomial.mapEquiv_apply]

/-- The dot product in polynomial coordinates, with frequency variables as coefficients. -/
@[expose] def blockPair : W m R := ∑ i : Fin m, MvPolynomial.X i * MvPolynomial.C (MvPolynomial.X i)

@[simp] theorem blockPlaneEquiv_pair : blockPlaneEquiv R m (Polynomial.C (blockPair R m)) = blockPair (Polynomial R) m := by
  simp only [blockPair,map_sum,map_mul,blockPlaneEquiv_C_X,blockPlaneEquiv_C_C,MvPolynomial.map_X]

/-- The input projection is unchanged by moving the distinguished frequency
from the outer polynomial ring into the parameters. -/
theorem blockPlaneEquiv_input :
    (blockPlaneEquiv R m).toRingHom.comp (Polynomial.mapRingHom (MvPolynomial.map (MvPolynomial.C : R →+* V m R))) =
      (MvPolynomial.map (MvPolynomial.C : Polynomial R →+* V m (Polynomial R))).comp (blockLineEquiv R m).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro p
    have h : (((blockPlaneEquiv R m).toRingHom.comp Polynomial.C).comp
        (MvPolynomial.map (MvPolynomial.C : R →+* V m R))) =
        (MvPolynomial.map (MvPolynomial.C : Polynomial R →+* V m (Polynomial R))).comp
          ((blockLineEquiv R m).toRingHom.comp Polynomial.C) := by
      apply MvPolynomial.ringHom_ext <;> intro x <;> simp
    simpa only [RingHom.comp_apply,Polynomial.coe_mapRingHom,Polynomial.map_C] using DFunLike.congr_fun h p
  · simp

/-- Reordering the variables also preserves pullback of a frequency polynomial. -/
theorem blockPlaneEquiv_frequency :
    (blockPlaneEquiv R m).toRingHom.comp (Polynomial.mapRingHom (MvPolynomial.C : V m R →+* W m R)) =
      (MvPolynomial.C : V m (Polynomial R) →+* W m (Polynomial R)).comp (blockLineEquiv R m).toRingHom := by
  apply Polynomial.ringHom_ext <;> simp

end DimensionGrowth.Fourier
