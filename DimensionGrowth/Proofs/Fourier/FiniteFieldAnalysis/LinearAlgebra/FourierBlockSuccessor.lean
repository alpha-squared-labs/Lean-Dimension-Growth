/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBlockCoordinates

/-! Separate the first input-frequency pair in the full dot product, keeping
track of the projections to the original input and frequency blocks. -/
public noncomputable section
namespace DimensionGrowth.Fourier
open MvPolynomial
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
variable (R : Type) [CommRing R] (m : ℕ)
local notation "V" n:arg A:arg => MvPolynomial (Fin n) A
local notation "W" n:arg A:arg => V n (V n A)
local notation "v" => V m R
local notation "w" => W m R
local notation "split" => finSuccEquiv R m

private theorem split_C {S : Type} [CommRing S] (s : S) :
    finSuccEquiv S m (MvPolynomial.C s) = Polynomial.C (MvPolynomial.C s) := by
  simp only [finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply]

private theorem inverse_C (s : Polynomial R) :
    (blockLineEquiv R m).symm (MvPolynomial.C s) = s.map MvPolynomial.C := by
  have h : (blockLineEquiv R m).toRingHom.comp (Polynomial.mapRingHom (MvPolynomial.C : R →+* (v))) =
      (MvPolynomial.C : Polynomial R →+* V m (Polynomial R)) := by
    apply Polynomial.ringHom_ext <;> simp
  apply (blockLineEquiv R m).symm_apply_eq.mpr
  exact (DFunLike.congr_fun h s).symm

private theorem inverse_X (i : Fin m) :
    (blockLineEquiv R m).symm (MvPolynomial.X i) = Polynomial.C (MvPolynomial.X i) :=
  (blockLineEquiv R m).symm_apply_eq.mpr (blockLineEquiv_C_X R m i).symm

/-- The coefficient ring after the first input variable has been separated. -/
@[expose] def blockSuccessorCoefficients : V m (V (m+1) R) ≃+* Polynomial (w) :=
  (MvPolynomial.mapEquiv (Fin m) (split).toRingEquiv).trans (blockLineEquiv (v) m).symm.toRingEquiv

/-- The full affine product is a polynomial Fourier plane over the remaining pairs. -/
@[expose] def blockSuccessorEquiv : W (m+1) R ≃+* Polynomial (Polynomial (w)) :=
  (finSuccEquiv (V (m+1) R) m).toRingEquiv.trans (Polynomial.mapEquiv (blockSuccessorCoefficients R m))

local notation "e" => blockSuccessorEquiv R m
@[simp] theorem blockSuccessorEquiv_C (p : V (m+1) R) :
    (e) (MvPolynomial.C p) = Polynomial.C (((split) p).map (MvPolynomial.C : (v) →+* (w))) := by
  simp [blockSuccessorEquiv,Polynomial.mapEquiv,split_C,blockSuccessorCoefficients,MvPolynomial.mapEquiv_apply,inverse_C]

@[simp] theorem blockSuccessorEquiv_X_zero : (e) (MvPolynomial.X 0) = Polynomial.X := by
  simp [blockSuccessorEquiv,Polynomial.mapEquiv,finSuccEquiv_X_zero]

@[simp] theorem blockSuccessorEquiv_X_succ (i : Fin m) :
    (e) (MvPolynomial.X i.succ) = Polynomial.C (Polynomial.C (MvPolynomial.X i)) := by
  simp [blockSuccessorEquiv,Polynomial.mapEquiv,finSuccEquiv_X_succ,blockSuccessorCoefficients,MvPolynomial.mapEquiv_apply,inverse_X]

/-- The full dot product splits into the product of the distinguished
variables plus the dot product of the remaining coordinates. -/
theorem blockSuccessorEquiv_pair : (e) (blockPair R (m+1)) =
    Polynomial.X * Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C (blockPair R m)) := by
  simp only [blockPair,Fin.sum_univ_succ,map_add,map_sum,map_mul,blockSuccessorEquiv_X_zero,
    blockSuccessorEquiv_X_succ,blockSuccessorEquiv_C,finSuccEquiv_X_zero,finSuccEquiv_X_succ,
    Polynomial.map_X,Polynomial.map_C]

/-- The first input projection followed by splitting agrees with the
parameter-extended input projection used for one-coordinate integration. -/
theorem blockSuccessorEquiv_input :
    (e).toRingHom.comp (MvPolynomial.map (MvPolynomial.C : R →+* V (m+1) R)) =
      (Polynomial.mapRingHom (Polynomial.C : (w) →+* Polynomial (w))).comp
        ((Polynomial.mapRingHom (MvPolynomial.map (MvPolynomial.C : R →+* (v)))).comp (split).toRingHom) := by
  apply MvPolynomial.ringHom_ext
  · intro s
    simp [split_C]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [finSuccEquiv_X_zero,finSuccEquiv_X_succ]

/-- The frequency projection of the split plane, after moving its first
frequency into the coefficient ring. -/
theorem blockSuccessorEquiv_frequency (p : V (m+1) R) :
    (e) (MvPolynomial.C p) = Polynomial.C ((blockPlaneEquiv R m).symm
      (MvPolynomial.C (blockLineEquiv R m ((split) p)))) := by
  rw [blockSuccessorEquiv_C]
  congr 1
  apply (blockPlaneEquiv R m).injective
  rw [RingEquiv.apply_symm_apply]
  exact DFunLike.congr_fun (blockPlaneEquiv_frequency R m) ((split) p)

end DimensionGrowth.Fourier
