/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveFiniteEtaleParameterChart
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.RingHom.Etale

/-! A single nonzero polynomial cuts out a finite étale chart for a
generically separable affine curve parameter, even when the parameter
map is not finite on the original affine chart. -/

@[expose] public noncomputable section
open scoped TensorProduct
namespace DimensionGrowth.CurveInterpolation
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable {R A : Type} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
  [Algebra R A] [Algebra.FiniteType R A] [Algebra.IsAlgebraic R A]

omit [IsDomain A] in
/-- After inverting a common denominator, all algebra generators are integral
over the localized base. Any multiple of the denominator works. -/
theorem genericallyAlgebraic_finiteAfterLocalization :
    ∃ v : R, v ≠ 0 ∧ ∀ f : R, v ∣ f →
      Module.Finite (Localization.Away f) (Localization.Away f ⊗[R] A) := by
  classical
  obtain ⟨s,gen⟩ := Algebra.FiniteType.out (R := R) (A := A)
  obtain ⟨v,nv,int⟩ := Algebra.IsAlgebraic.exists_integral_multiples (R := R) s
  refine ⟨v,nv,?_⟩
  intro f divides
  let L := Localization.Away f
  let B := L ⊗[R] A
  let j : A →ₐ[R] B := Algebra.TensorProduct.includeRight
  have unit : IsUnit (algebraMap R L v) :=
    isUnit_of_dvd_unit (map_dvd (algebraMap R L) divides) (IsLocalization.Away.algebraMap_isUnit f)
  have ints (x : A) (hx : x ∈ s) : IsIntegral L (j x) := by
    obtain ⟨u,hu⟩ := unit
    have h : IsIntegral L (j (v • x)) := ((int x hx).map j).tower_top
    have scaled : j (v • x) = (u : L) • j x := by
      rw [hu,show j (v • x) = v • j x from j.toLinearMap.map_smul v x,IsScalarTower.algebraMap_smul]
    rw [scaled] at h
    simpa only [smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul] using h.smul (↑u⁻¹ : L)
  have span := Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := L) (s : Set A) gen
  have fg := fg_adjoin_of_finite (R := L) (s.finite_toSet.image (fun x ↦ (1 : L) ⊗ₜ[R] x))
    (fun _ ⟨x,hx,eq⟩ ↦ eq ▸ ints x hx)
  exact ⟨by simpa only [span,Algebra.top_toSubmodule] using fg⟩

/-- A whole principal open of the base has finite étale preimage contained
in the prescribed nonempty principal open of the source. -/
theorem genericallySeparable_finiteEtaleInside [IsNoetherianRing R]
    [Module.IsTorsionFree R A] [Algebra.IsSeparable (FractionRing R) (FractionRing A)]
    (seed : A) (nonzero : seed ≠ 0) :
    ∃ f : R, f ≠ 0 ∧ seed ∣ algebraMap R A f ∧
      Module.Finite (Localization.Away f) (Localization.Away f ⊗[R] A) ∧
      Algebra.Etale (Localization.Away f) (Localization.Away f ⊗[R] A) := by
  let P := (⊥ : Ideal A)
  have : IsFractionRing A (Localization.AtPrime P) := by
    simpa [P,Ideal.primeCompl_bot] using Localization.isLocalization (M := P.primeCompl)
  have : Algebra.FormallyEtale R (FractionRing R) := .of_isLocalization (nonZeroDivisors R)
  have : Algebra.FormallyEtale (FractionRing R) (FractionRing A) := .of_isSeparable ..
  have : Algebra.FormallyEtale R (FractionRing A) := .comp R (FractionRing R) _
  have : Algebra.IsEtaleAt R P := .of_equiv
    ((IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A) (Localization.AtPrime P)).restrictScalars R)
  have : Algebra.FinitePresentation R A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨a,ha,chart⟩ := Algebra.exists_etale_of_isEtaleAt (R := R) P
  obtain ⟨u,nu,div⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) (a*seed)).exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (show a ≠ 0 from ha) nonzero))
  obtain ⟨v,nv,finite⟩ := genericallyAlgebraic_finiteAfterLocalization (R := R) (A := A)
  let f := u*v
  have du : algebraMap R A u ∣ algebraMap R A f := map_dvd _ (dvd_mul_right u v)
  refine ⟨f,mul_ne_zero nu nv,(dvd_mul_left seed a).trans (div.trans du),finite f (dvd_mul_left v u),?_⟩
  have part : PrimeSpectrum.basicOpen (algebraMap R A f) ≤ PrimeSpectrum.basicOpen a := by
    obtain ⟨b,hb⟩ := (dvd_mul_right a seed).trans div
    rw [show algebraMap R A f = a*(b*algebraMap R A v) by rw [map_mul,hb,mul_assoc]]
    exact PrimeSpectrum.basicOpen_mul_le_left ..
  have : Algebra.Etale R (Localization.Away (algebraMap R A f)) :=
    Algebra.basicOpen_subset_etaleLocus_iff_etale.mp (fun q hq ↦
      (Algebra.basicOpen_subset_etaleLocus_iff_etale.mpr chart) (part hq))
  let e := (IsLocalization.Away.tensorRightEquiv (R := R) (A := Localization.Away f) A (r := f)).symm
  have : Algebra.Etale R (Localization.Away f ⊗[R] A) := .of_equiv (e.restrictScalars R)
  exact Algebra.Etale.of_restrictScalars R _ _

/-- Shrinking the base alone makes the entire source finite and étale.
The source is exactly the preimage of the surviving principal open. -/
theorem genericallySeparable_finiteEtaleAfterLocalization [IsNoetherianRing R]
    [Module.IsTorsionFree R A] [Algebra.IsSeparable (FractionRing R) (FractionRing A)] :
    ∃ f : R, f ≠ 0 ∧
      Module.Finite (Localization.Away f) (Localization.Away f ⊗[R] A) ∧
      Algebra.Etale (Localization.Away f) (Localization.Away f ⊗[R] A) := by
  obtain ⟨f,nz,_,finite,etale⟩ := genericallySeparable_finiteEtaleInside (R := R) (1 : A) one_ne_zero
  exact ⟨f,nz,finite,etale⟩

end DimensionGrowth.CurveInterpolation
