/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! The local contribution of a singular point to the normalization defect of an integral affine
curve in the classification for a spanning singular component. Distinct closed points contribute
independently, over any field. -/

public noncomputable section
open Module TensorProduct
namespace DimensionGrowth

/-- The dimension of a finite module over the coefficient field bounds the number of distinct maximal ideals in its support. -/
theorem affineDefect_supportCount {k R V : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V] [FiniteDimensional k V]
    {s : ℕ} (p : Fin s ↪ PrimeSpectrum R) (maximal : ∀ i, (p i).asIdeal.IsMaximal)
    (support : ∀ i, p i∈Module.support R V) : s≤finrank k V := by
  classical
  let I (i : Fin s) := (p i).asIdeal
  let W (i : Fin s) := (R ⧸ I i) ⊗[R] V
  let (i : Fin s) : (I i).IsMaximal := maximal i
  let : Module.Finite R V := Module.Finite.of_restrictScalars_finite k R V
  have neq : Pairwise (fun i j ↦ IsCoprime (I i) (I j)) := fun i j h ↦
    Ideal.isCoprime_of_isMaximal (fun e ↦ h (p.injective (PrimeSpectrum.ext e)))
  let f := (LinearMap.pi (fun i ↦ TensorProduct.mk R (R ⧸ I i) V 1)).restrictScalars k
  have onto : Function.Surjective f := Ideal.pi_tensorProductMk_quotient_surjective V I neq
  have bound := LinearMap.finrank_le_finrank_of_surjective (f:=f) onto
  let (i : Fin s) : Module.Finite k (W i) := Module.Finite.of_surjective
    ((LinearMap.proj (R:=k) i).comp f) ((Function.surjective_eval _).comp onto)
  have pos (i : Fin s) : 0 < finrank k (W i) := by
    let e : (R ⧸ I i) ≃ₐ[R] (I i).ResidueField := AlgEquiv.ofBijective (IsScalarTower.toAlgHom R _ _)
      (I i).bijective_algebraMap_quotient_residueField
    let E := e.toLinearEquiv.rTensor V
    apply finrank_pos_iff.mpr
    exact E.toEquiv.nontrivial_congr.mpr ((Module.mem_support_iff_nontrivial_residueField_tensorProduct _).mp (support i))
  change finrank k (∀ i,W i)≤_ at bound
  rw [Module.finrank_pi_fintype] at bound
  have count : (∑ _i : Fin s, (1:ℕ)) ≤ ∑ i,finrank k (W i) := Finset.sum_le_sum (fun i _ ↦ pos i)
  exact (by simpa using count : s ≤ ∑ i,finrank k (W i)).trans bound

abbrev affineNormalizationDefect (R : Type) [CommRing R] [IsDomain R] :=
  (integralClosure R (FractionRing R)) ⧸ (Algebra.linearMap R (integralClosure R (FractionRing R))).range

/-- A local integral element outside the local ring gives a nonzero stalk of the quotient of the integral closure by the original domain. -/
theorem nonnormal_mem_normalizationDefect {R : Type} [CommRing R] [IsDomain R]
    (p : PrimeSpectrum R) (bad : ¬ IsIntegrallyClosed (Localization.AtPrime p.asIdeal)) :
    p∈Module.support R (affineNormalizationDefect R) := by
  classical
  by_contra miss
  have clear := Module.notMem_support_iff'.mp miss
  apply bad
  apply (isIntegrallyClosed_iff (FractionRing R)).mpr
  intro x integral
  let F := FractionRing R
  let A := Localization.AtPrime p.asIdeal
  let N := integralClosure R F
  obtain ⟨m,hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.asIdeal.primeCompl x integral
  let z : N := ⟨m • x,hm⟩
  obtain ⟨r,hr,kills⟩ := clear (Submodule.Quotient.mk z)
  have cleared : r • z∈(Algebra.linearMap R N).range := (Submodule.Quotient.mk_eq_zero _).mp kills
  obtain ⟨a,ha⟩ := cleared
  let d : p.asIdeal.primeCompl := ⟨r*m,p.asIdeal.primeCompl.mul_mem hr m.property⟩
  have prod : algebraMap R F a=algebraMap R F (d:R)*x := by
    have h := congrArg (fun w : N ↦ (w:F)) ha
    change algebraMap R F a=r • (m • x) at h
    simpa only [d,Submonoid.smul_def,Algebra.smul_def,map_mul,mul_assoc] using h
  refine ⟨IsLocalization.mk' A a d,?_⟩
  have original := congrArg (algebraMap A F) (IsLocalization.mk'_spec A a d)
  simp only [map_mul,←IsScalarTower.algebraMap_apply] at original
  have nz : algebraMap R F (d:R)≠0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp (p.asIdeal.primeCompl_le_nonZeroDivisors d.property))
  exact mul_right_cancel₀ nz (original.trans (prod.trans (mul_comm ..)))

/-- A normal one-dimensional Noetherian local domain is regular. Thus every singular point of an integral affine curve occurs in this support. -/
theorem singularCurvePoint_mem_normalizationDefect {R : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.DimensionLEOne R] (p : PrimeSpectrum R)
    (singular : ¬ IsRegularLocalRing (Localization.AtPrime p.asIdeal)) :
    p∈Module.support R (affineNormalizationDefect R) := by
  apply nonnormal_mem_normalizationDefect
  intro normal
  apply singular
  let A := Localization.AtPrime p.asIdeal
  let : Ring.DimensionLEOne A := Ring.DimensionLEOne.localization A p.asIdeal.primeCompl_le_nonZeroDivisors
  let : IsDedekindDomain A := (isDedekindDomain_iff A (FractionRing A)).mpr
    ⟨inferInstance,inferInstance,inferInstance,(isIntegrallyClosed_iff (FractionRing A)).mp normal⟩
  let : IsPrincipalIdealRing A := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 1 3).mpr
    (show IsDedekindDomain A from inferInstance)
  infer_instance

/-- Distinct singular closed points of an affine curve contribute at
least one each to the dimension of the actual normalization quotient. -/
theorem singularCurve_normalizationDefectCount {k R : Type} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [IsNoetherianRing R] [Ring.DimensionLEOne R] [FiniteDimensional k (affineNormalizationDefect R)]
    {s : ℕ} (p : Fin s ↪ PrimeSpectrum R) (maximal : ∀ i,(p i).asIdeal.IsMaximal)
    (singular : ∀ i, ¬ IsRegularLocalRing (Localization.AtPrime (p i).asIdeal)) :
    s≤finrank k (affineNormalizationDefect R) :=
  affineDefect_supportCount p maximal fun i ↦ singularCurvePoint_mem_normalizationDefect _ (singular i)

end DimensionGrowth
