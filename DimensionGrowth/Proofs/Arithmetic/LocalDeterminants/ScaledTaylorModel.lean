/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.OrdinaryScaledBoundary
import Mathlib.RingTheory.DedekindDomain.Dvr

/-! Divide the tangent part of the global Taylor equation at the chosen
prime. A single multiplier outside the prime clears all local denominators.
The equation and both Taylor forms remain in the original frame. -/

@[expose] public noncomputable section
open NumberField MvPolynomial IsLocalRing
open scoped Classical
namespace DimensionGrowth

/-- A polynomial vanishing coefficientwise modulo P is divisible by a
uniformizer at P after multiplication by one integer outside P. P may
be nonprincipal. -/
theorem primeDenominator_polynomial {O k : Type*} [CommRing O] [IsDedekindDomain O] [Field k]
    (red : O →+* k) (π : O) (zero : red π = 0) (simple : π ∉ (RingHom.ker red)^2)
    {n : ℕ} (f : Poly O n) (vanishes : map red f = 0) :
    ∃ t ∉ RingHom.ker red, ∃ g : Poly O n, C t*f = C π*g := by
  let P := RingHom.ker red
  let : P.IsPrime := RingHom.ker_isPrime red
  have nP : P ≠ ⊥ := fun h ↦ simple ((Ideal.mem_bot.mp (h ▸ (show π ∈ P from zero))) ▸ (P^2).zero_mem)
  let : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance nP
  let R := Localization.AtPrime P
  let φ := algebraMap O R
  let : IsDiscreteValuationRing R := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O nP R
  have parameter : Prime (φ π) := by
    apply dvr_prime_of_mem_not_mem_sq ((IsLocalization.AtPrime.to_map_mem_maximal_iff R P _).mpr zero)
    intro h
    apply simple
    rw [← IsLocalization.AtPrime.under_maximalIdeal_pow P R 2]
    exact h
  have divides (m : f.support) : φ π ∣ φ (f.coeff m.val) := by
    rw [← Ideal.mem_span_singleton,← parameter.irreducible.maximalIdeal_eq]
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff R P _).mpr
    change red (f.coeff m.val) = 0
    rw [← coeff_map,vanishes]; rfl
  choose v hv using divides
  obtain ⟨t,clear⟩ := IsLocalization.exist_integer_multiples_of_finite P.primeCompl v
  choose w hw using clear
  refine ⟨t.val,t.property,?_⟩
  apply (C_dvd_iff_dvd_coeff π _).mpr
  intro m
  rw [coeff_C_mul]
  by_cases hm : m ∈ f.support
  · let i : f.support := ⟨m,hm⟩
    refine ⟨w i,(IsLocalization.injective R P.primeCompl_le_nonZeroDivisors) ?_⟩
    have hc : φ (w i) = φ t.val*v i := by simpa only [Algebra.smul_def] using hw i
    rw [map_mul,map_mul,hc,show φ (f.coeff m) = φ π*v i from hv i]
    ring
  · simp [notMem_support_iff.mp hm]

/-- The global translated Taylor equation in the coordinates x = a + ρAZ,
with one common nonzero scalar ρ already removed. -/
def scaledTaylorEquation {K : Type} [Field K] [NumberField K] (A : Matrix (Fin 3) (Fin 3) (Integers K))
    (ρ : K) (l q c : Poly (Integers K) 3) : Poly K 4 :=
  let φ := map (σ := Fin 4) (algebraMap (Integers K) K)
  X 0^2*φ (scaledTail A l)+C ρ*X 0*φ (scaledTail A q)+C ρ^2*φ (scaledTail A c)

/-- Construct the integral model used by the global depth theorem from
the undivided Taylor equation. The scale ρ may have denominators away
from P. Both changes of Taylor coefficients are by units at P. -/
theorem scaledTaylor_integralModel {K k : Type} [Field K] [NumberField K] [Field k]
    (red : Integers K →+* k) (π b : Integers K) (zero : red π = 0)
    (simple : π ∉ (RingHom.ker red)^2) (ub : red b ≠ 0) (ρ : K) (scale : (b:K)*ρ = π)
    (A : Matrix (Fin 3) (Fin 3) (Integers K)) (l q c : Poly (Integers K) 3)
    (tangent : map red (scaledTail A l) = 0) (I : Ideal (Poly K 4))
    (equation : scaledTaylorEquation A ρ l q c ∈ I) :
    ∃ (s t : Integers K) (L : Poly (Integers K) 4), red s ≠ 0 ∧ red t ≠ 0 ∧
      map (algebraMap (Integers K) K) (scaledBoundaryEquation A π L (C s*q) (C t*c)) ∈ I := by
  obtain ⟨t,ut,D,div⟩ := primeDenominator_polynomial red π zero simple _ tangent
  refine ⟨t*b,t,C (b^2)*D,(map_mul red t b) ▸ mul_ne_zero ut ub,ut,?_⟩
  let φ := algebraMap (Integers K) K
  let f := map (σ := Fin 4) φ
  have div' : C (φ π)*f D = C (φ t)*f (scaledTail A l) := by
    simpa only [f,map_mul,map_C] using (congrArg f div).symm
  have scaled : (C (φ b) : Poly K 4)*C ρ = C (φ π) := (map_mul C _ _).symm.trans (congrArg C scale)
  have units (a : Integers K) (v : Poly (Integers K) 3) :
      scaledTail A (C a*v) = C a*scaledTail A v := by simp [scaledTail]
  have con (a : Integers K) : scaledTail A (C a) = C a := by simp [scaledTail]
  let H := scaledBoundaryEquation A π (C (b^2)*D) (C (t*b)*q) (C t*c)
  have eq : C (φ π)*f H = C (φ t)*C (φ b)^2*scaledTaylorEquation A ρ l q c := by
    simp only [H,scaledBoundaryEquation,scaledTaylorEquation,units,con,map_add,map_mul,map_pow,map_X,map_C,
      show algebraMap (Integers K) K = φ from rfl,f]
    linear_combination (X 0)^2*C (φ b)^2*div' +
      (C (φ t)*C (φ b)*X 0* f (scaledTail A q) +
        C (φ t)*(C (φ π)+C (φ b)*C ρ)*f (scaledTail A c))*(-scaled)
  have nπ : π ≠ 0 := fun z ↦ simple (z ▸ (RingHom.ker red ^ 2).zero_mem)
  have unit : IsUnit (C (φ π) : Poly K 4) := (isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff φ (IsFractionRing.injective (Integers K) K)).mpr nπ)).map C
  exact (I.unit_mul_mem_iff_mem unit).mp (eq ▸ I.mul_mem_left _ equation)

end DimensionGrowth
