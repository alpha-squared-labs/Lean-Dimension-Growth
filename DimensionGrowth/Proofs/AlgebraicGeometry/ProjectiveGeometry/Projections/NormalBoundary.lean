/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.IntegralClosure.GoingDown

/-! Divisibility of the quadratic Taylor term on a normal affine chart in the strong
coefficient-height cutoff. -/

public noncomputable section
open scoped nonZeroDivisors
namespace DimensionGrowth

private theorem quotient_annihilator {R : Type*} [CommRing R] (π b s : R) :
    s ∈ (⊥ : Submodule R (R ⧸ Ideal.span {π})).colon {Ideal.Quotient.mk _ b} ↔ π ∣ s*b := by
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
  change Ideal.Quotient.mk (Ideal.span {π}) (s*b) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- A principal divisor on a Noetherian normal domain has no embedded
associated primes. We give the principal-ideal argument for precisely the
coefficient ring used on the normalized model. -/
theorem normal_principal_associated_minimal {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] {π : R} (hπ : π ≠ 0) (P : Ideal R)
    (hP : IsAssociatedPrime P (R ⧸ Ideal.span {π})) : P ∈ (Ideal.span {π}).minimalPrimes := by
  obtain ⟨hp, y, hy⟩ := isAssociatedPrime_iff.mp hP
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  have mem (s : R) : s ∈ P ↔ π ∣ s*b := by rw [hy]; exact quotient_annihilator π b s
  have hπP : π ∈ P := (mem π).mpr (dvd_mul_right ..)
  have hb : ¬π ∣ b := fun h ↦ hp.ne_top ((Ideal.eq_top_iff_one _).mpr ((mem 1).mpr (by simpa using h)))
  let K := FractionRing R
  let f := algebraMap R K
  let z := f b / f π
  have hf : f π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hπ
  have mult {s v : R} (h : s*b = π*v) : f v = f s*z := by
    change f v = f s * (f b / f π)
    rw [mul_div_assoc', eq_div_iff hf, ← map_mul, ← map_mul, h, mul_comm]
  -- If multiplication by b/π preserved P, π would clear all its powers.
  obtain ⟨s, hs, t, hst, ht⟩ : ∃ s ∈ P, ∃ t : R, s*b = π*t ∧ t ∉ P := by
    by_contra! h
    have powers (n : ℕ) : ∃ v ∈ P, f v = f π * z^n := by
      induction n with
      | zero => exact ⟨π, hπP, by simp⟩
      | succ n ih =>
        obtain ⟨s, hs, he⟩ := ih
        obtain ⟨t, ht⟩ := (mem s).mp hs
        exact ⟨t, h s hs t ht, by rw [mult ht, he, pow_succ, mul_assoc]⟩
    have hint : IsAlmostIntegral R z := by
      refine ⟨π, mem_nonZeroDivisors_of_ne_zero hπ, fun n ↦ ?_⟩
      obtain ⟨v, -, hv⟩ := powers n
      exact ⟨v, by simpa only [Algebra.smul_def] using hv⟩
    obtain ⟨v, hv⟩ := (isIntegrallyClosed_iff K).mp inferInstance hint.isIntegral
    have eq := (eq_div_iff hf).mp hv
    apply hb
    exact ⟨v, by apply (IsFractionRing.injective R K); simpa only [map_mul, mul_comm] using eq.symm⟩
  -- t is a unit at P; the identity t*y = s*(y*b/π) makes P minimal over (s).
  have hsmin : P ∈ (Ideal.span {s}).minimalPrimes := by
    refine ⟨⟨hp, (Ideal.span_singleton_le_iff_mem _).mpr hs⟩, ?_⟩
    intro Q hQ hQP y hyP
    obtain ⟨v, hv⟩ := (mem y).mp hyP
    have he : t*y = s*v := by
      apply mul_left_cancel₀ hπ
      calc π*(t*y) = (s*b)*y := by rw [hst, mul_assoc]
           _ = s*(y*b) := by ring
           _ = π*(s*v) := by rw [hv]; ring
    have hyQ : t*y ∈ Q := he ▸ Q.mul_mem_right _ (hQ.2 (Ideal.mem_span_singleton_self s))
    exact (hQ.1.mem_or_mem hyQ).resolve_left (fun htQ ↦ ht (hQP htQ))
  have hheight := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hsmin
  let : P.FiniteHeight := ⟨Or.inr (ne_top_of_le_ne_top (by simp) hheight)⟩
  exact Ideal.mem_minimalPrimes_of_height_le ((Ideal.span_singleton_le_iff_mem _).mpr hπP)
    (hheight.trans (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hπ)))

/-- On a normal affine chart, if the hyperplane coordinate misses the
generic point of every vertical component, the relation `x₀*a = π*c`
implies that `a/π` is regular on the entire chart. Vertical multiplicities
and intersections between components are allowed. -/
theorem normalBoundary_divisibility {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] {π x₀ a c : R} (hπ : π ≠ 0)
    (hvertical : ∀ P ∈ (Ideal.span {π}).minimalPrimes, x₀ ∉ P)
    (he : x₀*a = π*c) : π ∣ a := by
  by_contra hn
  let I := Ideal.span {π}
  have hq : Ideal.Quotient.mk I a ≠ 0 := fun hz ↦ hn (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  obtain ⟨P, hp, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hq
  exact hvertical P (normal_principal_associated_minimal hπ P hp)
    (hle ((quotient_annihilator π a x₀).mpr ⟨c, he⟩))

/-- A quotient integral on the normalization specializes to an actual
multiple of the denominator in any target normal domain where that
denominator is nonzero. The specialization may have a nonzero kernel.
A scaled monic equation avoids choosing a lift of the point. -/
theorem integralBoundary_specialize {A N D : Type*} [CommRing A] [CommRing N] [Algebra A N]
    [CommRing D] [IsDomain D] [IsIntegrallyClosed D] (inj : Function.Injective (algebraMap A N))
    (f : A →+* D) {π a : A} (hπ : f π ≠ 0) {d : N} (hd : IsIntegral A d)
    (ha : algebraMap A N a = algebraMap A N π * d) : f π ∣ f a := by
  obtain ⟨p, hmon, hroot⟩ := hd
  have scaled : (p.scaleRoots π).eval a = 0 := by
    apply inj
    rw [map_zero, ← Polynomial.eval₂_hom, ha, Polynomial.scaleRoots_eval₂_mul]
    rw [show p.eval₂ (algebraMap A N) d = 0 from hroot, mul_zero]
  let K := FractionRing D
  let g := algebraMap D K
  let F := g.comp f
  let z := F a / F π
  have hF : F π ≠ 0 := (map_ne_zero_iff g (IsFractionRing.injective D K)).mpr hπ
  have hz : F π*z = F a := (mul_comm _ _).trans (div_mul_cancel₀ _ hF)
  have hscaled : (p.scaleRoots π).eval₂ F (F π*z) = 0 := by
    rw [hz, Polynomial.eval₂_hom, scaled, map_zero]
  rw [Polynomial.scaleRoots_eval₂_mul] at hscaled
  have hint : IsIntegral D z := by
    refine ⟨p.map f, hmon.map f, ?_⟩
    rw [Polynomial.eval₂_map]
    exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero _ hF)
  obtain ⟨t, ht⟩ := (isIntegrallyClosed_iff K).mp inferInstance hint
  refine ⟨t, IsFractionRing.injective D K ?_⟩
  change F a = g (f π*t)
  rw [map_mul, ht]
  exact hz.symm

/-- Apply the normal-chart calculation at a possibly ramified point of
the original model. Only the normalized chart must avoid vertical components
in the hyperplane at infinity. -/
theorem normalizedBoundary_specialize {A N D : Type*} [CommRing A] [CommRing N] [IsDomain N]
    [IsNoetherianRing N] [IsIntegrallyClosed N] [Algebra A N] [Algebra.IsIntegral A N]
    [CommRing D] [IsDomain D] [IsIntegrallyClosed D] (inj : Function.Injective (algebraMap A N))
    (f : A →+* D) {π x₀ a c : A} (hπ : f π ≠ 0)
    (hvertical : ∀ P ∈ (Ideal.span {algebraMap A N π}).minimalPrimes, algebraMap A N x₀ ∉ P)
    (he : x₀*a = π*c) : f π ∣ f a := by
  obtain ⟨d, hd⟩ := normalBoundary_divisibility
    (π := algebraMap A N π) (fun hz ↦ hπ (by rw [(map_eq_zero_iff _ inj).mp hz, map_zero]))
    hvertical (by simpa only [map_mul] using congrArg (algebraMap A N) he)
  exact integralBoundary_specialize inj f hπ (Algebra.IsIntegral.isIntegral d) hd

/-- For a finite projection, going down puts every vertical component of
the normalization over the original prime divisor in the base. -/
theorem verticalPrime_under {B N : Type*} [CommRing B] [CommRing N] [Algebra B N]
    [Algebra.HasGoingDown B N] {π : B} (hπ : (Ideal.span {π}).IsPrime)
    (P : Ideal N) (hP : P ∈ (Ideal.span {algebraMap B N π}).minimalPrimes) :
    P.under B = Ideal.span {π} := by
  let : P.IsPrime := hP.isPrime
  have hle : Ideal.span {π} ≤ P.under B :=
    (Ideal.span_singleton_le_iff_mem _).mpr (hP.le (Ideal.mem_span_singleton_self _))
  obtain ⟨Q, hQP, hQ, hlies⟩ := Ideal.exists_ideal_le_liesOver_of_le (q := P.under B) P hle
  have hmem : algebraMap B N π ∈ Q := by
    change π ∈ Q.under B
    rw [← Q.over_def (Ideal.span {π})]
    exact Ideal.mem_span_singleton_self _
  have he : P = Q := le_antisymm (hP.2 ⟨hQ, (Ideal.span_singleton_le_iff_mem _).mpr hmem⟩ hQP) hQP
  exact he ▸ (Q.over_def _).symm

/-- In characteristic zero the normalization of a faithful finite projection
is finite over its Noetherian normal base. If the first projection coordinate
is outside the prime divisor (π), the surface identity forces π-divisibility
at every specialization to a normal domain. -/
theorem finiteProjectionBoundary_specialize {B A D : Type*} [CommRing B] [IsDomain B] [CharZero B]
    [IsNoetherianRing B] [IsIntegrallyClosed B] [CommRing A] [IsDomain A] [Algebra B A]
    [Module.IsTorsionFree B A] [Module.Finite B A] [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    (f : A →+* D) {x π : B} (hπ : Prime π) (hx : ¬π ∣ x)
    {a c : A} (he : algebraMap B A x * a = algebraMap B A π * c)
    (hf : f (algebraMap B A π) ≠ 0) : f (algebraMap B A π) ∣ f a := by
  let K := FractionRing B
  let L := FractionRing A
  let : Algebra K L := FractionRing.liftAlgebra B L
  let N := integralClosure B L
  let : IsNoetherianRing N := IsIntegralClosure.isNoetherianRing B K L N
  let : IsIntegrallyClosed N := integralClosure.isIntegrallyClosedOfFiniteExtension K
  let u (y : A) : N := ⟨algebraMap A L y,
    (Algebra.IsIntegral.isIntegral (R := B) y).map (IsScalarTower.toAlgHom B A L)⟩
  have hvertical (P : Ideal N) (hp : P ∈ (Ideal.span {algebraMap B N π}).minimalPrimes) :
      algebraMap B N x ∉ P := by
    change x ∉ P.under B
    rw [verticalPrime_under ((Ideal.span_singleton_prime hπ.ne_zero).mpr hπ) P hp,
      Ideal.mem_span_singleton]
    exact hx
  have heN : algebraMap B N x * u a = algebraMap B N π * u c := by
    apply Subtype.ext
    simpa only [map_mul, Subalgebra.coe_mul, Subalgebra.coe_algebraMap, u, IsScalarTower.algebraMap_apply B A L]
      using congrArg (algebraMap A L) he
  obtain ⟨d, hd⟩ := normalBoundary_divisibility
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective B N)).mpr hπ.ne_zero) hvertical heN
  apply integralBoundary_specialize (IsFractionRing.injective A L) f hf d.property.tower_top
  exact (IsScalarTower.algebraMap_apply B A L π) ▸ congrArg Subtype.val hd

end DimensionGrowth
