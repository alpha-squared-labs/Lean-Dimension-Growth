/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.RingTheory.IntegrallyClosed.ProductOfDomains
public import StacksFrontier.RingTheory.Smooth.Normal
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! Components of maximal dimension in the smooth Jacobian chart. -/
public noncomputable section
namespace DimensionGrowth.Fourier
set_option autoImplicit false
variable {R : Type*} [CommRing R]

/-- The quotient of a Noetherian normal ring by a minimal prime is the
coordinate ring of a principal open. -/
theorem minimalPrimeQuotient_isLocalizationAway [IsNoetherianRing R]
    (normal : IsNormalRing R) (P : Ideal R) (minP : P ∈ minimalPrimes R) :
    ∃ e : R, IsLocalization.Away e (R ⧸ P) := by
  classical
  let := normal.isReduced
  let j : minimalPrimes R := ⟨P,minP⟩
  let π := RingHom.pi fun q : minimalPrimes R ↦ Ideal.Quotient.mk (q : Ideal R)
  have split : (∀ q ∈ minimalPrimes R, IsIntegrallyClosed (R ⧸ q)) ∧ Function.Bijective π :=
    ((isIntegrallyClosed_tfae_of_finite_minimalPrimes
      (minimalPrimes.finite_of_isNoetherianRing R)).out 1 4).mp (isNormalRing_iff.mp normal)
  have bij := split.2
  obtain ⟨e,he⟩ := bij.surjective (Pi.single j 1)
  have at_j : Ideal.Quotient.mk P e = 1 := by simpa [π,j] using congrFun he j
  refine ⟨e,IsLocalization.Away.mk e (at_j ▸ isUnit_one) ?_ ?_⟩
  · intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨0,a,by simp⟩
  · intro a b eq
    refine ⟨1,?_⟩
    simp only [pow_one]
    apply bij.injective
    rw [map_mul,map_mul,he]
    funext q
    by_cases h : q = j
    · subst q
      simpa [π,j] using eq
    · simp [Pi.mul_apply,Pi.single_eq_of_ne h]

/-- A prime quotient with the same finite dimension as its ambient ring
is an irreducible component. -/
theorem minimalPrime_of_quotient_dimension (P : Ideal R) [P.IsPrime]
    {r : ℕ} (ambient : ringKrullDim R = r) (component : ringKrullDim (R ⧸ P) = r) :
    P ∈ minimalPrimes R := by
  obtain ⟨Q,hQ,le⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal R) ≤ P)
  suffices Q = P by rwa [← this]
  by_contra ne
  obtain ⟨g,hg,hgQ⟩ := Set.not_subset.mp (show ¬P ≤ Q from fun rev ↦ ne (le_antisymm le rev))
  let := hQ.isPrime
  have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor le)
    (Ideal.Quotient.factor_surjective _) (mem_nonZeroDivisors_of_ne_zero
      (show Ideal.Quotient.mk Q g ≠ 0 from fun h ↦ hgQ (Ideal.Quotient.eq_zero_iff_mem.mp h)))
    (show Ideal.Quotient.factor le (Ideal.Quotient.mk Q g) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hg)
  have cap := drop.trans (ringKrullDim_le_of_surjective (Ideal.Quotient.mk Q) Ideal.Quotient.mk_surjective)
  rw [component,ambient] at cap
  exact (Nat.not_succ_le_self r) (by exact_mod_cast cap)

/-- A full-dimensional domain quotient of a smooth affine algebra over a
field inherits smoothness from its open and closed component. -/
theorem smooth_fullDimensionalQuotient {k B : Type*} [Field k] [CommRing B] [IsDomain B]
    [Algebra k R] [Algebra k B] [Algebra.Smooth k R] [IsNoetherianRing R]
    (f : R →ₐ[k] B) (surj : Function.Surjective f) {r : ℕ}
    (ambient : ringKrullDim R = r) (lower : (r : WithBot ℕ∞) ≤ ringKrullDim B) :
    Algebra.Smooth k B := by
  let P := RingHom.ker f
  let : P.IsPrime := RingHom.ker_isPrime f
  let cmp := Ideal.quotientKerAlgEquivOfSurjective surj
  have dimB : ringKrullDim B = r := le_antisymm
    ((ringKrullDim_le_of_surjective f.toRingHom surj).trans ambient.le) lower
  have dimP : ringKrullDim (R ⧸ P) = r := cmp.toRingEquiv.ringKrullDim.trans dimB
  have minP := minimalPrime_of_quotient_dimension P ambient dimP
  obtain ⟨e,loc⟩ := minimalPrimeQuotient_isLocalizationAway
    (Algebra.isNormalRing_of_smooth k R (IsNormalRing.of_isIntegrallyClosed k)) P minP
  let : Algebra.Etale R (R ⧸ P) := .of_isLocalizationAway e
  let : Algebra.Smooth k (R ⧸ P) := .comp k R _
  exact Algebra.Smooth.of_equiv cmp

end DimensionGrowth.Fourier
