/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalCurveComponent
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Families.FourierCurveFibreOpens

/-! Character calculations on the branch charts inside a possibly reducible
affine fibre. Functions and phases are restricted from its original coordinate ring. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients CurveInterpolation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ} (S : Set (Vec (Alg k) n)) (P : Poly (Alg k) n)
    (dim : affineDim S = 1)
local notation "κ" => Alg k
local notation "I" => vanishingIdeal κ S

include dim in
/-- The affine branch ring sits in the original component field and computes
its finite and regular-character top cohomology on every proper model. -/
theorem fourierCurve_branchTopGroups
    (odd : ringChar k ≠ 2) (components : ∀ C, topComponent S C 1 → FourierComponentIntegralCover C P)
    (s : (vanishingIdeal (Alg k) S).minimalPrimes → Poly (Alg k) n)
    (good : ∀ T, s T ∉ T.val) (separate : ∀ T Q, T ≠ Q → s T ∈ Q.val)
    (T : (vanishingIdeal (Alg k) S).minimalPrimes) (pos : ¬T.val.IsMaximal) :
    let R := fourierComponentRing S
    let A := Localization.Away (Ideal.Quotient.mk (vanishingIdeal (Alg k) S) (s T))
    ∃ dom : IsDomain A, letI := dom
      ∀ M : TauCeti.Compactification (Spec.algebraMap (Alg k) A),
        FourierCurveTopGroups (k := k) (algebraMap R A (Ideal.Quotient.mk (vanishingIdeal (Alg k) S) P)) M.j := by
  intro R A
  have : T.val.IsPrime := T.property.isPrime
  let B := Poly κ n ⧸ T.val
  let a := Ideal.Quotient.mk I (s T)
  let f := Ideal.Quotient.factor T.property.le
  let b := f a
  let D := Localization.Away b
  have nb : b ≠ 0 := fun zero ↦ good T (Ideal.Quotient.eq_zero_iff_mem.mp zero)
  have rad : (I).IsRadical := by
    intro x hx y hy
    obtain ⟨n,hn⟩ := hx
    exact eq_zero_of_pow_eq_zero (by simpa only [map_pow] using hn y hy)
  let bij := minimalPrimeOpen_quotient_bijective I s separate rad T
  let e : A ≃+* D := RingEquiv.ofBijective (IsLocalization.Away.map A D f a) bij
  have domD : IsDomain D := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors nb)
  have domA : IsDomain A := e.injective.isDomain e.toRingHom
  refine ⟨domA,?_⟩
  intro M
  have upper : ringKrullDim B ≤ 1 :=
    (ringKrullDim_le_of_surjective f (Ideal.Quotient.factor_surjective _)).trans dim.le
  have height := finiteType_dimension_eq_trdeg (k := κ) (A := B)
  have small : (Algebra.trdeg κ B).toNat ≤ 1 := by exact_mod_cast height.ge.trans upper
  have hB : ringKrullDim B = 1 := by
    by_cases zero : (Algebra.trdeg κ B).toNat = 0
    · rw [zero,Nat.cast_zero] at height
      have : Ring.KrullDimLE 0 B := Ring.krullDimLE_iff.mpr (by exact_mod_cast height.le)
      exact (pos ((Ideal.Quotient.maximal_ideal_iff_isField_quotient T.val).mpr (Ring.KrullDimLE.isField_of_isDomain (R := B)))).elim
    · simpa only [show (Algebra.trdeg κ B).toNat = 1 by omega,Nat.cast_one] using height
  have dA : ringKrullDim A = 1 := (ringKrullDim_eq_of_ringEquiv e).trans (curve_away_dimension_one (K := κ) hB b nb)
  let C := zeroLocus κ T.val
  have eqI : vanishingIdeal κ C = T.val := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _
  have top : topComponent S C 1 := by
    refine ⟨by rw [algebraicSet,eqI],by rw [eqI]; infer_instance,?_,?_⟩
    · change ringKrullDim (Poly κ n ⧸ vanishingIdeal κ C) = (1 : WithBot ℕ∞)
      exact (congrArg (fun J : Ideal (Poly κ n) ↦ ringKrullDim (Poly κ n ⧸ J)) eqI).trans hB
    · exact zeroLocus_anti_mono T.property.le
  let F := FractionRing B
  let integralAt (J : Ideal (Poly κ n)) : Prop :=
    let B := Poly κ n ⧸ J
    ∀ (F E : Type) [Field F] [Algebra κ F] [Algebra B F] [IsScalarTower κ B F]
      [IsFractionRing B F] [Field E] [Algebra F E] [FiniteDimensional F E],
      Module.finrank F E ≤ 2 → ∀ (A : Type) [CommRing A] [IsDomain A] (l : A →+* E),
        Function.Injective l → ∀ r, l r = algebraMap F E (algebraMap B F (Ideal.Quotient.mk J P)) →
          IsDomain (Cover k r)
  have H : integralAt T.val := (congrArg integralAt eqI).mp (components C top)
  obtain ⟨l,inj,comp⟩ := curve_away_fraction_embedding (F := F) b nb
  let t := Ideal.Quotient.mk T.val P
  refine fourierAffineCurve_of_genericPhase odd (algebraMap B F t) (H F F (by simp))
    dA (l.comp e.toRingHom) (inj.comp e.injective) _ ?_ M
  change l (IsLocalization.Away.map A D f a (algebraMap R A (Ideal.Quotient.mk I P))) = _
  rw [IsLocalization.Away.map,IsLocalization.map_eq]
  exact DFunLike.congr_fun comp t

end DimensionGrowth
