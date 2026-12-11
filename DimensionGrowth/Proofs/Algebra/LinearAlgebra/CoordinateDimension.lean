/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
/-
The dimension argument adapts the finite-type lemmas of the Tau Ceti
contributors (2026), released under Apache 2.0.
-/
module

public import DimensionGrowth.FiniteField
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization

/-! Algebraic dependence of the original affine coordinates. Going up along
Noether normalization bounds the number of independent functions, including
when the full coordinate ring has more than one irreducible component. -/

@[expose] public noncomputable section
open MvPolynomial

namespace DimensionGrowth

/-- Going up lifts prime chains and incomparability preserves their length
under contraction along an injective integral extension. -/
theorem dimension_eq_of_integral_extension {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.IsIntegral R A] [FaithfulSMul R A] : ringKrullDim A = ringKrullDim R := by
  refine (Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
    (fun _ _ h ↦ Ideal.IsIntegral.under_lt_under h)).antisymm ?_
  change ringKrullDim R ≤ ringKrullDim A
  rw [ringKrullDim, Order.krullDim]
  refine iSup_le fun l ↦ ?_
  obtain ⟨P, hP⟩ := Algebra.IsIntegral.comap_surjective R A l.head
  have : P.asIdeal.LiesOver l.head.asIdeal :=
    ⟨by rw [← hP, PrimeSpectrum.comap_asIdeal, Ideal.under_def]⟩
  obtain ⟨L, hL, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P.asIdeal
  rw [← hL]
  exact Order.LTSeries.length_le_krullDim L

/-- Noether normalization, going up and incomparability compute the
dimension of a finite type domain over a field. -/
theorem finiteType_dimension_eq_trdeg {k A : Type*} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ringKrullDim A = ((Algebra.trdeg k A).toNat : WithBot ℕ∞) := by
  obtain ⟨s, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg k A
  algebraize [g.toRingHom]
  let R := MvPolynomial (Fin s) k
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have htr := lift_trdeg_add_eq k R A
  rw [trdeg_eq_zero (R := R) (A := A)] at htr
  have hs : (Algebra.trdeg k A).toNat = s := by
    rw [← Cardinal.toNat_lift, ← htr]
    simp [R, MvPolynomial.trdeg_of_isDomain]
  simpa [hs, R, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field] using dimension_eq_of_integral_extension (R := R) (A := A)

theorem independent_coordinates_le_dimension {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] {m : ℕ} {x : Fin m → A} (hx : AlgebraicIndependent k x) :
    (m : WithBot ℕ∞) ≤ ringKrullDim A := by
  obtain ⟨Q, _, hQ⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective
    (f := (aeval x).toRingHom) hx ⊥
    (by rw [IsDomain.minimalPrimes_eq_singleton_bot]; exact Set.mem_singleton _)
  have hxQ : AlgebraicIndependent k fun i ↦ Ideal.Quotient.mkₐ k Q (x i) := by
    refine algebraicIndependent_iff.mpr fun p hp ↦ ?_
    rw [← comp_aeval_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hp
    rwa [← RingHom.coe_coe, ← AlgHom.toRingHom_eq_coe, ← Ideal.mem_comap, hQ, Ideal.mem_bot] at hp
  have h := Cardinal.toNat_le_toNat hxQ.lift_cardinalMk_le_trdeg
    (Cardinal.lift_lt_aleph0.mpr trdeg_lt_aleph0_of_finiteType)
  have hm : m ≤ (Algebra.trdeg k (A ⧸ Q)).toNat := by simpa using h
  exact (show (m : WithBot ℕ∞) ≤ ((Algebra.trdeg k (A ⧸ Q)).toNat : ℕ) by exact_mod_cast hm).trans
    ((finiteType_dimension_eq_trdeg (k := k) (A := A ⧸ Q)).ge.trans (ringKrullDim_quotient_le Q))

/-- If the affine coordinate ring of S has Krull dimension at most e, every
selection of more than e coordinates satisfies some nonzero polynomial relation. -/
theorem coordinate_equation_of_dimension {k : Type*} [Field k] {n m e : ℕ}
    (S : Set (Vec k n)) (he : dimAtMost S e) (hm : e < m) (a : Fin m → Fin n) :
    ∃ P : Poly k m, P ≠ 0 ∧ ∀ x ∈ S, eval (x ∘ a) P = 0 := by
  classical
  rcases he with rfl | ⟨d, hd, hde⟩
  · exact ⟨1, one_ne_zero, by simp⟩
  let I := vanishingIdeal k S
  let q := Ideal.Quotient.mkₐ k I
  let y : Fin m → Poly k n ⧸ I := fun i ↦ q (X (a i))
  have hind : ¬ AlgebraicIndependent k y := by
    intro hi
    have h := independent_coordinates_le_dimension hi
    change (m : WithBot ℕ∞) ≤ affineDim S at h
    rw [hd] at h
    have : m ≤ d := by exact_mod_cast h
    omega
  rw [algebraicIndependent_iff] at hind
  push Not at hind
  obtain ⟨P, hP, hp⟩ := hind
  have hcomp : q.comp (rename a) = aeval y := by ext; simp [y]
  have hI : rename a P ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp ((DFunLike.congr_fun hcomp P).trans hP)
  exact ⟨P, hp, fun x hx ↦ by
    change aeval (R := k) (x ∘ a) P = 0
    rw [← aeval_rename]
    exact (mem_vanishingIdeal_iff.mp hI) x hx⟩

theorem dimAtMost_of_affineDim_le {k : Type*} [Field k] {m d : ℕ}
    (S : Set (Vec k m)) (h : affineDim S ≤ (d : WithBot ℕ∞)) : dimAtMost S d := by
  rcases S.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · exact Or.inl he
  have hp : vanishingIdeal k S ≠ ⊤ := by
    intro ht
    have h1 : (1 : Poly k m) ∈ vanishingIdeal k S := ht ▸ Submodule.mem_top
    simpa using (mem_vanishingIdeal_iff.mp h1 x hx)
  let : Nontrivial (Poly k m ⧸ vanishingIdeal k S) := Ideal.Quotient.nontrivial_iff.mpr hp
  have h0 : 0 ≤ affineDim S := ringKrullDim_nonneg_of_nontrivial
  cases hs : affineDim S with
  | bot => simp [hs] at h0
  | coe u =>
    induction u using ENat.recTopCoe with
    | top =>
      rw [hs] at h
      exact (ENat.natCast_ne_top d (top_le_iff.mp (WithBot.coe_le_coe.mp h))).elim
    | coe e =>
      refine Or.inr ⟨e, hs, ?_⟩
      rw [hs] at h
      exact_mod_cast (ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp h))

end DimensionGrowth
