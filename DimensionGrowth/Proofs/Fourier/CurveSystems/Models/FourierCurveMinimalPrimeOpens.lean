/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveSeparatingChart
public import Mathlib.RingTheory.Localization.Away.Basic

/-! Disjoint principal opens on the positive-dimensional branches of a
reduced affine curve, with a finite complement in the whole spectrum. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.CurveInterpolation
variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
local notation "M" => I.minimalPrimes

/-- A single function for each minimal prime vanishes on all the other components. -/
theorem minimalPrime_separators :
    ∃ s : M → A, (∀ P, s P ∉ P.val) ∧ ∀ P Q, P ≠ Q → s P ∈ Q.val := by
  classical
  have : Finite M := (I.finite_minimalPrimes_of_isNoetherianRing A).to_subtype
  have chooseOne (P Q : M) (ne : Q ≠ P) : ∃ x ∈ Q.val, x ∉ P.val := by
    apply not_le_iff_exists_mem_notMem.mp
    intro le
    exact ne (Subtype.ext (le.antisymm (P.property.2 ⟨Q.property.isPrime,Q.property.le⟩ le)))
  let factors (P : M) (Q : {Q : M // Q ≠ P}) := (chooseOne P Q.val Q.property).choose
  let (P : M) : Fintype {Q : M // Q ≠ P} := Fintype.ofFinite _
  refine ⟨fun P ↦ ∏ Q, factors P Q,?_,?_⟩
  · intro P mem
    obtain ⟨Q,_,hQ⟩ := P.property.isPrime.prod_mem_iff.mp mem
    exact (chooseOne P Q.val Q.property).choose_spec.2 hQ
  · intro P Q ne
    obtain ⟨t,eq⟩ := Finset.dvd_prod_of_mem (factors P) (Finset.mem_univ (⟨Q,ne.symm⟩ : {Q : M // Q ≠ P}))
    change (∏ i, factors P i) ∈ Q.val
    rw [eq]
    exact Q.val.mul_mem_right t (chooseOne P Q ne.symm).choose_spec.1

variable (s : I.minimalPrimes → A) (outside : ∀ P, s P ∉ P.val) (others : ∀ P Q, P ≠ Q → s P ∈ Q.val)
local notation "cut" P:arg => Ideal.Quotient.mk I (s P)
local notation "V" => PrimeSpectrum (A ⧸ I)
local notation "opn" P:arg => (PrimeSpectrum.basicOpen (cut P) : Set V)

omit [IsNoetherianRing A] in
private theorem primeBranch_cover (x : V) :
    ∃ P : M, ∃ y : PrimeSpectrum (A ⧸ P.val), PrimeSpectrum.comap (Ideal.Quotient.factor P.property.le) y = x := by
  let J := x.asIdeal.comap (Ideal.Quotient.mk I)
  have : J.IsPrime := x.isPrime.comap _
  obtain ⟨P,mem,below⟩ := Ideal.exists_minimalPrimes_le (show I ≤ J from fun a ha ↦ by
    change Ideal.Quotient.mk I a ∈ x.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact x.asIdeal.zero_mem)
  refine ⟨⟨P,mem⟩,?_⟩
  change x ∈ Set.range _
  rw [range_comap_of_surjective _ _ (Ideal.Quotient.factor_surjective _)]
  intro t ht
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective t
  exact below (Ideal.Quotient.eq_zero_iff_mem.mp ht)

omit [IsNoetherianRing A] in
include others in
theorem minimalPrimeOpens_disjoint : Pairwise fun P Q : M ↦ Disjoint (opn P) (opn Q) := by
  intro P Q ne
  apply Set.disjoint_left.mpr
  intro x hp hq
  obtain ⟨T,y,rfl⟩ := primeBranch_cover I x
  have kill {P : M} (h : P ≠ T) : Ideal.Quotient.mk I (s P) ∈
      (PrimeSpectrum.comap (Ideal.Quotient.factor T.property.le) y).asIdeal := by
    change Ideal.Quotient.mk T.val (s P) ∈ y.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (others P T h)]
    exact y.asIdeal.zero_mem
  by_cases p : P = T
  · exact hq (kill (p ▸ ne.symm))
  · exact hp (kill p)

omit [IsNoetherianRing A] in
include others in
/-- The two localizations on a branch agree as rings over the original affine
coordinate ring. The source can have many components and singularities. -/
theorem minimalPrimeOpen_quotient_bijective (rad : I.IsRadical) (P : M) :
    Function.Bijective (IsLocalization.Away.map (Localization.Away (cut P))
      (Localization.Away ((Ideal.Quotient.factor P.property.le) (cut P))) (Ideal.Quotient.factor P.property.le) (cut P)) := by
  let f := Ideal.Quotient.factor P.property.le
  let B := Localization.Away (cut P)
  let C := Localization.Away (f (cut P))
  constructor
  · apply (IsLocalization.Away.map_injective_iff (S := B) C f (cut P)).mpr
    intro a ha
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨1,?_⟩
    rw [pow_one,← map_mul,Ideal.Quotient.eq_zero_iff_mem,← rad.radical,← Ideal.sInf_minimalPrimes]
    apply Ideal.mem_sInf.mpr
    intro Q hQ
    by_cases pq : P.val = Q
    · exact Q.mul_mem_left _ (pq ▸ Ideal.Quotient.eq_zero_iff_mem.mp ha)
    · exact Q.mul_mem_right _ (others P ⟨Q,hQ⟩ (fun e ↦ pq (congrArg Subtype.val e)))
  · apply (IsLocalization.Away.map_surjective_iff B C f (cut P)).mpr
    intro a
    obtain ⟨t,ht⟩ := Ideal.Quotient.factor_surjective P.property.le a
    exact ⟨t,0,by simpa using ht⟩

include outside in
/-- Zero-dimensional components may be discarded together with all branch
intersections and all extra zeros of the branch functions. -/
theorem positiveMinimalPrimeOpens_cofinite (dim : ringKrullDim (A ⧸ I) ≤ 1) :
    (⋃ P : {P : M // ¬P.val.IsMaximal}, opn P.val)ᶜ.Finite := by
  classical
  have : Finite M := (I.finite_minimalPrimes_of_isNoetherianRing A).to_subtype
  let bad (P : M) : Set (PrimeSpectrum (A ⧸ P.val)) :=
    if P.val.IsMaximal then Set.univ else PrimeSpectrum.zeroLocus {Ideal.Quotient.mk P.val (s P)}
  have finiteBad (P : M) : (bad P).Finite := by
    have : P.val.IsPrime := P.property.isPrime
    by_cases maximal : P.val.IsMaximal
    · let := Ideal.Quotient.field P.val
      simp [bad,maximal]
    · simpa [bad,maximal] using finite_zeroLocus_singleton
        ((ringKrullDim_le_of_surjective (Ideal.Quotient.factor P.property.le)
          (Ideal.Quotient.factor_surjective _)).trans dim)
        (fun eq ↦ outside P (Ideal.Quotient.eq_zero_iff_mem.mp eq))
  apply (Set.finite_iUnion (fun P : M ↦ (finiteBad P).image (PrimeSpectrum.comap (Ideal.Quotient.factor P.property.le)))).subset
  intro x hx
  obtain ⟨P,y,rfl⟩ := primeBranch_cover I x
  refine Set.mem_iUnion.mpr ⟨P,⟨y,?_,rfl⟩⟩
  by_cases maximal : P.val.IsMaximal
  · simp [bad,maximal]
  · rw [show bad P = PrimeSpectrum.zeroLocus {Ideal.Quotient.mk P.val (s P)} from ite_eq_right maximal]
    change ∀ b ∈ ({Ideal.Quotient.mk P.val (s P)} : Set (A ⧸ P.val)), b ∈ y.asIdeal
    intro b hb
    obtain rfl := Set.mem_singleton_iff.mp hb
    by_contra off
    exact hx (Set.mem_iUnion.mpr ⟨⟨P,maximal⟩,off⟩)

end DimensionGrowth.CurveInterpolation
