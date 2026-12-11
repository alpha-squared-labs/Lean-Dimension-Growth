/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveMinimalPrimeOpens
public import Mathlib.RingTheory.KrullDimension.Zero

/-! Branches in a prescribed cofinite open of a reduced affine curve.
Each chart is principal in the original spectrum, including at nonsplit
intersections of branches. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace DimensionGrowth.CurveInterpolation

variable {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    [IsJacobsonRing (A ⧸ I)] (W : Opens (PrimeSpectrum (A ⧸ I)))
    (cofinite : (W : Set (PrimeSpectrum (A ⧸ I)))ᶜ.Finite)

include cofinite in
/-- Choose disjoint principal opens of all positive-dimensional components
inside the prescribed open, still covering all but finitely many points. -/
theorem minimalPrimeOpens_in_cofinite (dim : ringKrullDim (A ⧸ I) ≤ 1) :
    ∃ s : I.minimalPrimes → A, (∀ P, s P ∉ P.val) ∧
      (∀ P Q, P ≠ Q → s P ∈ Q.val) ∧
      (∀ P, ¬P.val.IsMaximal → (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I (s P)) : Set (PrimeSpectrum (A ⧸ I))) ⊆ (W : Set (PrimeSpectrum (A ⧸ I)))) ∧
      (⋃ P : {P : I.minimalPrimes // ¬P.val.IsMaximal},
        (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I (s P.val)) : Set (PrimeSpectrum (A ⧸ I))))ᶜ.Finite := by
  classical
  let Z : Set (PrimeSpectrum (A ⧸ I)) := (W : Set (PrimeSpectrum (A ⧸ I)))ᶜ
  have closed : IsClosed Z := W.isOpen.isClosed_compl
  have : JacobsonSpace Z := JacobsonSpace.of_isClosedEmbedding closed.isClosedEmbedding_subtypeVal
  have : Finite Z := cofinite.to_subtype
  have one (P : I.minimalPrimes) : ∃ a : A, a ∉ P.val ∧
      (¬P.val.IsMaximal → (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I a) : Set (PrimeSpectrum (A ⧸ I))) ⊆ (W : Set (PrimeSpectrum (A ⧸ I)))) := by
    by_cases maximal : P.val.IsMaximal
    · exact ⟨1,P.property.isPrime.one_notMem,fun h ↦ (h maximal).elim⟩
    have : P.val.IsPrime := P.property.isPrime
    let z : PrimeSpectrum (A ⧸ P.val) := ⟨⊥,Ideal.isPrime_bot⟩
    let f := Ideal.Quotient.factor P.property.le
    let x := PrimeSpectrum.comap f z
    let g := PrimeSpectrum.comap (Ideal.Quotient.mk I)
    have closedMap : IsClosedMap g := (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective).isClosedMap
    have prime : (g x).asIdeal = P.val := by
      ext a
      change Ideal.Quotient.mk P.val a = 0 ↔ a ∈ P.val
      exact Ideal.Quotient.eq_zero_iff_mem
    have mem : x ∈ W := by
      by_contra off
      have clx : IsClosed {x} := by simpa only [Set.image_singleton] using
        closed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton (x := (⟨x,off⟩ : Z)))
      have clg : IsClosed {g x} := by simpa only [Set.image_singleton] using closedMap _ clx
      exact maximal (prime ▸ (g x).isClosed_singleton_iff_isMaximal.mp clg)
    obtain ⟨_,⟨b,rfl⟩,atx,sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp W.isOpen x mem
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨a,?_,fun _ ↦ sub⟩
    exact fun inP ↦ atx (show Ideal.Quotient.mk P.val a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr inP)
  choose a ha fits using one
  obtain ⟨t,ht,sep⟩ := minimalPrime_separators I
  let s (P : I.minimalPrimes) := t P * a P
  have outside (P) : s P ∉ P.val := fun h ↦ (P.property.isPrime.mem_or_mem h).elim (ht P) (ha P)
  refine ⟨s,outside,fun P Q ne ↦ Q.val.mul_mem_right _ (sep P Q ne),?_,
    positiveMinimalPrimeOpens_cofinite I s outside dim⟩
  intro P pos x hx
  apply fits P pos
  change Ideal.Quotient.mk I (a P) ∉ x.asIdeal
  intro member
  apply hx
  change Ideal.Quotient.mk I (t P * a P) ∈ x.asIdeal
  rw [map_mul]
  exact x.asIdeal.mul_mem_left _ member

end DimensionGrowth.CurveInterpolation
