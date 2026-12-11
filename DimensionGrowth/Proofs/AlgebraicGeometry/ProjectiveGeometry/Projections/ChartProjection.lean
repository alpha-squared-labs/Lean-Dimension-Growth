/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.FiniteField
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-! Uniform equations for coordinate projections of bounded affine charts.
The parameter ring is taken before specializing the coefficients or the field. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped BigOperators

namespace DimensionGrowth

private theorem descend_chart_point {l k E : Type*} [Field l] [Field k] [Field E]
    [Algebra l k] [Algebra l E] [IsAlgClosed k] {n s : ℕ}
    (f : Poly l n) (g : Fin s → Poly l n) (x : Vec E n)
    (hg : ∀ i, aeval x (g i) = 0) (hf : aeval x f ≠ 0) :
    ∃ y : Vec k n, (∀ i, aeval y (g i) = 0) ∧ aeval y f ≠ 0 := by
  classical
  let I := Ideal.span (Set.range g)
  have hx : x ∈ zeroLocus E I := by simpa [I, MvPolynomial.zeroLocus_span] using hg
  by_contra h
  have hv : f ∈ vanishingIdeal l (zeroLocus k I) := by
    intro y hy
    by_contra hfy
    exact h ⟨y, fun i ↦ hy _ (Ideal.subset_span (Set.mem_range_self i)), hfy⟩
  rw [vanishingIdeal_zeroLocus_eq_radical] at hv
  obtain ⟨a, ha⟩ := hv
  exact (pow_ne_zero a hf) (by simpa only [map_pow] using hx _ ha)

private def residueEmbedding {R k : Type*} [CommRing R] [Field k] (p : Ideal R) [p.IsPrime]
    (φ : R →+* k) (h : p = RingHom.ker φ) : p.ResidueField →+* k :=
  Ideal.ResidueField.lift p φ h.le (fun r hr ↦ isUnit_iff_ne_zero.mpr fun hz ↦
    hr (h ▸ (show r ∈ RingHom.ker φ from hz)))

private theorem residueEmbedding_comp {R k : Type*} [CommRing R] [Field k] (p : Ideal R) [p.IsPrime]
    (φ : R →+* k) (h : p = RingHom.ker φ) :
    (residueEmbedding p φ h).comp (algebraMap R p.ResidueField) = φ := by
  exact RingHom.ext fun r ↦ Ideal.ResidueField.lift_algebraMap p φ h.le
    (fun z hz ↦ isUnit_iff_ne_zero.mpr fun hzero ↦ hz (h ▸ (show z ∈ RingHom.ker φ from hzero))) r

/-- One constructible description over R tests solubility of the specified
equations and inequation after *every* specialization R → k into an
algebraically closed field. Its number of charts and all its polynomials are
chosen before the specialization. -/
theorem chart_elimination_over_parameters {R : Type*} [CommRing R] {n s : ℕ}
    (f : MvPolynomial (Fin n) R) (g : Fin s → MvPolynomial (Fin n) R) :
    ∃ T : PrimeSpectrum.ConstructibleSetData R, ∀ (k : Type) [Field k] [IsAlgClosed k]
      (φ : R →+* k),
      (∃ x : Vec k n, (∀ i, eval₂ φ x (g i) = 0) ∧ eval₂ φ x f ≠ 0) ↔
      ∃ U ∈ T, (∀ i, φ (U.g i) = 0) ∧ φ U.f ≠ 0 := by
  classical
  let A := MvPolynomial (Fin n) R
  let U : PrimeSpectrum.BasicConstructibleSetData A := ⟨f, s, g⟩
  have hU : Topology.IsConstructible U.toSet := by
    simpa [PrimeSpectrum.ConstructibleSetData.toSet] using
      (PrimeSpectrum.ConstructibleSetData.isConstructible_toSet ({U} : Finset _))
  obtain ⟨T, heq⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr
    (PrimeSpectrum.isConstructible_comap_image (f := algebraMap R A)
      (RingHom.finitePresentation_algebraMap.mpr inferInstance) hU)
  refine ⟨T, ?_⟩
  intro k _ _ φ
  let p : PrimeSpectrum R := ⟨RingHom.ker φ, RingHom.ker_isPrime _⟩
  have : p.asIdeal.IsPrime := p.isPrime
  have hT : p ∈ T.toSet ↔ ∃ W ∈ T, (∀ i, φ (W.g i) = 0) ∧ φ W.f ≠ 0 := by
    simp [PrimeSpectrum.ConstructibleSetData.toSet, PrimeSpectrum.BasicConstructibleSetData.toSet,
      PrimeSpectrum.mem_zeroLocus, p, Set.range_subset_iff, RingHom.mem_ker, and_left_comm]
  rw [← hT, heq]
  constructor
  · rintro ⟨x, hzero, hopen⟩
    let ψ := eval₂Hom φ x
    refine ⟨⟨RingHom.ker ψ, RingHom.ker_isPrime _⟩, ?_, ?_⟩
    · simp only [U, PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff,
        PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff, Set.singleton_subset_iff]
      exact ⟨hzero, hopen⟩
    · exact PrimeSpectrum.ext (Ideal.ext fun r ↦ by
        change ψ (C r) = 0 ↔ φ r = 0
        rw [show ψ (C r) = φ r from eval₂Hom_C ..])
  · rintro ⟨q, hq, hqp⟩
    let E := q.asIdeal.ResidueField
    let ρ := algebraMap A E
    let θ := ρ.comp (C : R →+* A)
    have hρ : RingHom.ker ρ = q.asIdeal := Ideal.ker_algebraMap_residueField _
    have hθ : p.asIdeal = RingHom.ker θ := by
      exact (congrArg PrimeSpectrum.asIdeal hqp).symm.trans
        (congrArg (Ideal.comap (C : R →+* A)) hρ.symm)
    let l := p.asIdeal.ResidueField
    let u := algebraMap R l
    let : Algebra l k := (residueEmbedding p.asIdeal φ rfl).toAlgebra
    let : Algebra l E := (residueEmbedding p.asIdeal θ hθ).toAlgebra
    let x : Vec E n := fun i ↦ ρ (X i)
    have hcomp : eval₂Hom θ x = ρ := by ext <;> simp [θ, x]
    have hE (P : A) : aeval x (map u P) = ρ P := by
      rw [aeval_def, eval₂_map, show (algebraMap l E).comp u = θ from
        residueEmbedding_comp p.asIdeal θ hθ]
      exact DFunLike.congr_fun hcomp P
    have memq : (∀ i, g i ∈ q.asIdeal) ∧ f ∉ q.asIdeal := by
      simpa [U, PrimeSpectrum.BasicConstructibleSetData.toSet, PrimeSpectrum.mem_zeroLocus,
        Set.range_subset_iff] using hq
    rw [← hρ] at memq
    obtain ⟨y, hy, hf⟩ := descend_chart_point (k := k) (map u f) (fun i ↦ map u (g i)) x
      (fun i ↦ (hE _).trans (memq.1 i)) (fun hz ↦ memq.2 ((hE _).symm.trans hz))
    have hk (P : A) : aeval y (map u P) = eval₂ φ y P := by
      rw [aeval_def, eval₂_map, show (algebraMap l k).comp u = φ from
        residueEmbedding_comp p.asIdeal φ rfl]
    exact ⟨y, fun i ↦ (hk _).symm.trans (hy i), fun hz ↦ hf ((hk _).trans hz)⟩

end DimensionGrowth
