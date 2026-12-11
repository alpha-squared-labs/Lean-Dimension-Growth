/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
public import Mathlib.Algebra.Polynomial.Degree.Defs

/-! Uniform open loci on polynomial lines in a coefficient space. On a
constructible set containing the image of the generic point, one inequation of
a basic constructible piece suffices. Its bound precedes the specialization. -/

public noncomputable section
open PrimeSpectrum Topology
namespace DimensionGrowth.Katz

variable {R : Type} [CommRing R]

/-- A function bounding degrees of the specialized coefficients gives a
uniform bound for a principal open contained in the pulled-back constructible
set whenever the generic point of the line belongs to it. -/
theorem constructible_boundedPrincipal (s : Set (PrimeSpectrum R)) (hs : IsConstructible s) (w : R → ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (φ : R →+* Polynomial K), (∀ a, (φ a).natDegree ≤ w a) →
      comap φ (⊥ : PrimeSpectrum (Polynomial K)) ∈ s →
      ∃ D : Polynomial K, D ≠ 0 ∧ D.natDegree ≤ N ∧
        (basicOpen D : Set (PrimeSpectrum (Polynomial K))) ⊆ comap φ ⁻¹' s := by
  classical
  obtain ⟨S,rfl⟩ := exists_constructibleSetData_iff.mpr hs
  refine ⟨S.sup (fun C ↦ w C.f),fun K _ φ bound generic ↦ ?_⟩
  obtain ⟨C,mem,h⟩ := Set.mem_iUnion₂.mp generic
  have vanish (i : Fin C.n) : φ (C.g i) = 0 := h.1 (Set.mem_range_self i)
  have nz : φ C.f ≠ 0 := fun eq ↦ h.2 (by
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact (show φ C.f ∈ (⊥ : Ideal (Polynomial K)) from eq))
  refine ⟨φ C.f,nz,(bound _).trans (Finset.le_sup (f := fun C ↦ w C.f) mem),fun x hx ↦ ?_⟩
  apply Set.mem_iUnion₂.mpr
  refine ⟨C,mem,fun a ha ↦ ?_,fun all ↦ hx (all (Set.mem_singleton _))⟩
  obtain ⟨i,rfl⟩ := ha
  change φ (C.g i) ∈ x.asIdeal
  rw [vanish i]
  exact x.asIdeal.zero_mem

/-- A fixed finite constructible cover of the coefficient space gives a
bound independent of the field, the line and the stratum meeting its generic point. -/
theorem constructibleCover_boundedPrincipal {I : Type} [Fintype I] (s : I → Set (PrimeSpectrum R))
    (hs : ∀ i, IsConstructible (s i)) (cover : ∀ x, ∃ i, x ∈ s i) (w : R → ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (φ : R →+* Polynomial K), (∀ a, (φ a).natDegree ≤ w a) →
      ∃ (i : I) (D : Polynomial K), D ≠ 0 ∧ D.natDegree ≤ N ∧
        (basicOpen D : Set (PrimeSpectrum (Polynomial K))) ⊆ comap φ ⁻¹' s i := by
  classical
  choose N hN using fun i ↦ constructible_boundedPrincipal (s i) (hs i) w
  refine ⟨Finset.univ.sup N,fun K _ φ bound ↦ ?_⟩
  obtain ⟨i,generic⟩ := cover (comap φ ⊥)
  obtain ⟨D,nz,deg,inside⟩ := hN i K φ bound generic
  exact ⟨i,D,nz,deg.trans (Finset.le_sup (f := N) (Finset.mem_univ i)),inside⟩

end DimensionGrowth.Katz
