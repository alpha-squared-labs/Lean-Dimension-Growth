/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzConstructibleLineStrata
public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineConstructibleCoordinates
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! One set of spectral tests before polynomial substitution.  They control
all strata and a dense principal chart of every irreducible component,
including components mapping into the boundary of an earlier stratum. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial PrimeSpectrum Topology
open scoped Classical
namespace DimensionGrowth.Fourier
open CurveMarkedIdeal
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R]

/-- All coefficients and all base fields share the bound once the spectral
subset and the degree budgets of its pullbacks have been fixed. -/
theorem constructible_polynomialTests (p : ℕ) (S : Set (PrimeSpectrum R)) (hs : IsConstructible S) (w : R → ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (φ : R →+* Poly K p), (∀ a,(φ a).totalDegree ≤ w a) →
      complexity {z : Vec K p | comap φ (parameterPoint (aeval z)) ∈ S} N := by
  classical
  obtain ⟨T,rfl⟩ := exists_constructibleSetData_iff.mpr hs
  let scale (D : BasicConstructibleSetData R) := D.n+1+w D.f+Finset.univ.sup (fun i ↦ w (D.g i))
  let N := p+T.card+T.sup scale
  refine ⟨N,fun K _ φ cap ↦ ?_⟩
  let chart (D : BasicConstructibleSetData R) : Chart K p := ⟨List.ofFn (φ ∘ D.g),[φ D.f]⟩
  let L := T.toList.map chart
  refine ⟨by dsimp [N];omega,L,by simp [L,N];omega,?_,?_⟩
  · intro C mem
    obtain ⟨D,hd,rfl⟩ := List.mem_map.mp mem
    have h : scale D ≤ N := (Finset.le_sup (f:=scale) (Finset.mem_toList.mp hd)).trans (by dsimp [N]; omega)
    refine ⟨?_,?_⟩
    · simp [chart]
      dsimp [scale] at h
      omega
    · intro f hf
      simp [chart] at hf
      rcases hf with ⟨i,rfl⟩|rfl
      · apply (cap _).trans
        have hi := Finset.le_sup (f:=fun i ↦ w (D.g i)) (Finset.mem_univ i)
        dsimp [scale] at h
        omega
      · apply (cap _).trans
        dsimp [scale] at h
        omega
  · ext z
    have test (D : BasicConstructibleSetData R) : comap φ (parameterPoint (aeval z)) ∈ D.toSet ↔ z ∈ (chart D).carrier := by
      simp only [BasicConstructibleSetData.toSet,Set.mem_sdiff,PrimeSpectrum.mem_zeroLocus,Set.range_subset_iff,
        Set.singleton_subset_iff]
      simp [chart,Chart.carrier,parameterPoint,RingHom.mem_ker,Function.comp_def]
    simp [L,test,ConstructibleSetData.toSet]

/-- On every irreducible input, not just on a line, one inequation in the
original variables selects a stratum containing its generic point. -/
theorem stratification_boundedComponent [IsNoetherianRing R] (B : BigEtaleSite.{0})
    (mem : B.Contains (Spec (.of R))) (s : ConstructibleStratification B (B.obj _ mem) ⊤) (w : R → ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (p : ℕ) (φ : R →+* Poly K p), (∀ a,(φ a).totalDegree≤w a) →
      ∀ P : PrimeSpectrum (Poly K p), ∃ (i : Fin s.n) (D : Poly K p),
        D ∉ P.asIdeal ∧ D.totalDegree ≤ N ∧ ∀ Q : PrimeSpectrum (Poly K p),
          P.asIdeal ≤ Q.asIdeal → D ∉ Q.asIdeal → comap φ Q ∈ Set.range (B.inclusion.map (s.inclusion i)).base := by
  classical
  let S (i : Fin s.n) : Set (PrimeSpectrum R) := Set.range (B.inclusion.map (s.inclusion i)).base
  have hc (i : Fin s.n) : IsConstructible (S i) := by
    have := s.isImmersion i
    exact AlgebraicGeometry.isConstructible_of_isLocallyClosed (B.inclusion.map (s.inclusion i)).isLocallyClosed_range
  choose t ht using fun i ↦ exists_constructibleSetData_iff.mpr (hc i)
  let bound (i : Fin s.n) := (t i).sup (fun D ↦ w D.f)
  refine ⟨Finset.univ.sup bound,fun K _ p φ cap P ↦ ?_⟩
  obtain ⟨i,gen⟩ : ∃ i,comap φ P ∈ S i := Set.mem_iUnion.mp (s.covers ▸ Set.mem_univ _)
  rw [←ht i] at gen
  obtain ⟨C,mc,on⟩ := Set.mem_iUnion₂.mp gen
  have nz : φ C.f ∉ P.asIdeal := fun bad ↦ on.2 (Set.singleton_subset_iff.mpr bad)
  refine ⟨i,φ C.f,nz,(cap _).trans ((Finset.le_sup (f:=fun D : BasicConstructibleSetData R ↦ w D.f) mc).trans
    (Finset.le_sup (f:=bound) (Finset.mem_univ i))),fun Q larger outside ↦ ?_⟩
  change comap φ Q ∈ S i
  rw [← ht i]
  apply Set.mem_iUnion₂.mpr
  exact ⟨C,mc,fun a ha ↦ larger (on.1 ha),fun all ↦ outside (all (Set.mem_singleton _))⟩

end DimensionGrowth.Fourier
