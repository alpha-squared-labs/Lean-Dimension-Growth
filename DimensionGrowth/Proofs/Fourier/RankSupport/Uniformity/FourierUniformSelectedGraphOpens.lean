/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedGraphCompactRows
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedGraphLissity
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderFiniteRows

/-! Uniform principal opens on top parameter components for the entire
positive tower of each original bounded constructible signed phase. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open BettiIncidenceBaseChange EllipticArtinSchreier Deligne FiniteParameterChart KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

/-- The same selected graph certifies lissity on each nonempty further
principal cut. Its initial degree bound precedes the field and phase. -/
theorem uniformSelectedGraphRefinements (ι : Coeff →+* ℂ) (b c : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n) (ψ : AddChar k ℂ),
      ringChar k ≠ 2 → A.bounded b → ψ ≠ 1 → ∀ (S C : Set (Vec (Alg k) p)) (r : ℕ),
        complexity S c → affineDim S = r → topComponent S C r → ∃ D : Poly (Alg k) p,
          D ∉ vanishingIdeal (Alg k) C ∧ D.totalDegree ≤ N ∧
          ∀ H : Poly (Alg k) p, D ∣ H → H ∉ vanishingIdeal (Alg k) C →
            ∀ i, ConstructibleSignedCompactLissity ι ψ A i (points (vanishingIdeal (Alg k) C) H) := by
  obtain ⟨F,N,all⟩ := uniformGraphSelectorCells ι b c
  refine ⟨N,?_⟩
  intro k _ _ p n A ψ odd size nt S C r cs dim top
  let Q : PrimeSpectrum (Poly (Alg k) p) := ⟨vanishingIdeal (Alg k) C,top.2.1⟩
  obtain ⟨s,θ,D₀,T,n₀,deg,masks,tree₀,cells⟩ := all k p n A size odd ψ nt S C r cs dim top
  refine ⟨D₀,n₀,deg,fun D divides nz i ↦ ?_⟩
  have tree : ComponentGraphSelector A s θ Q D T := ⟨tree₀.1,fun z ρ h nd ↦
    tree₀.2 z ρ h (fun zero ↦ nd (zero_dvd_iff.mp (zero ▸ map_dvd (eval z) divides)))⟩
  have : Q.asIdeal.IsPrime := Q.isPrime
  let R := Localization.Away (Ideal.Quotient.mk Q.asIdeal D)
  have : IsDomain R := Localization.Away.isDomain (fun a ↦ nz (Ideal.Quotient.eq_zero_iff_mem.mp a))
  let w := (1 : Fin 2).natAdd n
  let X := markedChartRing R w
  have : IsDomain X := Localization.Away.isDomain (MvPolynomial.X_ne_zero w)
  let t := T.pull (componentSelectorFibreMap (n+2) (algebraMap (Poly (Alg k) p ⧸ Q.asIdeal) R))
  let base := Spec (.of R)
  let B := BigEtaleSite.containing base
  have hB : B.Contains base := BigEtaleSite.contains_containing base
  let f := markedChartStructure R w
  have : SmoothOfRelativeDimension (n+2) f := markedChart_smooth R w
  let J := (hasCompactification_of_compactSpace_quasiSeparatedSpace f).choose
  let u := algebraMap (Poly R (n+2)) X (MvPolynomial.X w)
  have unit : IsUnit u := IsLocalization.Away.algebraMap_isUnit (S:=X) (MvPolynomial.X w)
  have two : IsUnit (2 : X) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k X)
  let et := (cover_finiteEtale u unit two).1
  apply constructibleSignedCompactLissity_of_selectedGraph A size Q.asIdeal D nz odd ι ψ t
    (markedSelector_fibre A s θ Q D T tree) B hB J et i
  intro d
  apply selectedOrderCohomology_finiteOfLisse _ _ _ ι ψ et B (B.obj _ hB) f J i d
  exact markedGraph_lisseCompactRows A s θ Q D T odd tree masks ι ψ (cells D divides nz) J et i d

/-- The cut is chosen once for all cohomological degrees, at a degree
bounded before the finite field, character, phase or parameter locus. -/
theorem uniformSelectedGraphOpens (ι : Coeff →+* ℂ) (b c : ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n) (ψ : AddChar k ℂ),
      ringChar k ≠ 2 → A.bounded b → ψ ≠ 1 → ∀ (S C : Set (Vec (Alg k) p)) (r : ℕ),
        complexity S c → affineDim S = r → topComponent S C r → ∃ D : Poly (Alg k) p,
          D ∉ vanishingIdeal (Alg k) C ∧ D.totalDegree ≤ N ∧
          ∀ i, ConstructibleSignedCompactLissity ι ψ A i (points (vanishingIdeal (Alg k) C) D) := by
  obtain ⟨N,opens⟩ := uniformSelectedGraphRefinements ι b c
  refine ⟨N,fun k _ _ p n A ψ odd size nt S C r cs dim top ↦ ?_⟩
  obtain ⟨D,nz,degree,cut⟩ := opens k p n A ψ odd size nt S C r cs dim top
  exact ⟨D,nz,degree,cut D dvd_rfl nz⟩

end DimensionGrowth.Fourier
