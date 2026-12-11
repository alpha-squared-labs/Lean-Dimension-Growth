/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationGraphWitness
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationConstantGraph
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankRealization

/-! Uniform lissity on the punctured scalar line for the original signed
phase and its shared compact-cohomology realization (the bounded-phase scalar dilation argument). -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.ScalarDilation
open DimensionGrowth.Fourier Fourier.FiniteParameterChart BettiIncidenceBaseChange EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

/-- On the whole punctured line, all degrees of the original signed compact
tower are lisse once the residue characteristic exceeds a bound depending
only on the complexity of the domain and its two function graphs. -/
theorem dilation_signedCompactLissity (ι : Coeff →+* ℂ) (b : ℕ) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (n : ℕ) (A : Phase k 0 n) (ψ : AddChar k ℂ), ψ ≠ 1 → A.bounded b →
      ∀ i, ConstructibleSignedCompactLissity ι ψ (dilation A) i {s | s 0 ≠ 0} := by
  obtain ⟨N,rows⟩ := largePrime_constantGraph_scaledRows ι b
  refine ⟨max N 2,fun k _ _ large n A ψ nt size i ↦ ?_⟩
  let P := Poly (Alg k) 1
  let I : Ideal P := ⊥
  let t : P := X (0:Fin 1)
  let Q := P ⧸ I
  let S := Localization.Away (Ideal.Quotient.mk I t)
  have nz : t ∉ I := MvPolynomial.X_ne_zero _
  have : IsDomain S := Localization.Away.isDomain (fun h ↦ nz (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have : Algebra.Smooth (Alg k) Q := Algebra.Smooth.of_equiv (AlgEquiv.quotientBot (Alg k) P).symm
  have : Algebra.Smooth Q S := Algebra.Smooth.of_isLocalization_Away (Ideal.Quotient.mk I t)
  have : Algebra.Smooth (Alg k) S := Algebra.Smooth.comp (Alg k) Q S
  have openSet : points I t = {s | s 0 ≠ 0} := by
    change zeroLocus (Alg k) (⊥ : Ideal P) ∩ {s | eval s (X (0:Fin 1)) ≠ 0} = _
    ext s
    constructor
    · intro h
      simpa only [eval_X] using h.2
    · intro h
      refine ⟨fun f hf ↦ ?_, by simpa only [eval_X] using h⟩
      rw [show f = 0 from hf, map_zero]
  rw [←openSet]
  apply puncturedGraphLissity_of_constantGraph A size I nz (by omega) ι ψ i
  intro _ J et d
  apply rows k (by omega) n A size ψ nt S _ _ J et (i:ℤ) d
  intro x
  rfl

/-- Lissity under scalar dilation on the reference étale realization in the original scalar
coordinates. -/
theorem referenceEtale_scalarDilation : Claim.scalarDilation referenceEtale := by
  classical
  by_cases full : ∃ seed : EtaleData, EtaleObligations
    ((seed.withBettiGraphRanks geometricCoefficientEmbedding).withGeometricRanks geometricCoefficientEmbedding)
  · have h := referenceEtale_obligations_of_graph_exists full
    exact h.scalarDilation h.uniformBetti h.singularAtInfinity h.perverseFourierInput h.traceAndWeights
  intro b
  obtain ⟨N,cert⟩ := dilation_signedCompactLissity geometricCoefficientEmbedding b
  refine ⟨N,fun k _ _ large n A ψ nt size _ _ i ↦ ?_⟩
  exact (referenceEtale_fallback_lisse full (dilation A) ψ i _).mpr
    (Or.inr (Or.inr (Or.inl (cert k large n A ψ nt size i))))

end DimensionGrowth.ScalarDilation
