/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralPatternParameters
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankRealization
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteChartStalkModel
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierOrdinarySupport
import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceCurveFormula

/-! Dimension induction for genuine selected compact lissity on the
principal opens of the original geometric parameter components. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier FiniteParameterChart
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "emb" => geometricCoefficientEmbedding
local notation "G" seed:arg => (EtaleData.withGeometricRanks (EtaleData.withBettiGraphRanks seed geometricCoefficientEmbedding) geometricCoefficientEmbedding)

/-- Both budgets precede the field, coefficients, character, parameter
component and cohomological degree. The local witness uses the original
selected compact tower on the indicated principal open. -/
def SelectedComponentLisseOpens : Prop :=
  ∀ b c : ℕ, ∃ N : ℕ, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ)
    (A : Phase k p n) (ψ : AddChar k ℂ), ringChar k ≠ 2 → A.bounded b → ψ ≠ 1 →
    ∀ (S C : Set (Vec (Alg k) p)) (r : ℕ), complexity S c → affineDim S = r →
      topComponent S C r → ∃ D : Poly (Alg k) p, D ∉ vanishingIdeal (Alg k) C ∧
        D.totalDegree ≤ N ∧ ∀ i, ConstructibleSignedCompactLissity emb ψ A i (points (vanishingIdeal (Alg k) C) D)

/-- Complexity of the individual closed geometric components in their
original affine coordinates. -/
def UniformParameterComponentComplexity : Prop :=
  ∀ b p : ℕ, ∃ N : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (S C : Set (Vec k p)) (r : ℕ), complexity S b → affineDim S = r → topComponent S C r → complexity C N

/-- A degree bound on each principal cut and the complexity of the closed
component control the full cover by dimension descent. -/
theorem referenceEtale_covers_of_selectedOpens (components : UniformParameterComponentComplexity)
    (opens : SelectedComponentLisseOpens) :
    ∀ b, ∃ N, ∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n) (ψ : AddChar k ℂ),
      ringChar k ≠ 2 → A.bounded b → ψ ≠ 1 → ∀ i, LisseRankCover referenceEtale A ψ i N := by
  classical
  by_cases full : ∃ seed : EtaleData, EtaleObligations (G seed)
  · exact (referenceEtale_obligations_of_graph_exists full).perverseFourierInput.1
  apply uniformStrata_of_generic referenceEtale
  intro b c
  obtain ⟨M,localOpen⟩ := opens b c
  let budget (j : Fin (b+1)) := (components c j.val).choose
  let H := Finset.univ.sup budget
  let U := b+(M+1)+1
  refine ⟨H+U+H*U,fun k _ _ p n A ψ odd size nt i r S C cs dim top ↦ ?_⟩
  let I := vanishingIdeal (Alg k) C
  have : I.IsPrime := top.2.1
  have closedC : zeroLocus (Alg k) I = C := top.1
  have pb : p ≤ b := by have := size.1.1; omega
  let ix : Fin (b+1) := ⟨p,by omega⟩
  have cc : complexity (zeroLocus (Alg k) I) H := closedC ▸
    ((components c p).choose_spec (Alg k) S C r cs dim top).enlarge (Finset.le_sup (f:=budget) (Finset.mem_univ ix))
  obtain ⟨D,nz,deg,selected⟩ := localOpen k p n A ψ odd size nt S C r cs dim top
  have lim : p+(M+1)+1 ≤ U := by dsimp [U]; omega
  refine ⟨points I D,((points_complexity I D cc deg).enlarge
     (Nat.add_le_add (Nat.add_le_add_left lim H) (Nat.mul_le_mul_left H lim))),⟨?_,?_⟩,?_⟩
  · exact (referenceEtale_fallback_lisse full A ψ i _).mpr (Or.inr (Or.inr (Or.inl (selected i))))
  · intro x hx y hy
    exact ConstructibleSignedCompactLissity.constantRanks emb ψ (selected i) referenceEtaleGraphSeed ⟨x,hx⟩ ⟨y,hy⟩
  · simpa only [closedC] using points_dimension I D (closedC.symm ▸ top.2.2.1) nz

/-- On the same public realization the cover supplies the first clause,
the weighted support theorem the second, the geometric transform the third
and the original marked-curve Euler formula the fourth. -/
theorem referenceEtale_fourier_of_selectedOpens (components : UniformParameterComponentComplexity)
    (opens : SelectedComponentLisseOpens) : Claim.perverseFourierInput referenceEtale := by
  refine ⟨referenceEtale_covers_of_selectedOpens components opens,?_,?_,referenceEtale_markedCurveFormulas⟩
  · intro k _ _ p n m T ψ odd ⟨b,size⟩ fib nt z e i dim
    exact T.weightedDomain_rankCodimension size z referenceEtaleSeed geometricCoefficientEmbedding ψ odd nt fib e i dim
  · intro k _ _ m ψ L odd nt
    obtain ⟨hp,hs⟩ := referenceEtale_geometricFourier_iff k m ψ L odd nt
    exact ⟨hp.mpr,hs.mpr⟩

end DimensionGrowth.Fourier
