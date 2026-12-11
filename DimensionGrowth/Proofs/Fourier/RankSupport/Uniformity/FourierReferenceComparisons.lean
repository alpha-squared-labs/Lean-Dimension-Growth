/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricRankRealization
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierOpenCoefficientTower
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.GeometricWeightedPolynomialFibre
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactAmplitude
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierKernelRanks
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierOrdinarySupport
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.GeometricKummerTopSupport
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphAmplitude
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierRealization

/-! Specialize the geometric rank and Fourier comparisons to the reference étale realization. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module
open DimensionGrowth DimensionGrowth.EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k]

/-- On every untwisted, locally closed polynomial fibre in the
higher-dimensional branch all ranks of the fixed realization are
computed by the actual compact tower of the open in its closure. -/
theorem Fourier.referenceEtale_openPhase_rank {p n : ℕ} (A : Phase k p n) (ψ : AddChar k ℂ)
    (z : Vec (Alg k) p) (i : ℕ) (odd : ringChar k ≠ 2) (dim : 1 < affineDim (A.domain z))
    (unit : ∀ x ∈ A.domain z, A.unit z x = 1)
    (M : ConstructiblePhaseModel (k := k) (A.domain z) (A.value z)) (h : IsOpen M.locus) :
    referenceEtale.rank A ψ z i = Module.finrank EllipticArtinSchreier.Coeff (M.openPhaseModule odd geometricCoefficientEmbedding ψ i) :=
  (geometricRanks_constructible referenceEtaleSeed geometricCoefficientEmbedding A ψ z i odd dim unit M).trans
    (M.compactModule_openIso h odd geometricCoefficientEmbedding ψ i).toLinearEquiv.finrank_eq

end DimensionGrowth

namespace DimensionGrowth.Twists
variable {k : Type} [Field k] [Fintype k] {n p m b : ℕ} (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) (i : ℕ)
    (T : Twists k p n m) (size : T.size b) (z : Vec (Alg k) p) (w : Vec (Alg k) m)

theorem referenceEtale_weightedFibreRanks :
    referenceEtale.rank T.family ψ (Fin.append z w) i =
      finrank Coeff (T.boundedWeightedCompactModule odd geometricCoefficientEmbedding ψ i size z w) :=
  T.geometricRanks_weighted odd _ ψ i size z w referenceEtaleSeed

end DimensionGrowth.Twists

namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] {n e i : ℕ}

/-- High ordinary degrees of the realization used by `Claim.fourierSupport` and `Claim.scalarDilation`. -/
theorem Twists.referenceEtale_rank_above_dimension {p m b : ℕ} (T : Twists k p n m) (size : T.size b)
    (z : Vec (Alg k) p) (w : Vec (Alg k) m) (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ)
    (dim : affineDim (T.domain z) ≤ e) (high : 2*e < i) :
    referenceEtale.rank T.family ψ (Fin.append z w) i = 0 := by
  rw [referenceEtale, T.geometricRanks_weighted odd geometricCoefficientEmbedding ψ i size z w]
  exact T.weightedCompactRank_above_dimension size z w odd geometricCoefficientEmbedding ψ dim high

end DimensionGrowth

namespace DimensionGrowth.Fourier
variable {k : Type} [Field k] [Fintype k] {m : ℕ}
local notation "Ω" => Alg k

attribute [local instance] Classical.propDecidable

/-- In the common realization the two kernel phases sum to a class with
rank one precisely on the antidiagonal in degree 2m. -/
theorem referenceEtale_kernelRanks (odd : ringChar k ≠ 2) (x y : Fin m → Ω) (d : ℕ)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    referenceEtale.rank (geometricPolynomialPhase Set.univ
      ((∑ j : Fin m, X j * MvPolynomial.C (x j)) + (∑ j : Fin m, X j * MvPolynomial.C (y j)))) ψ 0 d =
      if x = -y ∧ d = 2*m then 1 else 0 := by
  classical
  have pair : (∑ j : Fin m, X j * MvPolynomial.C (x j)) + (∑ j : Fin m, X j * MvPolynomial.C (y j)) =
      (∑ j : Fin m, X j * MvPolynomial.C ((x+y) j)) + MvPolynomial.C (0 : Ω) := by
    simp only [Pi.add_apply,map_add,mul_add,Finset.sum_add_distrib,map_zero,add_zero]
  rw [pair]
  by_cases onLine : x = -y
  · rw [show x+y = 0 by rw [onLine,neg_add_cancel]]
    simp only [Pi.zero_apply,map_zero,mul_zero,Finset.sum_const_zero,zero_add,onLine,true_and]
    have eq := geometricRanks_constantPhase (m := m) referenceEtaleSeed odd 0 d geometricCoefficientEmbedding ψ
    by_cases degree : d = 2*m <;> simpa [referenceEtale,degree] using eq
  · rw [ite_eq_right (fun h ↦ onLine h.1)]
    exact geometricRanks_vectorPhase referenceEtaleSeed odd (x+y) 0 (fun h ↦ onLine (eq_neg_of_add_eq_zero_left h))
      d geometricCoefficientEmbedding ψ nt

end DimensionGrowth.Fourier

namespace DimensionGrowth.Fourier

/-- The frequency locus with nonzero rank in degree `d` has codimension at least `d - e` in
the reference étale realization, at a fixed parameter with fibre dimension `e`. -/
theorem referenceEtale_ordinarySupport (k : Type) [Field k] [Fintype k] (p n m : ℕ)
    (T : Twists k p n m) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (bounded : ∃ b, T.size b)
    (fib : T.finiteFibres) (nt : ψ ≠ 1) (z : Vec (Alg k) p) (e d : ℕ) (dim : affineDim (T.domain z) = e) :
    codimAtLeast {w | referenceEtale.rank T.family ψ (Fin.append z w) d ≠ 0} (d-e) :=
  T.weightedDomain_rankCodimension bounded.choose_spec z referenceEtaleSeed geometricCoefficientEmbedding ψ odd nt fib e d dim

end DimensionGrowth.Fourier

namespace DimensionGrowth

theorem referenceEtale_quadraticTwistSupport (plain : Claim.fourierSupport referenceEtale)
    (fourier : Claim.perverseFourierInput referenceEtale)
    (comparison : KummerTopCompactComparison geometricCoefficientEmbedding) :
    Claim.quadraticTwistSupport referenceEtale :=
  quadraticTwistSupport_of_topAlternatives _ plain fourier
    (geometricRanks_kummerTopAlternatives referenceEtaleSeed _ comparison)

end DimensionGrowth

namespace DimensionGrowth

/-- For the common realization it suffices to bound the compact ranks of its infinite fibres. -/
theorem referenceEtale_uniformBetti_iff_infiniteFibreSum :
    Claim.uniformBetti referenceEtale ↔ InfiniteFibreBettiSum referenceEtale :=
  uniformBetti_iff_infiniteFibreSum referenceEtaleGraphSeed geometricCoefficientEmbedding

end DimensionGrowth

namespace DimensionGrowth.Fourier
universe v u

/-- All four clauses at the fixed realization passed to `Claim.fourierSupport` and `Claim.scalarDilation`. -/
theorem referenceEtale_perverseFourierInput
    (dense : GenericLisseModels referenceEtale)
    (normalized : ∀ (k : Type) [Field k] [Fintype k] (m : ℕ) (ψ : AddChar k ℂ)
      (odd : ringChar k ≠ 2), ψ ≠ 1 →
        Nonempty (NormalizedComparison.{v,u} referenceEtale geometricCoefficientEmbedding k m ψ odd))
    (curves : IntegralCurveModels referenceEtale) : Claim.perverseFourierInput referenceEtale :=
  perverseFourierInput_of_geometricModels referenceEtaleSeed geometricCoefficientEmbedding dense normalized curves

/-- The four clauses for the fixed realization of `Claim.fourierSupport` and
`Claim.scalarDilation`, using the geometric monodromy comparison on each integral curve model. -/
theorem referenceEtale_perverseFourierInput_of_monodromyModels
    (dense : GenericLisseModels referenceEtale)
    (normalized : ∀ (k : Type) [Field k] [Fintype k] (m : ℕ) (ψ : AddChar k ℂ)
      (odd : ringChar k ≠ 2), ψ ≠ 1 →
        Nonempty (NormalizedComparison.{v,u} referenceEtale geometricCoefficientEmbedding k m ψ odd))
    (curves : IntegralCurveMonodromyModels referenceEtale) : Claim.perverseFourierInput referenceEtale :=
  perverseFourierInput_of_monodromyModels referenceEtaleSeed geometricCoefficientEmbedding dense normalized curves

/-- All four clauses at the realization used by `Claim.fourierSupport` and `Claim.scalarDilation` with the
actual small residual module sheaves constructed on their original opens. -/
theorem referenceEtale_perverseFourierInput_of_descentModels
    (dense : GenericLisseModels referenceEtale)
    (normalized : ∀ (k : Type) [Field k] [Fintype k] (m : ℕ) (ψ : AddChar k ℂ)
      (odd : ringChar k ≠ 2), ψ ≠ 1 →
        Nonempty (NormalizedComparison.{v,u} referenceEtale geometricCoefficientEmbedding k m ψ odd))
    (curves : IntegralCurveDescentModels referenceEtale) : Claim.perverseFourierInput referenceEtale :=
  perverseFourierInput_of_descentModels referenceEtaleSeed geometricCoefficientEmbedding dense normalized curves

end DimensionGrowth.Fourier
