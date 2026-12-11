/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.RatioBinaryCubicPublicRanks
public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantUnitScalar
public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantPhaseBound
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalPhaseCompactModule
import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularRootLines
import all DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSecondMoment

/-! On the binary cubic ratio line and regular-pencil ratio conic, the top compact group of a
twisted pullback of a finite locally constant torus row vanishes at nonzero twisting frequency
(`ratioTorus_lisseTwistedRowCompactTwo`). The comparisons use the original binary cubic and signed
determinant phases on the same realization. -/
public noncomputable section
namespace DimensionGrowth.RatioLeray
open CubicRatio
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual comparison on the binary plane and on the regular determinant
open, at every frequency of the original scalar conic. -/
theorem manuscriptRatioDescent_reference : Claim.ratioDescent referenceEtale := by
  obtain ⟨p,det⟩ := determinantRatio_rank_zero_of_unitScalar
  refine ⟨max p 3,?_⟩
  intro k _ _ high ψ nt
  have prime : 3 < ringChar k := (le_max_right ..).trans_lt high
  have odd : ringChar k ≠ 2 := by omega
  have tame : Nat.Coprime 3 (ringChar k) :=
    (Nat.coprime_primes (by decide : Nat.Prime 3) (CharP.char_is_prime k (ringChar k))).mpr (by omega)
  constructor
  · intro C U w hom sq _ unit last
    exact binaryCubicRatio_rank_zero_of_last_ne C hom sq U unit ψ nt odd tame w last 4 le_rfl
  · intro P ν l U κ reg _ nz F A u _
    exact det k ((le_max_left ..).trans_lt high) P ν l (SixRegular.determinant_nonzero P reg)
      ψ nt U κ nz true u

local notation "graph" s:arg => ((s).withBettiGraphRanks geometricCoefficientEmbedding).withGeometricRanks geometricCoefficientEmbedding

/-- Transport only the two original families. Each comparison uses the
same bounded scalar and total phase on both geometric realizations. -/
theorem manuscriptRatioDescent_transfer (source target : EtaleData)
    (descent : Claim.ratioDescent (graph source)) : Claim.ratioDescent (graph target) := by
  obtain ⟨p,desc⟩ := descent
  refine ⟨max p 2,?_⟩
  intro k _ _ high ψ nt
  have odd : ringChar k ≠ 2 := ne_of_gt ((le_max_right ..).trans_lt high)
  have same {a n b : ℕ} (A : Phase k a n) (size : A.bounded b) (z : Vec (Alg k) a) (d : ℕ) :
      (graph target).rank A ψ z d = (graph source).rank A ψ z d :=
    (Fourier.originalPhaseCompactModule_finrank A size odd geometricCoefficientEmbedding ψ z d target).symm.trans
      (Fourier.originalPhaseCompactModule_finrank A size odd geometricCoefficientEmbedding ψ z d source)
  obtain ⟨binary,det⟩ := desc k ((le_max_left ..).trans_lt high) ψ nt
  constructor
  · intro C U w hom sq eff unit last
    exact (same _ (phase_bounded C hom.totalDegree_le U) w 4).trans (binary C U w hom sq eff unit last)
  · intro P ν l U κ reg minRank nz F A
    obtain ⟨b,spatial⟩ := determinantDilation_bounded (k:=k) P ν l
    have onScalar := same _ spatial (![1] : Vec (Alg k) 1)
    have onRatio := same _ (determinantRatio_bounded_twelve P ν l U κ true) 0
    have cut := det P ν l U κ reg minRank nz
    intro u hu higher critical d hd
    apply (onRatio d).trans (cut u hu ?_ ?_ d hd)
    · exact fun q hq hq' ↦ (onScalar q).symm.trans (higher q hq hq')
    · exact critical.imp_right ((onScalar u).symm.trans ·)

/-- The descent estimate on the chosen simultaneous realization. -/
theorem manuscriptRatioDescent_graph (seed : EtaleData) : Claim.ratioDescent (graph seed) :=
  manuscriptRatioDescent_transfer referenceEtaleGraphSeed seed manuscriptRatioDescent_reference

end DimensionGrowth.RatioLeray
