/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSmoothSignedTopRank
public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantAdditiveCover
public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantExceptionalSet
public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantUnitScalar
import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierInputCoverNormal
import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseSmoothCover

/-! The top rank of the nonconstant determinant pencil and the resulting
total degrees on the two ratio charts, at the original frequencies. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.RatioLeray
open SixRegular BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase
local notation "F" k:arg P:arg ν:arg l:arg => dilation (determinantPencilFibre (k:=k) (P) (ν) (l))

/-- On the original reference realization a geometrically nonconstant
phase on the regular determinant locus has zero fourth rank at λ=1. -/
theorem determinantUnitScalar_fourthRank_nonconstant :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2), P.regular →
      (¬ ∃ c, ∀ t, (P.matrix t).det ≠ 0 → pencilPhase P ν l t = c) →
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → referenceEtale.rank (F k P ν l) ψ ![1] 4 = 0 := by
  obtain ⟨a,cover⟩ := determinantUnitScalar_additiveCoverIntegral
  refine ⟨max 2 a,fun k _ _ large P ν l reg nonconstant ψ nt ↦ ?_⟩
  let K := Alg k
  let D := (pencilPolynomial P).det
  let N := pencilNumerator P ν l
  let A := Localization.Away D
  let inc := algebraMap (Poly K 2) A
  have nz := determinant_nonzero P reg
  let _ : IsDomain A := Localization.Away.isDomain nz
  let _ : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A (Submonoid.powers D)
    (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
  have : IsNormal (Spec (.of A)) := isNormal_spec_of_isIntegrallyClosed _
  have : Algebra.FiniteType K A := Algebra.FiniteType.trans (S:=Poly K 2) inferInstance inferInstance
  have : IsOpenImmersion (Spec.algebraMap (Poly K 2) A) := IsOpenImmersion.of_isLocalization D
  have := phaseProjection_polynomialSmooth K 2
  have sm := SmoothOfRelativeDimension.etale_comp 2 (Spec.algebraMap (Poly K 2) A) (Spec.algebraMap K (Poly K 2))
  have pr : Spec.algebraMap (Poly K 2) A ≫ Spec.algebraMap K (Poly K 2) = Spec.algebraMap K A := by
    unfold Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq K (Poly K 2) A).symm)
  have : SmoothOfRelativeDimension 2 (Spec.algebraMap K A) := pr ▸ sm
  have : IsDomain (ArtinSchreierTwist.Cover k (chartFraction D N)) := cover k (by omega) P ν l reg nonconstant
  have odd : ringChar k ≠ 2 := by omega
  let _ : NeZero (2:K) := Deligne.geometricTwo_neZero odd
  obtain ⟨C,et,ranks⟩ := determinantDilation_scalarRanks P ν l nz (1:Kˣ) odd ψ
  have eq := ranks 4
  simp only [Units.val_one,map_one,one_mul] at eq
  exact eq.trans (smoothSigned_topRank_of_integralCover geometricCoefficientEmbedding ψ (chartFraction D N)
    (inc D) (IsLocalization.Away.algebraMap_isUnit D) et 1 C odd nt)

private theorem nonconstantRatioCutoffs {k : Type} [Field k] [Fintype k]
    (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2)
    (ψ : AddChar k ℂ) (κ : Alg k) (A : Phase k 0 4)
    (four : referenceEtale.rank (F k P ν l) ψ ![1] 4 = 0)
    (rows : ∀ u : ℕ, (u = 3 ∨ u = 4) →
      (∀ q > u, q ≤ 4 → referenceEtale.rank (F k P ν l) ψ ![1] q = 0) →
      (κ ≠ 0 ∨ referenceEtale.rank (F k P ν l) ψ ![1] u = 0) →
      ∀ d ≥ u+2, referenceEtale.rank A ψ 0 d = 0) :
    (∀ d ≥ 6, referenceEtale.rank A ψ 0 d = 0) ∧
    ((κ ≠ 0 ∨ Fin.append ν l ∉ determinantExceptionalSet P ψ) →
      ∀ d ≥ 5, referenceEtale.rank A ψ 0 d = 0) := by
  refine ⟨rows 4 (Or.inr rfl) (fun q gt le ↦ by omega) (Or.inr four),fun ordinary ↦ rows 3 (Or.inl rfl) ?_ ?_⟩
  · intro q gt le
    exact (show q = 4 by omega) ▸ four
  · apply ordinary.imp_right
    intro outside
    by_contra live
    apply outside
    apply zeroLocus_vanishingIdeal_le (determinantThirdSupport P ψ)
    have hf : front (n:=2) (Fin.append ν l) = ν := funext (Fin.append_left ν l)
    have hb : back (m:=6) (Fin.append ν l) = l := funext (Fin.append_right ν l)
    simpa only [determinantThirdSupport,Set.mem_ofPred_eq,hf,hb] using live

/-- Away from κ=0 with translated frequency in the specified closed set,
the total rank is zero above degree four. Every nonconstant phase also
has zero total rank above degree five. -/
theorem determinantNonconstant_ratioRanks :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2), P.regular →
      (¬ ∃ c, ∀ t, (P.matrix t).det ≠ 0 → pencilPhase P ν l t = c) →
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ (U κ : Alg k), U ≠ 0 → ∀ (c : Bool),
        let A := ratioPullback (F k P ν l) U κ c
        (∀ d ≥ 6, referenceEtale.rank A ψ 0 d = 0) ∧
        ((κ ≠ 0 ∨ Fin.append ν l ∉ determinantExceptionalSet P ψ) →
          ∀ d ≥ 5, referenceEtale.rank A ψ 0 d = 0) := by
  obtain ⟨a,top⟩ := determinantUnitScalar_fourthRank_nonconstant
  obtain ⟨b,ratio⟩ := determinantRatio_rank_zero_of_unitScalar
  refine ⟨max a b,fun k _ _ large P ν l reg nonconstant ψ nt U κ nz c ↦ ?_⟩
  have four := top k (by omega) P ν l reg nonconstant ψ nt
  have rows := ratio k (by omega) P ν l (determinant_nonzero P reg) ψ nt U κ nz c
  exact nonconstantRatioCutoffs P ν l ψ κ _ four (fun u _ ↦ rows u)

/-- At the original `Claim.sixVariableRegularPencil` conic, `Claim.ratioDescent` and the
nonconstant top spatial row give the two cohomological degree cutoffs. -/
theorem determinantNonconstant_ratioRanks_of_ratioDescent (descent : Claim.ratioDescent referenceEtale) :
    ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2), P.regular → P.minRank 3 →
      (¬ ∃ c, ∀ t, (P.matrix t).det ≠ 0 → pencilPhase P ν l t = c) →
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ (U κ : Alg k), U ≠ 0 →
        let A := ratioPullback (F k P ν l) U κ true
        (∀ d ≥ 6, referenceEtale.rank A ψ 0 d = 0) ∧
        ((κ ≠ 0 ∨ Fin.append ν l ∉ determinantExceptionalSet P ψ) →
          ∀ d ≥ 5, referenceEtale.rank A ψ 0 d = 0) := by
  obtain ⟨a,top⟩ := determinantUnitScalar_fourthRank_nonconstant
  obtain ⟨b,ratio⟩ := descent
  refine ⟨max a b,fun k _ _ large P ν l reg minimum nonconstant ψ nt U κ nz ↦ ?_⟩
  exact nonconstantRatioCutoffs P ν l ψ κ _
    (top k (by omega) P ν l reg nonconstant ψ nt)
    ((ratio k (by omega) ψ nt).2 P ν l U κ reg minimum nz)


end DimensionGrowth.RatioLeray
