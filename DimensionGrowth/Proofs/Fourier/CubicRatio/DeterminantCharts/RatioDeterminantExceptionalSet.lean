/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantJointFamily
public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantFrequencyCodimension
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioFrequencySupportClosure
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportStrata
public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceInput
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank

/-! The closed exceptional set of the six-variable regular-pencil count on the eight original
frequencies, defined using the actual degree-three fibre rank at λ=1. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.RatioLeray
open DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase
local notation "K" k:arg => Alg (k)

variable {k : Type} [Field k] [Fintype k] (P : Pencil (Alg k) 6) (ψ : AddChar k ℂ)

def determinantThirdSupport : Set (Vec (Alg k) 8) :=
  {z | referenceEtale.rank (dilation (determinantPencilFibre P (front (n:=2) z) (back (m:=6) z))) ψ ![1] 3 ≠ 0}

def determinantExceptionalSet : Set (Vec (Alg k) 8) := zeroLocus (Alg k) (vanishingIdeal (Alg k) (determinantThirdSupport P ψ))

private theorem jointRank (z : Vec (Alg k) 8) (q : ℕ) :
    referenceEtale.rank (determinantFrequencyFamily P) ψ z q =
      referenceEtale.rank (dilation (determinantPencilFibre P (front (n:=2) z) (back (m:=6) z))) ψ ![1] q := by
  rw [referenceEtale_geometricFibreRanks k 8 2 _ ψ z q, referenceEtale_geometricFibreRanks k 1 2 _ ψ ![1] q]
  congr 1
  simp only [Phase.geometricFibre,determinantFrequencyFamily,dilation,determinantPencilFibre,Matrix.cons_val_zero,one_mul]

/-- For each nontrivial character the exact support and its Zariski closure
have uniformly bounded complexity. This closure has dimension at most seven
in the eight original frequencies, in every odd finite characteristic. -/
theorem determinantThirdSupport_uniform :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k], ringChar k ≠ 2 →
      ∀ (P : Pencil (Alg k) 6), (pencilPolynomial P).det ≠ 0 → ∀ (ψ : AddChar k ℂ), ψ ≠ 1 →
      let Z := determinantThirdSupport P ψ
      let E := determinantExceptionalSet P ψ
      complexity Z b ∧ complexity E b ∧ algebraicSet E ∧ Z ⊆ E ∧ dimAtMost E 7 ∧ E ≠ Set.univ := by
  obtain ⟨b,size⟩ := fourier_rankSupport_complexity referenceEtale referenceEtale_fourier 11
  obtain ⟨e,closedSize⟩ := coordinateClosure_uniformComplexity 8 b
  refine ⟨max b e,fun k _ _ odd P hd ψ nt ↦ ?_⟩
  let Z := determinantThirdSupport P ψ
  let E := determinantExceptionalSet P ψ
  have cx : complexity Z b := by
    have eq : Z = {z | referenceEtale.rank (determinantFrequencyFamily P) ψ z 3 ≠ 0} :=
      Set.ext fun z ↦ not_congr (congrArg (· = 0) (jointRank P ψ z 3).symm).to_iff
    rw [eq]
    exact size k 8 2 (determinantFrequencyFamily P) ψ odd (determinantFrequencyFamily_bounded P) nt 3
  have dim : dimAtMost Z 7 := by
    apply incidence_dimension_over_head (m:=6) (n:=2) (a:=6) (d:=1) Z cx (Set.univ : Set (Vec (Alg k) 6))
      (dimAtMost_of_affineDim_le _ (affineDim_univ 6).le) (fun _ _ ↦ Set.mem_univ _)
    intro ν
    have sub : {l : Vec (Alg k) 2 | Fin.append ν l ∈ Z} ⊆
        {l | referenceEtale.rank (dilation (determinantPencilFibre P ν l)) ψ ![1] 3 ≠ 0} := by
      intro l h
      have hf : front (n:=2) (Fin.append ν l) = ν := funext (Fin.append_left ν l)
      have hb : back (m:=6) (Fin.append ν l) = l := funext (Fin.append_right ν l)
      simpa only [Z,determinantThirdSupport,Set.mem_ofPred_eq,hf,hb] using h
    apply dimAtMost_subset sub
    rcases determinantUnitScalar_frequencyCodimension P ν hd ψ nt odd 3 (by decide) with empty | ⟨_,cap⟩
    · exact Or.inl empty
    · exact dimAtMost_of_affineDim_le _ cap
  have ideals : vanishingIdeal (Alg k) E = vanishingIdeal (Alg k) Z :=
    le_antisymm (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le Z)) (le_vanishingIdeal_zeroLocus _)
  have cl : algebraicSet E := congrArg (zeroLocus (Alg k)) ideals
  have dimE : affineDim E ≤ (7:ℕ) := by
    rw [show affineDim E = affineDim Z from congrArg (fun I : Ideal (Poly (Alg k) 8) ↦ ringKrullDim (Poly (Alg k) 8 ⧸ I)) ideals]
    exact affineDim_le_of_dimAtMost dim
  refine ⟨cx.enlarge (le_max_left ..),(closedSize (Alg k) _ cx).enlarge (le_max_right ..),cl,
    zeroLocus_vanishingIdeal_le Z,dimAtMost_of_affineDim_le E dimE,?_⟩
  intro whole
  change E = Set.univ at whole
  rw [whole,affineDim_univ] at dimE
  exact (by norm_num : ¬ ((8:ℕ) : WithBot ℕ∞) ≤ (7:ℕ)) dimE

end DimensionGrowth.RatioLeray
