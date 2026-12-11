/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineConjugateMarkedMoment
import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceFrequencySupports
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportStrata
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphAmplitude
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Uniform last-degree weight strata of the marked physical scalar phase,
on the original geometric frequency space of dimension nine. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem nineRegular_rankCut_complexity (B : ℕ) : ∃ d,∀ (k : Type) [Field k] [Fintype k]
    (T : Phase k (1+9) 9) (ψ : AddChar k ℂ),ringChar k≠2 → ψ≠1 → T.bounded B → ∀ i : ℕ,
      complexity {z | ∀ j>i,referenceEtale.rank T ψ z j=0} d := by
  obtain ⟨r,size⟩ := fourier_rankSupport_complexity referenceEtale Fourier.referenceEtale_fourier B
  obtain ⟨d,compl⟩ := constructibleComplement_bound (1+9) ((1+9)+19*r)
  refine ⟨d,?_⟩
  intro k _ _ T ψ odd nt bounded i
  let W (v : Fin 19) : Set (Vec (Alg k) (1+9)) := {z | referenceEtale.rank T ψ z (i+1+v.val)≠0}
  have C := complexity_iUnion_fin W (fun v ↦ size k (1+9) 9 T ψ odd bounded nt _)
  have eq : {z | ∀ j>i,referenceEtale.rank T ψ z j=0}=(⋃ v,W v)ᶜ := by
    ext z
    constructor
    · rintro cut member
      obtain ⟨v,nonzero⟩ := Set.mem_iUnion.mp member
      exact nonzero (cut _ (by omega))
    · intro absent j hj
      by_cases high : 18<j
      · exact geometricGraphRanks_above_dimension referenceEtaleGraphSeed geometricCoefficientEmbedding T bounded z odd ψ
          ((affineDim_mono (Set.subset_univ (T.domain z))).trans_eq (affineDim_univ 9)) high
      · let v : Fin 19 := ⟨j-(i+1),by omega⟩
        by_contra nonzero
        apply absent (Set.mem_iUnion.mpr ⟨v,?_⟩)
        change referenceEtale.rank T ψ z (i+1+v.val)≠0
        rwa [show i+1+v.val=j by dsimp [v];omega]
  exact eq ▸ compl (Alg k) _ C

private theorem nineRegular_marker_complexity (K : Type) [Field K] (α : K) :
    complexity {z : Vec K (1+9) | front (n:=9) z 0=α} 12 := by
  let P : Poly K (1+9) := X ((0:Fin 1).castAdd 9)-C α
  let Q : Chart K (1+9) := ⟨[P],[]⟩
  have size : Q.bounded 1 := by
    refine ⟨by simp [Q],?_⟩
    intro f hf
    obtain rfl : f=P := by simpa [Q] using hf
    apply (totalDegree_sub ..).trans
    simp
  have cut : Q.carrier={z | front (n:=9) z 0=α} := by
    ext z
    simp [Q,P,Chart.carrier,front,sub_eq_zero]
  exact cut ▸ Chart.complexity_carrier size

@[expose] def nineConjugateScalarWeightStratum {k : Type} [Field k] [Fintype k] (T : Phase k (1+9) 9)
    (ψ : AddChar k ℂ) (α : Alg k) (i : ℕ) : Set (Vec (Alg k) 9) :=
  {w | let z := Fin.append ![α] w
       (∀ j>i,referenceEtale.rank T ψ z j=0) ∧ referenceEtale.weightRank T ψ z i (i:ℤ)≠0}

theorem nineConjugateRegularPhase_weightStrata : ∃ b,∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:Alg k)] [NeZero (3:k)], ∃ α : Alg k,
    ∀ (F : Poly k 9) (H : Submodule k (Vec k 9)) (A S : Submodule (Alg k) (Vec (Alg k) 9)),
    F.IsHomogeneous 3 → normalFlag (geometric F) A S (baseSpace H) 6 → finrank (Alg k) S+3=9 →
    nineConjugateSharedRootFlag F H S → ∀ (ψ : AddChar k ℂ) (h : Vec k 9) (σ ρ : k),ψ≠1 → σ≠0 →
    let T := (nineMarkedRegularTwists F H h σ ρ).family
    ∀ i : ℕ,let W := nineConjugateScalarWeightStratum T ψ α i
      complexity W b ∧ dimAtMost W (27-2*(i:ℤ)) := by
  obtain ⟨B,bounded⟩ := nineMarkedRegularTwists_size
  obtain ⟨d,size⟩ := nineRegular_rankCut_complexity B
  obtain ⟨b,support⟩ := nineConjugateRegularPhase_referenceWeightSupport (12+d+12*d)
  refine ⟨b,?_⟩
  intro k _ _ _ _
  obtain ⟨α,moment⟩ := support k
  refine ⟨α,?_⟩
  intro F H A S hom flag width conj ψ h σ ρ nt ns T i W
  let Y : Set (Vec (Alg k) (1+9)) := {z | front (n:=9) z 0=α}
  let V := Y∩{z | ∀ j>i, referenceEtale.rank T ψ z j=0}
  let U := {z | z∈V ∧ referenceEtale.weightRank T ψ z i (i:ℤ)≠0}
  have odd : ringChar k≠2 := fun e ↦ NeZero.ne (2:Alg k)
    (@CharP.cast_eq_zero (Alg k) _ 2 (ringChar.of_eq ((Algebra.ringChar_eq k (Alg k)).symm.trans e)))
  have hd := flag.2.2.1
  rw [baseSpace_finrank] at hd
  have bound := (bounded k F H hom (by omega) h σ ρ).2.2.2.1
  have cv := (nineRegular_marker_complexity (Alg k) α).inter (size k T ψ odd nt bound i)
  obtain ⟨dim,complex⟩ := moment F H A S hom flag width conj ψ h σ ρ nt ns V i cv (fun _ hz ↦ hz.1) (fun _ hz ↦ hz.2)
  have compare (w : Vec (Alg k) 9) : Fin.append ![α] w∈U ↔ w∈W := by
    have marked : Fin.append ![α] w∈Y := (Fin.append_left ![α] w 0).trans rfl
    change ((Fin.append ![α] w∈Y ∧ _) ∧ _) ↔ (_ ∧ _)
    simp only [marked,true_and,Set.mem_ofPred_eq]
  have fibre : W={w | Fin.append ![α] w∈U} := Set.ext (fun w ↦ (compare w).symm)
  have sub : W⊆(fun z : Vec (Alg k) (1+9) ↦ z ∘ Fin.natAdd 1) '' U := fun w hw ↦
    ⟨Fin.append ![α] w,(compare w).mpr hw,funext (Fin.append_right _ _)⟩
  refine ⟨fibre ▸ (show complexity U b from complex).fibre ![α],?_⟩
  change dimAtMost U _ at dim
  rcases dim with empty|⟨e,eq,le⟩
  · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr (fun w hw ↦ Set.notMem_empty _ (empty ▸ (compare w).mpr hw)))
  · have lifted := coordinateImage_dimAtMost (show dimAtMost U (e:ℤ) from Or.inr ⟨e,eq,le_rfl⟩) (Fin.natAdd 1)
    rcases dimAtMost_subset sub lifted with empty|⟨f,ef,sm⟩
    · exact Or.inl empty
    · exact Or.inr ⟨f,ef,sm.trans le⟩

end DimensionGrowth
