/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularNormalFrequency
import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceInput
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportStrata
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums

/-! The ordinary degree-four exceptional set and all higher compact degrees
on the original nine frequencies, uniform in all three geometric parameters. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k]

/-- Union of the three possible exceptional compact degrees, in the joint
scalar-pair, displacement-normal-coordinate and frequency space. -/
def highRankSupport (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3) (ψ : AddChar k ℂ) :
    Set (Vec (Alg k) (3+(6+3))) :=
  let Z := scalarFamily A B c
  {z | referenceEtale.rank Z ψ z 4≠0} ∪ {z | referenceEtale.rank Z ψ z 5≠0} ∪ {z | referenceEtale.rank Z ψ z 6≠0}

theorem highRankSupport_cutoff (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3)
    (hb : ∀ i,(B i).IsHomogeneous 2) (hc : c.IsHomogeneous 3) (odd : ringChar k≠2)
    (ψ : AddChar k ℂ) (z : Vec (Alg k) (3+(6+3))) (off : z∉highRankSupport A B c ψ) :
    ∀ i>3,referenceEtale.rank (scalarFamily A B c) ψ z i=0 := by
  let Z := scalarFamily A B c
  have high (i : ℕ) (hi : 6 < i) : referenceEtale.rank Z ψ z i=0 :=
    geometricGraphRanks_above_dimension referenceEtaleGraphSeed geometricCoefficientEmbedding
      Z (scalarFamily_bounded A B c hb hc) z odd ψ
      ((affineDim_mono (Set.subset_univ (Z.domain z))).trans_eq (affineDim_univ 3)) hi
  intro i hi
  rcases lt_or_ge 6 i with h|h
  · exact high i h
  have small : i=4 ∨ i=5 ∨ i=6 := by omega
  rcases small with rfl|rfl|rfl
  · exact not_ne_iff.mp fun live ↦ off (Or.inl (Or.inl live))
  · exact not_ne_iff.mp fun live ↦ off (Or.inl (Or.inr live))
  · exact not_ne_iff.mp fun live ↦ off (Or.inr live)

theorem highRankSupport_geometry : ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k]
    (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3), (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    ∀ (ψ : AddChar k ℂ),ringChar k≠2 → ψ≠1 →
    complexity (highRankSupport A B c ψ) b ∧ ∀ (σ ρ p : Alg k), σ≠0 →
      let T := {w : Vec (Alg k) (6+3) | Fin.append ![σ,ρ,p] w∈highRankSupport A B c ψ}
      complexity T b ∧ codimAtLeast T 1 := by
  obtain ⟨d,size⟩ := fourier_rankSupport_complexity referenceEtale Fourier.referenceEtale_fourier 16
  refine ⟨(d+d)+d,?_⟩
  intro k _ _ A B c hb hc ψ odd nt
  let Z := scalarFamily A B c
  have live := size k (3+(6+3)) 3 Z ψ odd (scalarFamily_bounded A B c hb hc) nt
  have jointSize := complexity_union_add (complexity_union_add (live 4) (live 5)) (live 6)
  refine ⟨jointSize,?_⟩
  intro σ ρ p ns T
  have slice : complexity T ((d+d)+d) := jointSize.fibre ![σ,ρ,p]
  refine ⟨slice,Or.inr ⟨by decide,?_⟩⟩
  apply affineDim_le_of_dimAtMost (d:=8)
  apply incidence_dimension_over_head (m:=6) (n:=3) (a:=6) (d:=2) T slice Set.univ
    (dimAtMost_of_affineDim_le _ (affineDim_univ 6).le) (fun _ _ ↦ Set.mem_univ _)
  intro v
  let S (i : ℕ) := {w : Vec (Alg k) 3 | referenceEtale.rank Z ψ (Fin.append ![σ,ρ,p] (Fin.append v w)) i≠0}
  have each (i : ℕ) (lo : 4 ≤ i) (hi : i ≤ 6) : codimAtLeast (S i) 1 := by
    rcases normalFrequency_rankCodimension A B c hb hc σ ρ p ns v odd ψ nt i (by omega) with emp | ⟨_,dim⟩
    · exact Or.inl emp
    · refine Or.inr ⟨by decide,dim.trans ?_⟩
      exact_mod_cast (show 3-(i-3)≤3-1 by omega)
  have cut := codimAtLeast_union (codimAtLeast_union (each 4 (by decide) (by decide))
    (each 5 (by decide) (by decide))) (each 6 (by decide) (by decide))
  rcases cut with emp|⟨_,dim⟩
  · exact Or.inl emp
  · exact dimAtMost_of_affineDim_le _ dim

end DimensionGrowth.NineRegular
