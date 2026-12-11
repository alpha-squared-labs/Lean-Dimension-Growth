/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularPairIncidence
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularDenseScalarSupport
import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceInput
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportStrata

/-! Scalar-fibre strata for the high-degree and sixth-rank supports in the
eighteen original displacement and frequency coordinates. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- At any geometric regular pair a nonzero sixth rank forces all the
original constant-frequency equations, independently of the displacement. -/
theorem geometricSixthFrequency_support : ∃ p₀ : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)],
    p₀<ringChar k → ∀ (A : Mat k 6),A.IsSymm → ∀ (B : Fin 6 → Poly k 2) (c : Poly k 3),
    (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (σ ρ p : Alg k),σ≠0 →
    {w : Vec (Alg k) (6+3) | referenceEtale.rank (scalarFamily A B c) ψ (Fin.append ![σ,ρ,p] w) 6≠0} ⊆
      constantFrequencySupport (A.map (algebraMap k (Alg k))) (fun j ↦ geometric (B j)) := by
  obtain ⟨p₀,van⟩ := scalarFamily_sixthRank_constant
  refine ⟨p₀,?_⟩
  intro k _ _ _ large A sym B c hb hc ψ nt σ ρ p ns w hit
  let η := algebraMap k (Alg k)
  let G := fun j ↦ geometric (B j)
  let v := front (n:=3) w
  let l := back (m:=6) w
  obtain ⟨a,flat⟩ := van k large A B c hb hc ψ (Fin.append ![σ,ρ,p] w) nt hit
  have actual (t : Vec (Alg k) 3) (keep : momentMask ρ p t) :
      σ*eval t (geometric c)+dot l t-quad (A.map η) (fun j ↦ σ*eval ![t 1,t 2] (G j)+v j)/(σ*t 0)=a := by
    have vals := scalarValues A B c σ ρ p w t ns
    have eq := (vals.2 keep).symm.trans (flat t (vals.1.mpr keep))
    simpa only [l,v,η,G,geometric,eval_map,coe_eval₂Hom] using eq
  obtain ⟨_,lz,_,iso,orth⟩ := (constantCriterion (A.map η) (sym.map η) G (fun j ↦ (hb j).map η)
    (geometric c) (hc.map η) σ ρ p ns v l a).mp actual
  exact ⟨⟨(mem_orthogonalFrequencySpace (A.map η) G v).mpr (fun z ↦ (orth z).2),iso⟩,lz⟩

/-- At fixed geometric scalars the regular locus above degree three has
one condition. A scalar fibre of dimension t admits O(q^t) scalar pairs. -/
theorem projectedHighRankStrata (projection : Claim.projectScalarStrata := projectScalarStrata) : ∃ (C : ℝ) (d : ℕ),∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)]
    (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3), (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    ∀ (ψ : AddChar k ℂ), ringChar k≠2 → ψ≠1 → ∀ (F : Poly (Alg k) (6+3)),F.IsHomogeneous 3 →
    ∀ t : ℕ,t≤2 →
    let T := pairIncidence F (highRankSupport A B c ψ)
    let V := {z | (T z).Nonempty ∧ affineDim (T z)=t}
    complexity V d ∧ codimAtLeast V (1-(2-t)) ∧ ∀ z∈V,CardBound {s : Vec k 2 | geomGrid (T z) s} (C*residueSize k^t) := by
  obtain ⟨b,size⟩ := highRankSupport_geometry
  obtain ⟨C,d,proj⟩ := pairIncidence_project b projection
  refine ⟨C,d,?_⟩
  intro k _ _ _ A B c hb hc ψ odd nt F cubic t ht
  obtain ⟨jointC,slices⟩ := size k A B c hb hc ψ odd nt
  exact proj k F cubic _ jointC 1 (by decide) (fun σ ρ p ns ↦ (slices σ ρ p ns).2) t ht

/-- The sixth rank costs six conditions for fixed scalars. After scalar
projection all strata have bounded complexity and their original rational
scalar-point counts are O(q^t). This yields four and five conditions for
scalar fibres of dimension zero and one, respectively. -/
theorem projectedSixthRankStrata (projection : Claim.projectScalarStrata := projectScalarStrata) : ∃ (p₀ : ℕ) (C : ℝ) (d : ℕ),∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)],
    p₀<ringChar k → ∀ (A : Mat k 6),A.IsSymm → A.det≠0 → ∀ (B : Fin 6 → Poly k 2) (c : Poly k 3),
    (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    2≤finrank (Alg k) (Submodule.span (Alg k) (Set.range (fun j ↦ geometric (B j)))) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (F : Poly (Alg k) (6+3)),F.IsHomogeneous 3 →
    ∀ t : ℕ,t≤2 →
    let T := pairIncidence F {z | referenceEtale.rank (scalarFamily A B c) ψ z 6≠0}
    let V := {z | (T z).Nonempty ∧ affineDim (T z)=t}
    complexity V d ∧ codimAtLeast V (6-(2-t)) ∧ ∀ z∈V,CardBound {s : Vec k 2 | geomGrid (T z) s} (C*residueSize k^t) := by
  obtain ⟨p₀,sub⟩ := geometricSixthFrequency_support
  obtain ⟨b,sz⟩ := fourier_rankSupport_complexity referenceEtale Fourier.referenceEtale_fourier 16
  obtain ⟨C,d,proj⟩ := pairIncidence_project b projection
  refine ⟨max 2 p₀,C,d,?_⟩
  intro k _ _ _ large A sym det B c hb hc rank ψ nt F cubic t ht
  let η := algebraMap k (Alg k)
  have inv : IsUnit (A.map η) := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [show (A.map η).det=η A.det from (η.map_det A).symm];exact det.isUnit.map η)
  have freq := (constantFrequencySupport_geometry (A.map η) (sym.map η) inv _ rank).2
  have jointC := sz k (3+(6+3)) 3 (scalarFamily A B c) ψ (ne_of_gt ((le_max_left ..).trans_lt large))
    (scalarFamily_bounded A B c hb hc) nt 6
  apply proj k F cubic _ jointC 6 (by decide) _ t ht
  intro σ ρ p ns
  have incl := sub k ((le_max_right ..).trans_lt large) A sym B c hb hc ψ nt σ ρ p ns
  rcases freq with emp|⟨hj,dim⟩
  · exact Or.inl (Set.subset_empty_iff.mp (emp ▸ incl))
  · exact Or.inr ⟨hj,(affineDim_mono incl).trans dim⟩

end DimensionGrowth.NineRegular
