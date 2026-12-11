/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarSliceMoment
import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierReferenceFrequencySupports
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportStrata
import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericJumpHypersurface
import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightReferenceSeedDetection
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleTraceRealization
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientMarkedProjection

/-! Joint construction and geometric slice dimensions of the weight-five
stratum from `Claim.detectTopWeight`, including scalar triples that do not descend to k. -/
public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth.NineRegular
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k]

def weightFiveBase (Z : Phase k (3+(6+3)) 3) (ψ : AddChar k ℂ) : Set (Vec (Alg k) (3+(6+3))) :=
  {z | front (n:=9) z 0≠0 ∧ referenceEtale.rank Z ψ z 6=0}

def weightFiveSupport (Z : Phase k (3+(6+3)) 3) (ψ : AddChar k ℂ) : Set (Vec (Alg k) (3+(6+3))) :=
  {z | z∈weightFiveBase Z ψ ∧ referenceEtale.weightRank Z ψ z 5 5≠0}

private theorem sliceComplexity (K : Type) [Field K] (a : Vec K 3) :
    complexity {z : Vec K (3+(6+3)) | front z=a} 16 := by
  let q (i : Fin 3) : Poly K (3+(6+3)) := X (i.castAdd 9)-C (a i)
  let T : Chart K (3+(6+3)) := ⟨List.ofFn q,[]⟩
  have bd : T.bounded 3 := by
    refine ⟨by simp [T],?_⟩
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (show f∈List.ofFn q by simpa [T] using hf)
    exact (totalDegree_sub ..).trans (by simp)
  have spec : T.carrier={z | front (n:=9) z=a} := by
    ext z
    have evalq (i : Fin 3) : eval z (q i)=z (i.castAdd 9)-a i := by simp only [q,eval_sub,eval_X,eval_C]
    constructor
    · intro hz
      exact funext fun i ↦ sub_eq_zero.mp ((evalq i).symm.trans (hz.1 (q i) (List.mem_ofFn.mpr ⟨i,rfl⟩)))
    · intro hz
      refine ⟨?_,by simp [T]⟩
      intro P hP
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (show P∈List.ofFn q from hP)
      rw [evalq,sub_eq_zero];exact congrFun hz i
  exact spec ▸ (Chart.complexity_carrier bd).enlarge (by decide)

private theorem baseComplexity : ∃ d : ℕ,∀ (k : Type) [Field k] [Fintype k]
    (Z : Phase k (3+(6+3)) 3) (ψ : AddChar k ℂ), ringChar k≠2 → Z.bounded 16 → ψ≠1 →
      complexity (weightFiveBase Z ψ) d := by
  obtain ⟨b,sz⟩ := fourier_rankSupport_complexity referenceEtale Fourier.referenceEtale_fourier 16
  obtain ⟨d,compl⟩ := constructibleComplement_bound (3+(6+3)) b
  refine ⟨15+d+15*d,?_⟩
  intro k _ _ Z ψ odd small nt
  have cut := Fourier.principalCut_complexity (X ((0:Fin 3).castAdd 9) : Poly (Alg k) (3+(6+3))) (totalDegree_X _).le
  have nc := compl (Alg k) _ (sz k (3+(6+3)) 3 Z ψ odd small nt 6)
  have eq : weightFiveBase Z ψ={z | eval z (X ((0:Fin 3).castAdd 9))≠0} ∩ {z | referenceEtale.rank Z ψ z 6≠0}ᶜ := by
    ext z
    simp [weightFiveBase,front]
  rw [eq]
  exact cut.inter nc

/-- A uniform fourth moment on every extension-valued scalar slice controls
the weight-five support in the nine original frequencies. -/
theorem weightFive_geometry_of_sliceMoments : ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k]
    (A : Mat k 6) (B : Fin 6 → Poly k 2) (c : Poly k 3),(∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    ∀ (ψ : AddChar k ℂ),ringChar k≠2 → ψ≠1 → ∀ D : ℝ,0≤D →
    (∀ (E : Type) [Field E] [Fintype E] [Algebra k E] [FiniteDimensional k E]
      (ι : E →ₐ[k] Alg k) (σ ρ p : E),σ≠0 → ∑ w : Vec E (6+3),
        ‖extensionSum (scalarFamily A B c) ι ψ (Fin.append ![σ,ρ,p] w)‖^4≤D*residueSize E^15) →
    let Z := scalarFamily A B c
    complexity (weightFiveSupport Z ψ) b ∧ ∀ (a : Vec (Alg k) 3), a 0≠0 →
      codimAtLeast {w : Vec (Alg k) (6+3) | Fin.append a w∈weightFiveSupport Z ψ} 4 := by
  obtain ⟨d,base⟩ := baseComplexity
  have support := geometricRanks_fourierSupport_of_perverseFourier referenceEtaleSeed
    geometricCoefficientEmbedding Fourier.referenceEtale_fourier
  have detect := referenceEtale_topWeightDetection support Deligne.referenceEtale_traceAndWeights
  let c₀ := max 16 (d+16+d*16)
  obtain ⟨b,applyMoment⟩ := detect c₀
  refine ⟨b,?_⟩
  intro k _ _ A B c hb hc ψ odd nt D posD cap Z
  have small := scalarFamily_bounded A B c hb hc
  have boundedZ : Z.bounded c₀ := ⟨small.1.enlarge (le_max_left ..),small.2.1.enlarge (le_max_left ..),
    small.2.2.1.enlarge (le_max_left ..),small.2.2.2⟩
  have bc := base k Z ψ odd small nt
  have applyZ := applyMoment k (3+(6+3)) 3 Z ψ 5
  have cut (z : Vec (Alg k) (3+(6+3))) (hz : z∈weightFiveBase Z ψ) (j : ℕ) (hj : 5<j) : referenceEtale.rank Z ψ z j=0 := by
    by_cases eq : j=6
    · exact eq ▸ hz.2
    · apply geometricGraphRanks_above_dimension referenceEtaleGraphSeed geometricCoefficientEmbedding Z small z odd ψ (d:=3)
        ((affineDim_mono (Set.subset_univ (Z.domain z))).trans_eq (affineDim_univ 3))
      omega
  have join := applyZ 18 odd nt boundedZ (scalarFamily_definedOver A B c) (weightFiveBase Z ψ)
    (bc.enlarge (by dsimp [c₀];omega)) cut ⟨D,fun E _ _ _ _ ι ↦ by
      simpa only [Z,zpow_ofNat] using momentOnJointScalarBase_of_bound A B c ψ ι D posD
        (cap E ι) (weightFiveBase Z ψ) (fun _ hz ↦ hz.1)⟩
  refine ⟨join.2,?_⟩
  intro a na
  let V := weightFiveBase Z ψ∩{z | front (n:=9) z=a}
  have cv := bc.inter (sliceComplexity (Alg k) a)
  have onSlice := applyZ 15 odd nt boundedZ (scalarFamily_definedOver A B c) V (cv.enlarge (le_max_right ..))
    (fun z hz ↦ cut z hz.1) ⟨D,fun E _ _ _ _ ι ↦ by
      simpa only [Z,zpow_ofNat] using momentOnGeometricSlice_of_bound A B c ψ ι D posD
        (cap E ι) V a na (fun _ hz ↦ hz.2)⟩
  let L := LinearMap.funLeft (Alg k) (Alg k) (Fin.natAdd 3 : Fin (6+3) → Fin (3+(6+3)))
  let W := {z | z∈V ∧ referenceEtale.weightRank Z ψ z 5 5≠0}
  have inc : {w | Fin.append a w∈weightFiveSupport Z ψ}⊆L '' W := by
    intro w hw
    exact ⟨Fin.append a w,⟨⟨hw.1,funext (Fin.append_left a w)⟩,hw.2⟩,funext (Fin.append_right a w)⟩
  have dw : dimAtMost W (5:ℕ) := onSlice.1
  exact Or.inr ⟨by decide,((affineDim_mono inc).trans (linearImage_affineDim_le L W)).trans (affineDim_le_of_dimAtMost dw)⟩

/-- The joint weight-five locus on the sixth-rank-zero open is constructive
with uniform complexity. Every fixed geometric triple cuts out a locus of
dimension at most five in the nine frequencies. -/
theorem geometricWeightFive_geometry (moment : Claim.twoOutputMoment := twoOutputMoment) : ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k]
    (A : Mat k 6),A.IsSymm → A.det≠0 → ∀ (B : Fin 6 → Poly k 2) (c : Poly k 3),
    (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    2≤finrank k (Submodule.span k (Set.range B)) → ∀ (ψ : AddChar k ℂ), ringChar k≠2 → ψ≠1 →
    let Z := scalarFamily A B c
    complexity (weightFiveSupport Z ψ) b ∧ ∀ (a : Vec (Alg k) 3), a 0≠0 →
      codimAtLeast {w : Vec (Alg k) (6+3) | Fin.append a w∈weightFiveSupport Z ψ} 4 := by
  obtain ⟨D,pos,cap⟩ := geometricScalarMoment_of_input moment
  obtain ⟨b,applyMoment⟩ := weightFive_geometry_of_sliceMoments
  exact ⟨b,fun k _ _ A sym det B c hb hc rank ψ odd nt ↦ applyMoment k A B c hb hc ψ odd nt D pos
    (fun E _ _ _ _ ι ↦ cap k E ι ψ nt odd A sym det B hb rank c hc)⟩

/-- The actual weight-five scalar strata in the original displacement and
frequency project with codimension four minus the scalar dimension loss.
The same strata bound the number of original scalar pairs over each point. -/
theorem projectedWeightFiveStrata (moment : Claim.twoOutputMoment := twoOutputMoment)
    (projection : Claim.projectScalarStrata := projectScalarStrata) : ∃ (C : ℝ) (b : ℕ),∀ (k : Type) [Field k] [Fintype k] [NeZero (2:Alg k)]
    (A : Mat k 6),A.IsSymm → A.det≠0 → ∀ (B : Fin 6 → Poly k 2) (c : Poly k 3),
    (∀ i,(B i).IsHomogeneous 2) → c.IsHomogeneous 3 →
    2≤finrank k (Submodule.span k (Set.range B)) → ∀ (ψ : AddChar k ℂ),ringChar k≠2 → ψ≠1 →
    ∀ (F : Poly (Alg k) (6+3)),F.IsHomogeneous 3 → ∀ t : ℕ,t≤2 →
    let T := pairIncidence F (weightFiveSupport (scalarFamily A B c) ψ)
    let V := {z | (T z).Nonempty ∧ affineDim (T z)=t}
    complexity V b ∧ codimAtLeast V (4-(2-t)) ∧ ∀ z∈V,CardBound {s : Vec k 2 | geomGrid (T z) s} (C*residueSize k^t) := by
  obtain ⟨d,size⟩ := geometricWeightFive_geometry moment
  obtain ⟨C,b,projection⟩ := pairIncidence_project d projection
  refine ⟨C,b,?_⟩
  intro k _ _ _ A sym det B c hb hc rank ψ odd nt F cubic t ht
  obtain ⟨cx,cs⟩ := size k A sym det B c hb hc rank ψ odd nt
  exact projection k F cubic _ cx 4 (by decide) (fun σ ρ p ns ↦ cs ![σ,ρ,p] ns) t ht

end DimensionGrowth.NineRegular
