/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveOppositeRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveResidueModel
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeRankStrata
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports

/-! The original displacement and frequency table, and its low-rank
displacement support, directly from the marked scheme-theoretic conic. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The original residue quotient carries both the required marked rank and,
when used, the singular codimension of the reduced equation. -/
theorem planeConicFive_oppositeQuotient (s : PlaneConicFiveRankCase) {k : Type} [Field k] [Fintype k]
    {n : ℕ} (F : Poly k n) (char : 3<ringChar k) (geo : geoForm 3 F) (h : s.marked F) :
    effective F=9 ∧ ∃ (G : Poly k 9) (L : Vec k n →ₗ[k] Vec k 9), Function.Surjective L ∧
      F=linearPullback L G ∧ geoForm 3 G ∧ effective G=9 ∧ s.standard G := by
  obtain ⟨eff,G,L,sur,eq,hG,eG,model⟩ := planeConicFive_residueQuotient F char geo (s.data h).1
  refine ⟨eff,G,L,sur,eq,hG,eG,?_⟩
  cases s with
  | rankAtLeastTwo => exact model
  | singularCodimThree => exact ⟨(singularCodim_surjectiveQuotient_of_pullback L sur eq 3).mp h.1,model⟩

/-- Every nonvertex displacement and every frequency of the original
residue cubic satisfy the same table, uniformly in all the marked data. -/
theorem planeConicFive_markedOppositeRows (n : ℕ) (room : 9≤n) (s : PlaneConicFiveRankCase := .rankAtLeastTwo) :
    let T := quotientFrequencyTable (n-9) (oppositeRankTable 9 eightVariableOppositeCost)
    ∃ b : ℕ, (∀ a∈T,(1+(1:ℝ)/4)*a.1-(1/4)*a.2≤(n:ℝ)-3-1/4) ∧
      ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n) (ψ : AddChar k ℂ),
        3<ringChar k → geoForm 3 F → s.marked F → ψ≠1 →
        rows (fun z : Vec k (n+n) ↦ if front z∈vertex F then 0 else
          scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) T b 2 := by
  intro T
  obtain ⟨b,cost,use⟩ := planeConicFive_originalOppositeRows n room s
  refine ⟨b,cost,?_⟩
  intro k _ _ F ψ char geo marked nt
  obtain ⟨_,G,L,onto,eq,geoG,effG,shape⟩ := planeConicFive_oppositeQuotient s F char geo marked
  exact use k G F L ψ char nt onto eq geoG.1 effG shape

/-- The same codimension-four support for the low shifts applies in the
original coordinates. Its complexity is uniform before the field is chosen. -/
theorem planeConicFive_originalLowSupport (n : ℕ) (s : PlaneConicFiveRankCase := .rankAtLeastTwo) : ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k n),3<ringChar k → geoForm 3 F → s.marked F →
    let S := {h | (hessian (geometric F) h).rank≤2}
    complexity S b ∧ codimAtLeast S 4 := by
  obtain ⟨b,size⟩ := hessianRankLt_complexity n 3
  refine ⟨b,?_⟩
  intro k _ _ F char geo shape S
  obtain ⟨_,G,L,onto,eq,geoG,_,model⟩ := planeConicFive_oppositeQuotient s F char geo shape
  have low := (planeConicFive_standardOppositeGeometry s G char geoG.1 model).1
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have sur := geometricQuotient_surjective L onto
  have pull : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have homG : (geometric G).IsHomogeneous 3 := geoG.1.map _
  have loci : S=P ⁻¹' {x | (hessian (geometric G) x).rank≤2} := by
    ext h
    change (hessian (geometric F) h).rank≤2 ↔ _
    rw [pull,cubicHessian_rank_surjectivePullback P sur homG]
    rfl
  exact ⟨by simpa only [S,Nat.lt_succ_iff] using size (Alg k) (geometric F) (geo.1.map _),
    loci ▸ codimAtLeast_surjectivePreimage P sur low⟩

end DimensionGrowth
