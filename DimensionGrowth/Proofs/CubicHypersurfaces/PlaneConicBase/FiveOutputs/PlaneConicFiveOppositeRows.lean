/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicDoubleLineOppositeGeometry
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightVariableOppositeRows
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantQuotientRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeilBound
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! Quarter-scale opposite-scalar Fourier rows on the original finite field
for the geometric five-output conic, including a double line in singular codimension three. -/

public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

/-- Every row, including the extra dual equation for a full even-rank
scalar sum, satisfies the arithmetic test at scale one quarter. -/
theorem planeConicFive_oppositeQuarter :
    ∀ a∈oppositeRankTable 9 eightVariableOppositeCost, 5*a.1-a.2≤23 := by
  intro a mem
  rcases oppositeRankTable_mem mem with rfl | ⟨r,f,pos,lim,par,rfl⟩
  · norm_num
  · interval_cases r <;> cases f <;> norm_num [eightVariableOppositeCost] at *
    exact (by decide : ¬ Even 3) par

/-- A uniform complexity bound for all the opposite-scalar rows of `Claim.ternaryQuadricsOrRankOneSection`.
Only the two low-rank loci have to be estimated on the geometric
displacement space. The amplitude constant is two. -/
private theorem effectiveRows :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      (F : Poly k 9) (ψ : AddChar k ℂ), F.IsHomogeneous 3 → effective F=9 →
      ψ≠1 → ringChar k≠2 →
      codimAtLeast {h | (hessian (geometric F) h).rank≤2} 4 →
      codimAtLeast {h | (hessian (geometric F) h).rank≤4} 1 →
      rows (fun z : Vec k (9+9) ↦ if front z=0 then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
        (oppositeRankTable 9 eightVariableOppositeCost) b 2 := by
  obtain ⟨b,_,use⟩ := oppositeCubic_rankRows quadraticAndScalarSums_proved 9 eightVariableOppositeCost
    (fun r _ ↦ by unfold eightVariableOppositeCost; split <;> first | decide | split <;> decide)
  refine ⟨b,?_⟩
  intro k _ _ _ _ F ψ hom eff nt odd low mid
  have costs (r : ℕ) : codimAtLeast {h | h∉(⊥ : Submodule (Alg k) (Vec (Alg k) 9)) ∧
      (hessian (geometric F) h).rank=r} (eightVariableOppositeCost r) := by
    unfold eightVariableOppositeCost
    split_ifs with two four
    · exact codim_subset (fun _ h ↦ h.2.le.trans two) low le_rfl
    · exact codim_subset (fun _ h ↦ h.2.le.trans four) mid le_rfl
    · exact Or.inr ⟨by decide,(affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _)⟩
  let φ := algebraMap k (Alg k)
  have origin (h : Vec k 9) : geomGrid (⊥ : Submodule (Alg k) (Vec (Alg k) 9)) h ↔ h=0 := by
    change extendVec φ h=0 ↔ _
    exact ⟨fun eq ↦ funext fun i ↦ φ.injective ((congrFun eq i).trans φ.map_zero.symm),
      fun eq ↦ by ext; simp [eq,extendVec]⟩
  simpa only [origin] using use k F ψ ⊥ hom eff nt odd costs

/-- The rank of the marked conic is measured after base change, while the
cubic, additive character and all Fourier frequencies live over k. -/
theorem planeConicFive_effectiveOppositeRows (s : PlaneConicFiveRankCase := .rankAtLeastTwo) :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] (G : Poly k 9) (ψ : AddChar k ℂ),
      3<ringChar k → G.IsHomogeneous 3 → effective G=9 → ψ≠1 →
      s.standard G →
      rows (fun z : Vec k (9+9) ↦ if front z=0 then 0 else
        scalarPiece ψ G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
        (oppositeRankTable 9 eightVariableOppositeCost) b 2 := by
  obtain ⟨b,use⟩ := effectiveRows
  refine ⟨b,?_⟩
  intro k _ _ G ψ char hom eff nt model
  have nz (i : ℕ) (lo : 0 < i) (hi : i≤3) : (i:k)≠0 := fun zero ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k i).mp zero))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  obtain ⟨low,mid⟩ := planeConicFive_standardOppositeGeometry s G char hom model
  exact use k G ψ hom eff nt (by omega) low mid

/-- Restoring any number of vertex variables preserves the quarter-scale
budget on the actual original displacements outside the vertex. -/
theorem planeConicFive_originalOppositeRows (n : ℕ) (room : 9≤n) (s : PlaneConicFiveRankCase := .rankAtLeastTwo) :
    let T := quotientFrequencyTable (n-9) (oppositeRankTable 9 eightVariableOppositeCost)
    ∃ b : ℕ, (∀ a∈T,(1+(1:ℝ)/4)*a.1-(1/4)*a.2≤(n:ℝ)-3-1/4) ∧
      ∀ (k : Type) [Field k] [Fintype k] (G : Poly k 9) (F : Poly k n)
      (L : Vec k n →ₗ[k] Vec k 9) (ψ : AddChar k ℂ), 3<ringChar k → ψ≠1 →
      Function.Surjective L → F=linearPullback L G → G.IsHomogeneous 3 → effective G=9 →
      s.standard G →
      rows (fun z : Vec k (n+n) ↦ if front z∈vertex F then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) T b 2 := by
  intro T
  obtain ⟨c,base⟩ := planeConicFive_effectiveOppositeRows s
  obtain ⟨b,lift⟩ := scalarPiece_nonzeroQuotientRows 9 n c
  refine ⟨b,quotientFrequency_quarterExponent room _ (fun w hw ↦ (planeConicFive_oppositeQuarter w hw).trans_eq (by norm_num)),?_⟩
  intro k _ _ G F L ψ char nt onto eq hom eff model
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have baseEq : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have rank : effective F=9 := (effective_baseChange (E:=Alg k) F).symm.trans
    ((surjectiveQuotient_effective P (geometricQuotient_surjective L onto) (F:=geometric F) (G:=geometric G) (fun x ↦ by
      rw [baseEq,eval_linearPullback])).trans ((effective_baseChange (E:=Alg k) G).trans eff))
  have ker := surjectiveQuotient_vertex_of_effective L onto G eq rank
  rw [ker]
  simp only [SetLike.mem_coe,LinearMap.mem_ker]
  rw [eq]
  simpa only [Set.preimage_univ] using lift k L onto ψ nt G Set.univ
    (fun _ _ a r ↦ r≠0 ∧ a= -r) 2 _ (by norm_num) (base k G ψ char hom eff nt model)

end DimensionGrowth
