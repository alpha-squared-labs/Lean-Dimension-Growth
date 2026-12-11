/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedOppositeRanks
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.ConicOppositeAverage
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollResidueRows
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianPullback
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeRankStrata
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantQuotientRows
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! The count with a base line and isolated points, opposite scalars in the original residue coordinates.
The Fourier transform is supported only on frequencies that vanish on
the vertex. The low-rank displacement set has the same codimension in
the original variables as in the effective quotient. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.LinePoint

/-- The residue system has the base line and possibly exterior points,
and it retains a nonzero geometric surface fibre. -/
@[expose] def contractedSystem {K : Type} [Field K] (M : NormalForms K 4 4) : Prop :=
  M.genericallyFinite ∧ ∃ U : Submodule K (Vec K 4),finrank K U=2 ∧ linearPoints U⊆M.base ∧
    (M.base \ linearPoints U).Finite ∧ ∃ y≠0,2≤affineDim (M.fiber y)

abbrev contractedFamily {k : Type} [Field k] {n : ℕ} (F : Poly k n) :=
  singularCodim F 3 ∧ geomNormal F 4 4 contractedSystem

private theorem singularFour {k : Type} [Field k] {F : Poly k 8} (cod : singularCodim F 3) :
    dimAtMost (singularCone (geometric F)) 4 := by
  obtain ⟨d,hd,room⟩ := cod
  obtain rfl : d=4 := by omega
  exact Or.inr ⟨4,hd,by decide⟩

private theorem higherChar {k : Type} [Field k] (high : 3<ringChar k) {j : ℕ} (lo : 0<j) (hi : j≤3) :
    (j:Alg k)≠0 := by
  intro zero
  exact (hi.trans_lt (high.trans_eq (Algebra.ringChar_eq k (Alg k)))).not_ge
    (Nat.le_of_dvd lo ((ringChar.spec (Alg k) j).mp zero))

theorem contractedOriginalOppositeRows (n : ℕ) (room : 8≤n) :
    let T := quotientFrequencyTable (n-8) (oppositeRankTable 8 eightVariableOppositeCost)
    ∃ b : ℕ, (∀ a∈T,(1+(1:ℝ)/4)*a.1-(1/4)*a.2≤(n:ℝ)-3-1/4) ∧
      ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n) (ψ : AddChar k ℂ),
        3<ringChar k → geoForm 3 F → contractedFamily F → ψ≠1 →
        rows (fun z : Vec k (n+n) ↦ if front z∈vertex F then 0 else
          scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z)) T b 2 := by
  intro T
  obtain ⟨b,base⟩ := eightVariable_oppositeRows
  obtain ⟨d,lift⟩ := scalarPiece_nonzeroQuotientRows 8 n b
  refine ⟨d,quotientFrequency_quarterExponent room _ (fun a ha ↦ (eightVariableOpposite_quarter a ha).trans_eq (by norm_num)),?_⟩
  rintro k _ _ F ψ char geo ⟨cod,shape⟩ nt
  obtain ⟨eff,G,L,onto,eq,geoG,model⟩ := SingleLineCubicScroll.residueQuotient _ char geo cod shape
  have nz (j : ℕ) (lo : 0<j) (hi : j≤3) : (j:k)≠0 := fun zero ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k j).mp zero))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have pull : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have effG : effective G=8 := (effective_baseChange (E:=Alg k) G).symm.trans
    ((surjectiveQuotient_effective P (geometricQuotient_surjective L onto) (F:=geometric F) (G:=geometric G)
      (fun x ↦ by rw [pull,eval_linearPullback])).symm.trans ((effective_baseChange (E:=Alg k) F).trans eff))
  let : NeZero (2:Alg k) := ⟨by simpa using higherChar char (j:=2) (by decide) (by decide)⟩
  let : NeZero (3:Alg k) := ⟨by simpa using higherChar char (j:=3) (by decide) (by decide)⟩
  have small := singularFour ((singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp cod)
  obtain ⟨M,has,gen,U,two,line,fin,y,ny,surface⟩ := model
  obtain ⟨low,mid⟩ := contractedDisplacementRanks M gen U two line fin y ny surface (geometric G) (geoG.1.map _) small has
  have ker := surjectiveQuotient_vertex_of_effective L onto G eq eff
  rw [ker,eq]
  simpa only [Set.preimage_univ,SetLike.mem_coe,LinearMap.mem_ker] using
    lift k L onto ψ nt G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) 2 _ (by norm_num)
      (base k G ψ geoG.1 effG nt (by omega) low mid)

/-- Both deleted endpoints use the same codimension-four exceptional
shift set, with a uniform complexity bound before the field is selected. -/
theorem contractedOriginalLowSupport (n : ℕ) : ∃ b : ℕ,∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
    3<ringChar k → geoForm 3 F → contractedFamily F →
    let S := {h | (hessian (geometric F) h).rank≤2}
    complexity S b ∧ codimAtLeast S 4 := by
  obtain ⟨b,size⟩ := hessianRankLt_complexity n 3
  refine ⟨b,?_⟩
  rintro k _ _ F char geo ⟨cod,shape⟩ S
  obtain ⟨_,G,L,onto,eq,geoG,M,model,gen,U,two,line,fin,y,ny,surface⟩ := SingleLineCubicScroll.residueQuotient _ char geo cod shape
  let : NeZero (2:Alg k) := ⟨by simpa using higherChar char (j:=2) (by decide) (by decide)⟩
  let : NeZero (3:Alg k) := ⟨by simpa using higherChar char (j:=3) (by decide) (by decide)⟩
  have small := singularFour ((singularCodim_surjectiveQuotient_of_pullback L onto eq 3).mp cod)
  have low := (contractedDisplacementRanks M gen U two line fin y ny surface (geometric G) (geoG.1.map _) small model).1
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  have sur := geometricQuotient_surjective L onto
  have pull : geometric F=linearPullback P (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have homG : (geometric G).IsHomogeneous 3 := geoG.1.map _
  have loci : S=P ⁻¹' {h | (hessian (geometric G) h).rank≤2} := by
    ext h
    change (hessian (geometric F) h).rank≤2 ↔ _
    rw [pull,cubicHessian_rank_surjectivePullback P sur homG]
    rfl
  exact ⟨by simpa only [S,Nat.lt_succ_iff] using size (Alg k) (geometric F) (geo.1.map _),
    loci ▸ codimAtLeast_surjectivePreimage P sur low⟩

end DimensionGrowth.LinePoint
