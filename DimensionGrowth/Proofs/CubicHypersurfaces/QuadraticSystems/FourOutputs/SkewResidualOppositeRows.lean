/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.SkewResidualSegreFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! The eight effective variables and the opposite-scalar rank strata of
the first family of `Claim.skewLinesOrConic`, including the original vertex and an arbitrary
residual in the four normal variables. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

private theorem skewTensor_effective {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]
    {F : Poly k 8} (hom : F.IsHomogeneous 3) (M : NormalForms k 4 4) (model : M.hasModel F)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) : effective F=8 := by
  obtain ⟨L,onto,form⟩ := model
  have dim : finrank k (Vec k 8)=finrank k (Vec k 4 × Vec k 4) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr onto,onto⟩
  have vertexEq : vertex F={0} := by
    apply M.vertex_eq_zero_of_normal L onto form e.injective
    intro h hv
    have member : h∈(cubicHessianMap F).ker := (cubicHessianMap_ker hom).symm ▸ hv
    have zero : hessian F h=0 := (cubicHessianMap_apply hom h).symm.trans member
    have cap := normalModel_displacementCrossRank M F hom e form h
    rw [zero,Matrix.rank_zero] at cap
    exact (segreFour_lowJacobian M tensor (e h).2).1 (by omega)
  obtain ⟨same,total⟩ := vertex_kernel_rank F
  have trivial : (Fintype.linearCombination k (fun i ↦ pderiv i F)).ker=⊥ :=
    SetLike.coe_injective (same.symm.trans vertexEq)
  rwa [trivial,finrank_bot,add_zero] at total

/-- Both skew lines and the actual residual model are retained in the
eight-variable quotient over the ground residue field. -/
theorem twoSkew_residueQuotient {k : Type} [Field k] [Fintype k] {n : ℕ} {F : Poly k n}
    (char : 3<ringChar k) (geo : geoForm 3 F) (model : geomNormal F 4 4 (fun M ↦ twoSkew M.base)) :
    effective F=8 ∧ ∃ (G : Poly k 8) (L : Vec k n →ₗ[k] Vec k 8), Function.Surjective L ∧
      F=linearPullback L G ∧ geoForm 3 G ∧ geomNormal G 4 4 (fun M ↦ twoSkew M.base) := by
  have odd : (2:k)≠0 := Ring.two_ne_zero (by omega)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr odd⟩
  apply normalForms_residueQuotient _ _ char geo model
  intro M W skew pres hom
  obtain ⟨N,form,tensor⟩ := twoSkew_tensorModel M pres skew
  exact skewTensor_effective hom N form tensor

/-- Nonvertex displacements and all original dual frequencies satisfy the
quarter-scale opposite table with amplitude constant two. -/
theorem twoSkew_originalOppositeRows (n : ℕ) :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n) (ψ : AddChar k ℂ),
      3<ringChar k → geoForm 3 F → ψ≠1 → geomNormal F 4 4 (fun M ↦ twoSkew M.base) →
      rows (fun z : Vec k (n+n) ↦ if front z∈vertex F then 0 else
        scalarPiece ψ F Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) (front z) (back z))
        (quotientFrequencyTable (n-8) (oppositeRankTable 8 eightVariableOppositeCost)) b 2 := by
  obtain ⟨b,use⟩ := eightVariable_oppositeRows
  obtain ⟨d,lift⟩ := scalarPiece_nonzeroQuotientRows 8 n b
  refine ⟨d,?_⟩
  intro k _ _ F ψ char geo nt model
  obtain ⟨rank,G,L,onto,eq,geoG,shape⟩ := twoSkew_residueQuotient char geo model
  have nz (j : ℕ) (lo : 0 < j) (hi : j≤3) : (j:k)≠0 := fun zero ↦
    (hi.trans_lt char).not_ge (Nat.le_of_dvd lo ((ringChar.spec k j).mp zero))
  let : NeZero (2:k) := ⟨by simpa using nz 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨by simpa using nz 3 (by decide) (by decide)⟩
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  obtain ⟨M,pres,tensor⟩ := twoSkew_residueModel shape
  obtain ⟨low,mid⟩ := segreFour_displacementRanks (geoG.1.map _) M pres tensor
  have eff := (effective_baseChange (E:=Alg k) G).symm.trans (skewTensor_effective (geoG.1.map _) M pres tensor)
  have table := use k G ψ geoG.1 eff nt (by omega) low (codim_subset (Set.Subset.rfl) mid (by decide))
  rw [surjectiveQuotient_vertex_of_effective L onto G eq rank,eq]
  simpa only [Set.preimage_univ,SetLike.mem_coe,LinearMap.mem_ker] using
    lift k L onto ψ nt G Set.univ (fun _ _ a r ↦ r≠0 ∧ a= -r) 2 _ (by norm_num) table

end DimensionGrowth
