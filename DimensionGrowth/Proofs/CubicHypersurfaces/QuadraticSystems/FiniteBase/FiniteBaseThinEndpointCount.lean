/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageEndpointTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseActiveRadicalRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseRadicalActivityTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageBox
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! Original number-field counting for four or five independent outputs
with a five-dimensional exceptional endpoint parameter locus. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
open EllipticArtinSchreier

theorem NormalForms.thinThreeEndpoints_codim {k : Type} [Field k] {f : ℕ} (M : NormalForms k 4 f)
    (four : 4≤f) (thin : M.thinThreeEndpoints) : codimAtLeast (twoEndpointStratum M 3) (f-1) := by
  refine Or.inr ⟨by omega,?_⟩
  rw [show 4+f-(f-1)=5 by omega]
  apply affineDim_le_of_dimAtMost (dimAtMost_subset _ thin)
  intro z hz
  exact (show affineDim (twoEndpointFiber M (front z) (back z))=3 from hz.2).ge.trans
    (affineDim_mono fun _ h ↦ ⟨h.1,h.2.2.2⟩)

theorem finiteBaseThinEndpoints_correlation (gauss : Claim.quadraticAndScalarSums)
    (base : EtaleData) (ι : Coeff →+* ℂ) (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) :
    ∀ f : ℕ, 4≤f → f≤5 → finiteBaseSmallImageCorrelation f (fun _ _ M ↦ M.activeThinEndpoints) := by
  intro f lo hi
  have top := quaternaryFinite_topRankSupport _ fourier (geometricRanks_fibre base ι) f
  obtain ⟨C,b,p,cp,nonopp⟩ := quaternaryFinite_geometricNonoppositeRows_of_codim base ι orth f lo top
  obtain ⟨d,_,opp⟩ := NormalForms.finiteBase_activeRadical_oppositeRows gauss f lo
  refine ⟨C+2,b+d,p,quaternaryFiniteBaseTable f++oppositeRankTable (f+4) singleLineOppositeCost,by linarith,?_,?_⟩
  · intro a mem
    rcases List.mem_append.mp mem with first|last
    · exact (quaternaryFiniteBaseTable_fifth f lo (by omega) a first).trans_eq (by push_cast;ring)
    rcases oppositeRankTable_mem last with rfl|⟨r,full,pos,le,par,rfl⟩
    · simp only [Nat.cast_zero,mul_zero,sub_zero,Nat.cast_add,Nat.cast_ofNat]
      linarith [show (4:ℝ)≤f by exact_mod_cast lo]
    simpa only [oppositeRow,costRow,displacementCost,singleLineOppositeCost,ite_eq_right pos.ne'] using oppositeRow_budget le full par
  rintro k _ _ _ _ high F geo ⟨M,model,finite,thin,active⟩ ψ nt odd
  obtain ⟨L,onto,val⟩ := model
  let K := Alg k
  have dims : finrank K (Vec K (f+4))=finrank K (Vec K f × Vec K 4) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k (f+4) f 4 :=
    ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,val⟩
  have ordinary := nonopp k high E M.independent rfl finite (M.thinThreeEndpoints_codim lo thin) ψ nt
  have id (h l) : E.original ψ h l true=scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) h l :=
    original_pair_scalarPiece E ψ h l
  simp only [id] at ordinary
  exact centeredCorrelation_rows_of_scalarRows F ψ nt cp.le (by norm_num : (0:ℝ)≤2) ordinary
    (opp k F ψ geo.1 ⟨M,⟨L,onto,val⟩,finite,active⟩ nt odd)

theorem NormalForms.activeNormalRadical_originalEffective {K : Type} [Field K] [CharZero K] {n f : ℕ} {F : Poly K n} (M : NormalForms (Alg K) 4 f)
    (hom : F.IsHomogeneous 3) (model : M.hasModel (geometric F)) (active : M.activeOnNormalRadical) : effective F=f+4 := by
  rw [←effective_baseChange (E:=Alg K) F]
  obtain ⟨L,onto,values⟩ := model
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have section_eq (z) : L (R z)=z := DFunLike.congr_fun right z
  let C := splitEndpointCoordinates (Alg K) f 4
  let P := C.symm.toLinearMap.comp L
  let S := R.comp C.toLinearMap
  let G := linearPullback S (geometric F)
  have form (z) : eval z G=dot (C z).1 (M.mapValue (C z).2)+eval (C z).2 M.residual := by
    rw [show eval z G=eval (R (C z)) (geometric F) from eval_linearPullback S z _,values,section_eq]
  have val (z) : eval z (geometric F)=eval (P z) G := by rw [form,values];simp [P]
  exact (surjectiveQuotient_effective P (C.symm.surjective.comp onto) val).trans
    (M.activeNormalRadical_effective active ⟨C.toLinearMap,C.surjective,form⟩ (homogeneous_linearPullback S (hom.map _)))

theorem finiteBaseThinEndpoints_projective (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget)
    (difference : Claim.twoPrimeDifference) (gauss : Claim.quadraticAndScalarSums)
    (base : EtaleData) (ι : Coeff →+* ℂ) (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (cut : Claim.strongCoefficientCutoff)
    (seven : Claim.cubicSevenfolds) (small : Claim.basesThroughFive) (ternary : Claim.ternaryQuadricsOrRankOneSection)
    (K : Type) [Field K] [NumberField K] (f n : ℕ) (lo : 4≤f) (hi : f≤5) :
    withEpsilon K n (fun F _ ↦ geomNormal F 4 f (fun M ↦ M.base.Finite ∧ M.thinThreeEndpoints)) := by
  have all := finiteBaseSmallImage_allHeights_of_system budget difference f (fun _ _ M ↦ M.activeThinEndpoints)
    (finiteBaseThinEndpoints_correlation gauss base ι orth fourier f lo hi)
    (fun _ _ _ M _ h model hom ↦ M.activeNormalRadical_effective h.2.2 model hom)
    good cut seven (activeThinEndpoints_systemTests f) lo hi K n
  apply (((small K n).union (ternary K n).withEpsilon).union all).monoFamily
  rintro F B geo ⟨M,model,finite,thin⟩
  by_cases low : effective F≤7
  · exact Or.inl (Or.inl low)
  by_cases three : withNormal F 3 (fun f _ ↦ 5≤f)
  · exact Or.inl (Or.inr (Or.inr three))
  have active := M.activeNormalRadical_of_noTernary geo.1 (by omega) three model
  exact Or.inr ⟨M.activeNormalRadical_originalEffective geo.1 model active,M,model,finite,thin,active⟩

end DimensionGrowth
