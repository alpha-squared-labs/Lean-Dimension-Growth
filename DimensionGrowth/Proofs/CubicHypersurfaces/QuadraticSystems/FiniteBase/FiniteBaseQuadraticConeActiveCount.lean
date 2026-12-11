/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseQuadricRulingRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseActiveRadicalRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseRadicalActivityTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageBox
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPair
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! Complete projective counting for the four-output quadratic image
with an arbitrary active residual. Both scalar sums are taken on the
original finite field even when the cone frame exists only geometrically. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.FiniteBaseQuadricRuling
open EllipticArtinSchreier

theorem activeCone_correlation (gauss : Claim.quadraticAndScalarSums)
    (base : EtaleData) (ι : Coeff →+* ℂ) (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) :
    finiteBaseSmallImageCorrelation 4 (fun _ _ ↦ activeCone) := by
  obtain ⟨C,b,p,cp,nonopp⟩ := nonoppositeRows base ι orth fourier
  obtain ⟨d,_,opp⟩ := NormalForms.finiteBase_activeRadical_oppositeRows gauss 4 (by decide)
  refine ⟨C+2,b+d,p,quaternaryFiniteBaseTable 4++oppositeRankTable 8 singleLineOppositeCost,by linarith,?_,?_⟩
  · intro a mem
    rcases List.mem_append.mp mem with first|last
    · exact (quaternaryFiniteBaseTable_fifth 4 le_rfl (by decide) a first).trans_eq (by norm_num)
    rcases oppositeRankTable_mem last with rfl|⟨r,full,pos,le,par,rfl⟩
    · norm_num
    simpa only [oppositeRow,costRow,displacementCost,singleLineOppositeCost,ite_eq_right pos.ne'] using oppositeRow_budget le full par
  rintro k _ _ _ _ high F geo ⟨M,model,finite,square,no⟩ ψ nt odd
  obtain ⟨L,onto,val⟩ := model
  let K := Alg k
  have dims : finrank K (Vec K 8)=finrank K (Vec K 4 × Vec K 4) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k 8 4 4 :=
    ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,val⟩
  have ordinary := nonopp k high E M.independent rfl finite square ψ nt
  have id (h l) : E.original ψ h l true=scalarPiece ψ F Set.univ (fun _ _ a r ↦ a*r*(a+r)≠0) h l :=
    original_pair_scalarPiece E ψ h l
  simp only [id] at ordinary
  exact centeredCorrelation_rows_of_scalarRows F ψ nt cp.le (by norm_num : (0:ℝ)≤2) ordinary
    (opp k F ψ geo.1 ⟨M,⟨L,onto,val⟩,finite,no⟩ nt odd)

/-- All four-output finite-base binary squares, including active and
inactive common radical directions and all original vertex dimensions. -/
theorem quadraticCone_projective (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget)
    (difference : Claim.twoPrimeDifference) (gauss : Claim.quadraticAndScalarSums)
    (base : EtaleData) (ι : Coeff →+* ℂ) (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (cut : Claim.strongCoefficientCutoff)
    (seven : Claim.cubicSevenfolds) (small : Claim.basesThroughFive) (ternary : Claim.ternaryQuadricsOrRankOneSection)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    withEpsilon K n (fun F _ ↦ geomNormal F 4 4 (fun M ↦ M.base.Finite ∧ M.hasBinarySquareOutputs)) := by
  have all := finiteBaseSmallImage_allHeights_of_system budget difference 4 (fun _ _ ↦ activeCone)
    (activeCone_correlation gauss base ι orth fourier)
    (fun _ _ _ M _ h model hom ↦ M.activeNormalRadical_effective h.2.2 model hom)
    good cut seven activeCone_systemTests le_rfl (by decide) K n
  apply (((small K n).union (ternary K n).withEpsilon).union all).monoFamily
  rintro F B geo ⟨M,model,finite,sq⟩
  by_cases low : effective F≤7
  · exact Or.inl (Or.inl low)
  by_cases three : withNormal F 3 (fun f _ ↦ 5≤f)
  · exact Or.inl (Or.inr (Or.inr three))
  have active := M.activeNormalRadical_of_noTernary geo.1 (by omega) three model
  have cap := effective_le_presentation model
  simp only [finrank_prod,finrank_fin_fun] at cap
  rw [show effective (geometric F)=effective F from effective_baseChange (E:=Alg K) F] at cap
  exact Or.inr ⟨by omega,M,model,finite,sq,active⟩

/-- The geometric image can be given by its irreducible quadratic relation;
the coordinates realizing the cone are allowed to be defined only over the
algebraic closure of the fixed number field. -/
theorem quadricRelation_projective (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget)
    (difference : Claim.twoPrimeDifference) (gauss : Claim.quadraticAndScalarSums)
    (base : EtaleData) (ι : Coeff →+* ℂ) (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (cut : Claim.strongCoefficientCutoff)
    (seven : Claim.cubicSevenfolds) (small : Claim.basesThroughFive) (ternary : Claim.ternaryQuadricsOrRankOneSection)
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    withEpsilon K n (fun F _ ↦ geomNormal F 4 4 (fun M ↦ M.base.Finite ∧
      ∃ P : Poly (Alg K) 4,P.IsHomogeneous 2 ∧ Irreducible P ∧ aeval M.outputs P=0)) := by
  apply (quadraticCone_projective good budget difference gauss base ι orth fourier cut seven small ternary K n).monoFamily
  rintro F B geo ⟨M,model,finite,P,hom,irr,rel⟩
  exact ⟨M,model,finite,binarySquare_of_quadricRelation M finite hom irr rel⟩

end DimensionGrowth.FiniteBaseQuadricRuling
