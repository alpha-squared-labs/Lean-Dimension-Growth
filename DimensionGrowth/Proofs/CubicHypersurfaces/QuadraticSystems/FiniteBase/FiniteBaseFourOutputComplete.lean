/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernaryCentreBinarySquare
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageFourRemaining
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalPlaneImage
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry

/-! The small-image case for four normal variables with finite projective base. The centre pencil
of a base-free dominant ternary section gives either finitely many lines
or an actual binary-square block in the original four quadrics. -/
public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth
open EllipticArtinSchreier

theorem NormalForms.finiteBase_fourSmallImage_alternatives {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (M : NormalForms k 4 4) (finite : M.base.Finite) (small : ¬M.genericallyFinite) :
    M.thinThreeEndpoints ∨ M.hasBinarySquareOutputs := by
  obtain ⟨_,T,_,free,_,ident⟩ := M.finiteBase_dominantPlane le_rfl finite small
  obtain ⟨L,onto,width,values⟩ := fourTernary_projectionPencil T
  by_cases regular : ∃ u∈L.ker,(sixTernarySymmetric u).det≠0
  · left
    have ideal : vanishingIdeal k (Set.range M.mapValue)=vanishingIdeal k (Set.range T.mapValue) := by
      change vanishingIdeal k (Set.range (fun x i ↦ eval x (M.outputs i)))=vanishingIdeal k (Set.range (fun x i ↦ eval x (T.outputs i)))
      rw [polynomialOutput_relationIdeal M.outputs,polynomialOutput_relationIdeal T.outputs]
      ext P;exact (ident P).symm
    have dim := (T.baseFree_imageCone free).2
    have bound : affineDim (Set.range M.mapValue)≤4 := by rw [affineDim,ideal,←affineDim,dim];decide
    apply finiteBase_thinEndpoints_of_imageLines M le_rfl finite bound
    obtain ⟨E,cover⟩ := fourTernary_regularCentre_imageLines T free L width values regular
    refine ⟨E,?_⟩
    intro y v ny line
    by_cases prop : v∈k ∙ y
    · obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp prop
      exact Or.inl ⟨a,eq.symm⟩
    let W := k ∙ y ⊔ k ∙ v
    have dim : finrank k W=2 := by rw [Submodule.finrank_sup_span_singleton prop,finrank_span_singleton ny]
    refine Or.inr ⟨W,cover _ dim ?_,dim,(show k ∙ y≤W from le_sup_left) (Submodule.mem_span_singleton_self y),(show k ∙ v≤W from le_sup_right) (Submodule.mem_span_singleton_self v)⟩
    intro z hz
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [←ideal,add_comm];exact line a b
  right
  push Not at regular
  obtain ⟨P,i,unit,ne,block⟩ := fourTernary_singularCentre_block L width
    (fourTernary_projectionPencil_rank T free L values) regular
  exact fourTernary_singularCentre_binarySquare M T ident L onto values P i unit ne block

/-- The count for four normal variables with finite projective base with all independent-output
counts on the original number-field cubic, including every small image and every original vertex. -/
theorem finiteFourNormalBase_of_manuscriptInputs (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget)
    (difference : Claim.twoPrimeDifference) (gauss : Claim.quadraticAndScalarSums)
    (base : EtaleData) (ι : Coeff →+* ℂ) (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
    (fourier : Claim.fourierSupport (base.withGeometricRanks ι)) (small : Claim.basesThroughFive)
    (ground : Claim.descendedSingularPlane) (ternary : Claim.ternaryQuadricsOrRankOneSection)
    (seven : Claim.cubicSevenfolds) (cut : Claim.strongCoefficientCutoff) : Claim.finiteFourNormalBase := by
  apply (quaternaryFinite_iff_fourSmallImageRemaining good budget difference gauss base ι orth fourier small ground ternary seven cut).mpr
  intro K _ _ n
  apply (small K n).monoFamily
  rintro F _ _ ⟨⟨_,_,_,_,M,model,fin,no⟩,cone,thin⟩
  rcases M.finiteBase_fourSmallImage_alternatives fin no with h|h
  · exact (thin ⟨M,model,fin,h⟩).elim
  exact (cone ⟨M,model,fin,h⟩).elim

end DimensionGrowth
