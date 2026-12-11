/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageLines
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImagePlaneSection
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryImageLines
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBaseFreeCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalPlaneImage
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry

/-! A five-output small image has at most one projective line. The
base-free dominant ternary section identifies the full image ideal, so
this assertion bounds the endpoints of the original four-variable map. -/
public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth.NormalForms
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]

theorem finiteBase_fiveSmallImage_thin (M : NormalForms k 4 5) (finite : M.base.Finite)
    (small : ¬M.genericallyFinite) : M.thinThreeEndpoints := by
  obtain ⟨_,T,_,free,_,ident⟩ := M.finiteBase_dominantPlane (by decide) finite small
  have ideal : vanishingIdeal k (Set.range M.mapValue)=vanishingIdeal k (Set.range T.mapValue) := by
    change vanishingIdeal k (Set.range (fun x i ↦ eval x (M.outputs i)))=vanishingIdeal k (Set.range (fun x i ↦ eval x (T.outputs i)))
    rw [polynomialOutput_relationIdeal M.outputs,polynomialOutput_relationIdeal T.outputs]
    ext P
    exact (ident P).symm
  have dim := (T.baseFree_imageCone free).2
  have bound : affineDim (Set.range M.mapValue)≤4 := by
    rw [affineDim,ideal,←affineDim,dim]; decide
  apply finiteBase_thinEndpoints_of_imageLines M (by decide) finite bound
  rw [ideal]
  obtain ⟨L,c,onto,nc,ker,values⟩ := fiveTernary_projectionCentre T
  have low := baseFreeCentre_rank T free L c nc ker values
  have cap : (sixTernarySymmetric c).rank≤3 := Matrix.rank_le_width _
  by_cases two : (sixTernarySymmetric c).rank=2
  · obtain ⟨W,dim,_,classify⟩ := fiveTernary_rankTwo_uniqueLine T (by norm_num) L c onto ker values two
    refine ⟨{W},?_⟩
    intro y v ny line
    rcases classify y v ny line with prop|⟨yw,vw⟩
    · exact Or.inl prop
    exact Or.inr ⟨W,Finset.mem_singleton_self _,dim,yw,vw⟩
  exact ⟨∅,fun y v ny line ↦ Or.inl (fiveTernary_rankThree_noLine T (by norm_num) L c onto ker values (by omega) y v ny line)⟩

end DimensionGrowth.NormalForms
