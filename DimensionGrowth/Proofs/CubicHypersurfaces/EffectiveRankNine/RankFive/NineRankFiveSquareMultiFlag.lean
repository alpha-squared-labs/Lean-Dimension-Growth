/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquareOutputRanks
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquareFlagRows
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineFlagOutputRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquareMultiRegular
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineDescendedRegularAssembly
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient

/-! The original nonopposite row for every positive descended rank-five
flag with a square radical polar and at least two binary outputs. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankFive_multiSquareFlag_rows (gauss : Claim.quadraticAndScalarSums) (projection : Claim.projectScalarStrata) :
    ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k]
      [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],p₀<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
      ∀ (H U : Submodule k (Vec k 9)) (A : Submodule (Alg k) (Vec (Alg k) 9)),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) 5 → finrank k U=6 →
      (∃ d∈baseSpace U,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) → nineBinaryRankRestrictions (geometric F) A (baseSpace U) (baseSpace H) 5 →
      squareRadicalPolar (geometric F) A (baseSpace H) → ¬nonzeroSquareOutput (geometric F) (baseSpace U) (baseSpace H) →
      let O := {x : Vec (Alg k) 9 | x∉baseSpace H}
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ s r ↦ s*r*(s+r)≠0) (front z) (back z)) C b := by
  classical
  obtain ⟨C,b,p,cp,regular⟩ := nineRankFive_multiSquare_regularRows projection
  obtain ⟨K,j,nn,assemble⟩ := nineRankFive_descendedRegularToOriginal gauss C b cp
  refine ⟨K,j,max p 3,nn,?_⟩
  intro k _ _ _ _ _ char F hom eff H U A flag width active restr pure noSquare O
  have high : 3<ringChar k := (le_max_right ..).trans_lt char
  have size := high.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨D,ground⟩ := normalFlag_ground_of_span hom flag
  obtain ⟨E,M,B,c,sym,rk,bh,ch,span,hyper,form,output,kill⟩ := normalFlag_quadricBlockFrame_radical hom ground width
  have small := nineRankFive_squareGround_vertex hom flag width active restr pure noSquare
  have ranks := flagBlock_binaryRank_add_vertex hom ground E B bh span hyper output
  have two : 2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) := by
    change finrank k (U⊓sectionVertexSpace F H : Submodule k (Vec k (6+3)))≤4 at small
    omega
  obtain ⟨a,na,γ,ng,radical⟩ := rankFiveSquare_radicalGround hom flag width pure E M rk B span hyper output kill
  let L := E.trans (splitEndpointCoordinates k 6 3).symm
  let G := linearPullback L.symm.toLinearMap F
  have cub := homogeneous_linearPullback L.symm.toLinearMap hom
  have model (x : Vec k 6) (t : Vec k 3) : eval (Fin.append x t) G=quadricZeroCentreModel M B (fun z ↦ eval z c) x t := by
    rw [show G=_ from rfl,eval_linearPullback]
    change eval (E.symm ((splitEndpointCoordinates k 6 3) ((splitEndpointCoordinates k 6 3).symm (x,t)))) F=_
    rw [LinearEquiv.apply_symm_apply,form]
  have hit (v) : v∈H ↔ back (m:=6) (n:=3) (L v) 0=0 := by
    change v∈H ↔ Fin.append (E v).1 (E v).2 ((0:Fin 3).natAdd 6)=0
    rw [Fin.append_right,hyper]
  apply assemble k size F hom eff H U A flag width active L hit
  exact regular k ((le_max_left ..).trans_lt char) G cub M sym rk B bh two a na γ ng radical c ch model

end DimensionGrowth
