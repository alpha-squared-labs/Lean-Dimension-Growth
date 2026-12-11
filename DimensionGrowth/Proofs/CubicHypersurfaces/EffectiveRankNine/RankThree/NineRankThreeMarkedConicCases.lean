/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicCubicRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicActiveRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicSilentOriginalRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicSingularSpace
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicMarkedDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagBlockFrame
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreEssential
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient

/-! Every descended rank-three conic whose common polar axis lies in
the distinguished hyperplane yields one of the original-field row
theorems or a five-dimensional geometric singular linear space. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankThree_markedConic_cases {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)]
    (char : 3<ringChar k) (F : Poly k 9) (hom : F.IsHomogeneous 3) (eff : effective F=9)
    (H U : Submodule k (Vec k 9)) (A : Submodule (Alg k) (Vec (Alg k) 9))
    (flag : normalFlag (geometric F) A (baseSpace U) (baseSpace H) 3) (width : finrank k U=6)
    (axis : transverseRadicalPolarKernel (geometric F) A (baseSpace U))
    (marked : ¬transverseRadicalPolarKernel (geometric F) A (baseSpace H)) :
    hasActiveConicAxis F H ∨ hasCubicConicAxis F H ∨ hasNonflatConicAxis F H ∨ hasSingularLinearSpace (geometric F) 5 := by
  obtain ⟨D,ground⟩ := normalFlag_ground_of_span hom flag
  obtain ⟨E,M,B,c,sym,rank,bh,ch,span,hyper,form,output,kill⟩ := normalFlag_quadricBlockFrame_radical hom ground width
  let L := E.trans (splitEndpointCoordinates k 6 3).symm
  let G := linearPullback L.symm.toLinearMap F
  have model (x : Vec k 6) (t : Vec k 3) : eval (Fin.append x t) G=quadricZeroCentreModel M B (fun z ↦ eval z c) x t := by
    have pre : L.symm (Fin.append x t)=E.symm (x,t) := by
      change E.symm ((splitEndpointCoordinates k 6 3) ((splitEndpointCoordinates k 6 3).symm (x,t)))=_
      rw [LinearEquiv.apply_symm_apply]
    rw [show G=_ from rfl,eval_linearPullback,show L.symm.toLinearMap (Fin.append x t)=E.symm (x,t) from pre,form]
  have hit (v) : v∈H ↔ back (m:=6) (n:=3) (L v) 0=0 := by
    change v∈H ↔ Fin.append (E v).1 (E v).2 ((0:Fin 3).natAdd 6)=0
    rw [Fin.append_right,hyper]
  have eq : F=linearPullback L.toLinearMap G := frame_inverse_pullback L F
  have full : effective G=9 := le_antisymm (effective_le_variables G) (eff.symm.le.trans (eq ▸ effective_pullback_le_effective L.toLinearMap G))
  have size := char.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have ess := quadricZeroCentre_tangentEssential_of_effective size G (homogeneous_linearPullback _ hom) full M sym B _ model
  obtain ⟨V⟩ := nineRankThree_conicQuotient hom flag axis E M rank B bh ess span output kill
  have hu := nineRankThree_conicMarkedAxis hom flag axis marked E M B V span hyper output kill
  by_cases active : quadricZeroCentreOutputs B V.axis≠0
  · exact Or.inl ⟨L,M,B,V,c,hit,sym,rank,bh,ch,model,hu,active⟩
  have silent := not_not.mp active
  by_cases cubic : eval V.axis c≠0
  · exact Or.inr (Or.inl ⟨L,M,B,V,c,hit,sym,rank,bh,ch,model,hu,fun i ↦ congrFun silent i,cubic⟩)
  let f := M.mulVecLin
  obtain ⟨j,retract⟩ := f.range.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr f.range.injective_subtype)
  obtain ⟨r,inverse⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let J := r.comp j
  have inv (v : Vec k 6) (hv : v∈f.range) : M*ᵥJ v=v := by
    let a : f.range := ⟨v,hv⟩
    have ja : j v=a := DFunLike.congr_fun retract a
    change f (r (j v))=v
    rw [ja]
    exact congrArg Subtype.val (DFunLike.congr_fun inverse a)
  by_cases test : ∃ t,¬V.flatSlope c J t
  · exact Or.inr (Or.inr (Or.inl ⟨L,M,B,V,c,hit,sym,rank,bh,ch,model,hu,silent,J,inv,test⟩))
  exact Or.inr (Or.inr (Or.inr (nineRankThree_conicSingularSpace size.le F hom L M sym rank B bh V c ch model hu silent
    (not_not.mp cubic) J (fun t ↦ by_contra fun bad ↦ test ⟨t,bad⟩))))

end DimensionGrowth
