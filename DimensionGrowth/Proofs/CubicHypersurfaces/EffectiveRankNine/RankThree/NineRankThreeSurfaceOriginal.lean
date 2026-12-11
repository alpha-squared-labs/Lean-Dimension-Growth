/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeSurfaceFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeContractedRegular
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeUncontractedRegular
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicOriginal
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagBlockFrame
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreEssential
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient

/-! For an original rank-three marked flag with no common polar factor or
external common polar kernel, both original H-open endpoints admit the regular-centre fifth-scale rows. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankThree_surface_regularOriginalRows (projection : Claim.projectScalarStrata) :
    ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],p₀<ringChar k →
    ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 → ∀ (H U : Submodule k (Vec k 9)) (A : Submodule (Alg k) (Vec (Alg k) 9)),
    normalFlag (geometric F) A (baseSpace U) (baseSpace H) 3 → finrank k U=6 →
    noCommonRadicalHyperplane (geometric F) A (baseSpace U) → ¬transverseRadicalPolarKernel (geometric F) A (baseSpace U) →
    let O := {x : Vec (Alg k) 9 | x∉baseSpace H}
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
      if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
      scalarPiece ψ F {x | geomGrid O x} (fun h x s r ↦ s*r*(s+r)≠0 ∧ x+(r/(s+r)) • h∉H) (front z) (back z)) C b := by
  obtain ⟨A,b,p,na,smoothRows⟩ := nineRankThree_smoothMember_regularRows projection
  let K := max (16:ℝ) A
  let e := max (18+2*(18+39)+2) b
  obtain ⟨j,lift⟩ := nineRegular_hyperplanePullback e
  have nn : 0≤K := na.trans (le_max_right ..)
  refine ⟨K,j,max p 3,nn,?_⟩
  intro k _ _ _ _ _ char F hom eff H U A₀ flag width regular nonconic O ψ nt
  have high : 3<ringChar k := (le_max_right ..).trans_lt char
  obtain ⟨D,ground⟩ := normalFlag_ground_of_span hom flag
  obtain ⟨E,M,B,c,sym,rank,bh,_,span,hyper,form,output,kill⟩ := normalFlag_quadricBlockFrame_radical hom ground width
  have shape := quadricRadical_surfaceFrame hom flag width regular nonconic E M rank B bh span output kill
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
  have cub := homogeneous_linearPullback L.symm.toLinearMap hom
  have eq : F=linearPullback L.toLinearMap G := frame_inverse_pullback L F
  have full : effective G=9 := le_antisymm (effective_le_variables G) (eff.symm.le.trans (eq ▸ effective_pullback_le_effective L.toLinearMap G))
  have size := high.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have ess := quadricZeroCentre_tangentEssential_of_effective size G cub full M sym B _ model
  apply lift k F H L hit ψ nt K nn
  rcases shape with clean|smooth
  · exact ((nineRankThree_uncontracted_regularRows G M sym rank B bh ess clean _ model _ ψ nt (by omega)).enlarge
      (le_max_left ..)).monoConstant (le_max_left ..)
  · exact ((smoothRows k ((le_max_left ..).trans_lt char) G cub M sym rank B bh ess smooth _ model ψ nt).enlarge
      (le_max_right ..)).monoConstant (le_max_right ..)

end DimensionGrowth
