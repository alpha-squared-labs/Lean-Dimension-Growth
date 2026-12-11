/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourRegularRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineDescendedZeroCentreRows
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicOriginal
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricMarkedEndpointAdmissible
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagBlockFrame
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreEssential
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient

/-! Both centre pieces over the original hyperplane complement for the
positive descended nine-variable flag of transverse rank four. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankFour_originalRows (gauss : Claim.quadraticAndScalarSums) (projection : Claim.projectScalarStrata) :
    ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      p₀<ringChar k → ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
      ∀ (H U : Submodule k (Vec k 9)) (A : Submodule (Alg k) (Vec (Alg k) 9)),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) 4 → finrank k U=6 →
      (∃ d∈baseSpace U,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) →
      let O := {x : Vec (Alg k) 9 | x∉baseSpace H}
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b := by
  obtain ⟨C,b,nn,zero⟩ := nineDescended_zeroCentreOriginal_rows gauss
  obtain ⟨K,f,p,nK,reg⟩ := NineRankFour.regular_rows projection
  obtain ⟨e,lift⟩ := nineRegular_hyperplanePullback f
  refine ⟨C+K,max 13 (b+e),max p 3,add_nonneg nn nK,?_⟩
  intro k _ _ _ _ _ char F hom eff H U A flag width active O
  have wu : finrank (Alg k) (baseSpace U)+3=9 := by rw [baseSpace_finrank,width]
  have rd : finrank (Alg k) A=2 := by obtain ⟨_,_,_,_,_,_,_,_,_,_,size⟩ := flag;omega
  have adm := quadricMarkedEndpointOpen_admissible hom eff flag wu none
  have mark : quadricMarkedEndpointOpen (geometric F) A (baseSpace U) (baseSpace H) 4 none=O := by
    ext v;exact ⟨And.left,fun off ↦ ⟨off,fun _ _ three ↦ (by omega : False).elim⟩⟩
  rw [mark] at adm
  obtain ⟨cx,V,n,len,vh,cut,stable⟩ := adm
  refine ⟨⟨cx.enlarge (le_max_left ..),V,n,len.trans (le_max_left ..),vh,cut,stable⟩,?_⟩
  intro ψ nt
  obtain ⟨D,ground⟩ := normalFlag_ground_of_span hom flag
  obtain ⟨E,M,B,c,sym,rank,bh,ch,span,hyper,form,output⟩ := normalFlag_quadricBlockFrame hom ground width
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
  have high : 3<ringChar k := (le_max_right ..).trans_lt char
  have size := high.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have ess := quadricZeroCentre_tangentEssential_of_effective size G cub full M sym B _ model
  let gone (z : Vec k (9+9)) := geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
  let plus := fun h x : Vec k 9 ↦ fun s r : k ↦ s*r*(s+r)≠0 ∧ x+(r/(s+r)) • h∉H
  have right : fitsFifth (n:=9) (fun z ↦ if gone z then 0 else scalarPiece ψ F {x | geomGrid O x} plus (front z) (back z)) K e :=
    lift k F H L hit ψ nt K nK (reg k ((le_max_left ..).trans_lt char) G cub M sym rank B bh ess c ch model ψ nt)
  have left := zero k size F hom eff H U A 4 flag width le_rfl active ψ nt
  have grid : {x | geomGrid O x}={x : Vec k 9 | x∉H} := Set.ext fun x ↦
    not_congr (SetLike.ext_iff.mp (show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H) x)
  rw [grid] at right ⊢
  apply ((fitsFifth_add nn nK left right).enlarge (le_max_right ..)).of_norm_le
  intro z
  by_cases off : gone z
  · simp [gone] at off
    simp [gone,off]
  change _≤‖(if gone z then 0 else _)+(if gone z then 0 else _)‖
  simp only [show ¬geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) from off,off,ite_false]
  apply le_of_eq (congrArg norm _)
  simp only [plus,scalarPiece,phaseSum,←mul_add,←Finset.sum_add_distrib,Set.mem_ofPred_eq]
  apply congrArg _
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases on : x+(r/(a+r)) • front z∈H <;> simp [on]

end DimensionGrowth
