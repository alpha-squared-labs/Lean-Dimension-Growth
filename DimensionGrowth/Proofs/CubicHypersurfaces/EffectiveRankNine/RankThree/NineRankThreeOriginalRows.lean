/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeZeroCentreRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreePolarFactors
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeBaseFreeOriginal
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeUncontractedOriginal
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicOriginal
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricMarkedEndpointAdmissible
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! Complete original nonopposite rows for the rank-three flags with a
base-free net, an uncontracted net, or a binary conic axis transverse to H. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def nineRankThreeRegularPolars {K : Type} [Field K] (F : Poly K 9) (A S H : Submodule K (Vec K 9)) : Prop :=
  baseFreeRadicalPolars F A S ∨ uncontractedRadicalPolars F A S ∨ transverseRadicalPolarKernel F A H

theorem nineRankThree_originalRows (gauss : Claim.quadraticAndScalarSums) (projection : Claim.projectScalarStrata) :
    ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      p₀<ringChar k → ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
      ∀ (H U : Submodule k (Vec k 9)) (A : Submodule (Alg k) (Vec (Alg k) 9)),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) 3 → finrank k U=6 →
      (∃ d∈baseSpace U,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) →
      nineRankThreeRegularPolars (geometric F) A (baseSpace U) (baseSpace H) →
      let O := {x : Vec (Alg k) 9 | x∉baseSpace H}
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b := by
  classical
  obtain ⟨C,b,nc,singular⟩ := nineRankThree_unfactored_zeroCentreOriginal_rows gauss
  obtain ⟨T,d,p,nt,conic⟩ := nineRankThree_conicTransverse_originalRows projection
  obtain ⟨a,base⟩ := nineRankThree_baseFree_originalRows
  obtain ⟨u,uncontracted⟩ := nineRankThree_uncontracted_originalRows
  let D := max (16:ℝ) T
  let j := max (max a u) d
  have nD : 0≤D := nt.trans (le_max_right ..)
  refine ⟨C+D,max 13 (b+j),max p 3,add_nonneg nc nD,?_⟩
  intro k _ _ _ _ _ char F hom eff H U A flag width active covered O
  have wu : finrank (Alg k) (baseSpace U)+3=9 := by rw [baseSpace_finrank,width]
  have rd : finrank (Alg k) A=3 := by obtain ⟨_,_,_,_,_,_,_,_,_,_,size⟩ := flag;omega
  have regular : noCommonRadicalHyperplane (geometric F) A (baseSpace U) := by
    rcases covered with empty|unc|axis
    · exact noCommonRadicalHyperplane_of_baseFree wu empty
    · exact noCommonRadicalHyperplane_of_uncontracted (by omega) unc
    · obtain ⟨z,hz,kill⟩ := axis
      exact noCommonRadicalHyperplane_of_conicAxis (hom.map _) ((effective_baseChange (E:=Alg k) F).trans eff)
        flag wu rd ⟨z,fun inside ↦ hz (flag.2.1 inside),kill⟩
  have adm := quadricMarkedEndpointOpen_admissible hom eff flag wu none
  have mark : quadricMarkedEndpointOpen (geometric F) A (baseSpace U) (baseSpace H) 3 none=O := by
    ext v
    exact ⟨And.left,fun off ↦ ⟨off,fun _ bad ↦ (by decide : (3:ℕ)≠4) bad |>.elim⟩⟩
  rw [mark] at adm
  obtain ⟨cx,V,n,len,vh,cut,stable⟩ := adm
  refine ⟨⟨cx.enlarge (le_max_left ..),V,n,len.trans (le_max_left ..),vh,cut,stable⟩,?_⟩
  intro ψ nontriv
  let gone (z : Vec k (9+9)) := geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
  let plus := fun h x : Vec k 9 ↦ fun s r : k ↦ s*r*(s+r)≠0 ∧ x+(r/(s+r)) • h∉H
  have high : 3<ringChar k := (le_max_right ..).trans_lt char
  have right : fitsFifth (n:=9) (fun z ↦ if gone z then 0 else scalarPiece ψ F {x | geomGrid O x} plus (front z) (back z)) D j := by
    rcases covered with empty|unc|axis
    · exact ((base k (by omega) F hom H U A flag width empty ψ nontriv).enlarge ((le_max_left ..).trans (le_max_left ..))).monoConstant
        ((by norm_num : (8:ℝ)≤16).trans (le_max_left ..))
    · exact ((uncontracted k high F hom eff H U A flag width unc ψ nontriv).enlarge ((le_max_right ..).trans (le_max_left ..))).monoConstant (le_max_left ..)
    · exact ((conic k ((le_max_left ..).trans_lt char) F hom eff H U A flag width axis ψ nontriv).enlarge (le_max_right ..)).monoConstant (le_max_right ..)
  have size := high.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have left := singular k size F hom eff H U A flag width regular active ψ nontriv
  have grid : {x | geomGrid O x}={x : Vec k 9 | x∉H} := Set.ext fun x ↦
    not_congr (SetLike.ext_iff.mp (show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H) x)
  rw [grid] at right ⊢
  apply ((fitsFifth_add nc nD left right).enlarge (le_max_right ..)).of_norm_le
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
