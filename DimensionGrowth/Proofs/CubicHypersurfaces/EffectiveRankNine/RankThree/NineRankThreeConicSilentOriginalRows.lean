/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeZeroCentreRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicSilentOriginal
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricMarkedEndpointAdmissible
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables

/-! Original nonopposite rows for the unfactored conic flag with
a proper binary quadratic test. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def hasNonflatConicAxis {k : Type} [Field k] (F : Poly k 9) (H : Submodule k (Vec k 9)) : Prop :=
  ∃ (L : Vec k 9 ≃ₗ[k] Vec k 9) (M : Mat k 6) (B : Fin 6 → Poly k 3) (V : QuadricConicFrame M B) (c : Poly k 3),
    (∀ x,x∈H ↔ back (m:=6) (n:=3) (L x) 0=0) ∧ M.IsSymm ∧ M.rank=3 ∧ (∀ i,(B i).IsHomogeneous 2) ∧ c.IsHomogeneous 3 ∧
    (∀ x t,eval (Fin.append x t) (linearPullback L.symm.toLinearMap F)=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) ∧
    V.axis 0=0 ∧ quadricZeroCentreOutputs B V.axis=0 ∧ ∃ J : Vec k 6 →ₗ[k] Vec k 6,
      (∀ b∈M.mulVecLin.range,M*ᵥJ b=b) ∧ ∃ r,¬V.flatSlope c J r

theorem nineRankThree_conicSilent_originalRows (gauss : Claim.quadraticAndScalarSums) (projection : Claim.projectScalarStrata) :
    ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      p₀<ringChar k → ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
      ∀ (H U : Submodule k (Vec k 9)) (A : Submodule (Alg k) (Vec (Alg k) 9)),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) 3 → finrank k U=6 →
      (∃ d∈baseSpace U,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) →
      noCommonRadicalHyperplane (geometric F) A (baseSpace U) → hasNonflatConicAxis F H →
      let O := {x : Vec (Alg k) 9 | x∉baseSpace H}
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b := by
  classical
  obtain ⟨C,b,nc,singular⟩ := nineRankThree_unfactored_zeroCentreOriginal_rows gauss
  obtain ⟨D,j,p,nD,activeRows⟩ := nineRankThree_conicSilent_regularOriginalRows projection
  refine ⟨C+D,max 13 (b+j),max p 3,add_nonneg nc nD,?_⟩
  intro k _ _ _ _ _ char F hom eff H U A flag width active regular body O
  have wu : finrank (Alg k) (baseSpace U)+3=9 := by rw [baseSpace_finrank,width]
  have adm := quadricMarkedEndpointOpen_admissible hom eff flag wu none
  have mark : quadricMarkedEndpointOpen (geometric F) A (baseSpace U) (baseSpace H) 3 none=O := by
    ext v
    exact ⟨And.left,fun off ↦ ⟨off,fun _ bad ↦ (by decide : (3:ℕ)≠4) bad |>.elim⟩⟩
  rw [mark] at adm
  obtain ⟨cx,V,n,len,vh,cut,stable⟩ := adm
  refine ⟨⟨cx.enlarge (le_max_left ..),V,n,len.trans (le_max_left ..),vh,cut,stable⟩,?_⟩
  intro ψ nontriv
  let gone (z : Vec k (9+9)) := geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
  have high : 3<ringChar k := (le_max_right ..).trans_lt char
  obtain ⟨L,M,B,V,c,hit,sym,rank,bh,ch,model,marked,silent,J,inv,nonflat⟩ := body
  have right := activeRows k ((le_max_left ..).trans_lt char) F hom eff H L hit M sym rank B bh V c ch model marked silent J inv nonflat ψ nontriv
  have size := high.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have left := singular k size F hom eff H U A flag width regular active ψ nontriv
  have grid : {x | geomGrid O x}={x : Vec k 9 | x∉H} := Set.ext fun x ↦
    not_congr (SetLike.ext_iff.mp (show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H) x)
  rw [grid] at right ⊢
  apply ((fitsFifth_add nc nD left right).enlarge (le_max_right ..)).of_norm_le
  intro z
  by_cases off : gone z
  · simp [gone] at off
    simp [off]
  change _≤‖(if gone z then 0 else _)+(if gone z then 0 else _)‖
  simp only [show ¬geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) from off,off,ite_false]
  apply le_of_eq (congrArg norm _)
  simp only [scalarPiece,phaseSum,←mul_add,←Finset.sum_add_distrib,Set.mem_ofPred_eq]
  apply congrArg _
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases on : x+(r/(a+r)) • front z∈H <;> simp [on]

end DimensionGrowth
