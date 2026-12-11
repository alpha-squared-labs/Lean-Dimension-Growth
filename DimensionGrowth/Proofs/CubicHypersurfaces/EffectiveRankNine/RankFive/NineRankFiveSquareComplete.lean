/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineDescendedZeroCentreRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquareFlagRows
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricMarkedEndpointAdmissible

/-! The complete nonopposite table of the original rank-five single-square
flag with a radical polar proportional to the square of the hyperplane. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankFive_squareFlag_rows (gauss : Claim.quadraticAndScalarSums) (projection : Claim.projectScalarStrata) :
    ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)]
      [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)],p₀<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 → singularCodim F 3 →
      ∀ (H : Submodule k (Vec k 9)) (A S : Submodule (Alg k) (Vec (Alg k) 9)),normalFlag (geometric F) A S (baseSpace H) 5 →
      finrank (Alg k) S+3=9 → nonzeroSquareOutput (geometric F) S (baseSpace H) → squareRadicalPolar (geometric F) A (baseSpace H) →
      let O := {x : Vec (Alg k) 9 | x∉baseSpace H}
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ s r ↦ s*r*(s+r)≠0) (front z) (back z)) C b := by
  obtain ⟨K,d,nn,singular⟩ := nineDescended_zeroCentreOriginal_rows gauss
  obtain ⟨C,b,p,cp,regular⟩ := nineRankFive_squareFlag_regularRows projection
  refine ⟨K+C,max 13 (d+b),max p 3,add_nonneg nn cp,?_⟩
  intro k _ _ _ _ _ _ _ char F hom eff cod H A S flag width sq pure O
  have adm := quadricMarkedEndpointOpen_admissible hom eff flag width none
  have mark : quadricMarkedEndpointOpen (geometric F) A S (baseSpace H) 5 none=O := by
    ext v
    exact ⟨And.left,fun off ↦ ⟨off,fun _ bad ↦ (by decide : (5:ℕ)≠4) bad |>.elim⟩⟩
  rw [mark] at adm
  obtain ⟨cx,V,m,len,vh,cut,stable⟩ := adm
  refine ⟨⟨cx.enlarge (le_max_left ..),V,m,len.trans (le_max_left ..),vh,cut,stable⟩,?_⟩
  intro ψ nt
  have high : 3<ringChar k := (le_max_right ..).trans_lt char
  have size := high.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨U,D,desc,_,_⟩ := squareOutput_ground_of_geometric hom cod flag width sq
  have six : finrank k U=6 := by rw [←baseSpace_finrank U,desc];omega
  have active : ∃ d∈S,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0 := by
    obtain ⟨p,ph,_,_,_,a,as,nz⟩ := sq
    exact ⟨a,as,p,ph,nz⟩
  have zero := singular k size F hom eff H U A 5 (desc ▸ flag) six (by decide) (desc ▸ active) ψ nt
  have other := regular k ((le_max_left ..).trans_lt char) F hom cod H A S flag width sq pure ψ nt
  have both := fitsFifth_add nn cp zero other
  have mask : {x | geomGrid O x}={x : Vec k 9 | x∉H} := by
    ext x
    exact not_congr (SetLike.ext_iff.mp (show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H) x)
  rw [mask]
  apply (both.enlarge (le_max_right ..)).of_norm_le
  intro z
  by_cases gone : geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
  · simp [gone]
  simp only [gone,ite_false]
  apply le_of_eq (congrArg norm _)
  simp only [scalarPiece,phaseSum,←mul_add,←Finset.sum_add_distrib,Set.mem_ofPred_eq]
  apply congrArg _
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases on : x+(r/(a+r)) • front z∈H <;> simp [on]

end DimensionGrowth
