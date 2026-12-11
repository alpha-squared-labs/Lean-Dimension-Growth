/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFivePolarRankRemaining
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveCylinderFactors
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveCylinderFlag

/-! In every remaining descended rank-five flag the radical polar is the square of the marked hyperplane. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def ninePositiveRowsWithSquareRankFivePolars : Prop :=
  ∃ (C : ℝ) (b p : ℕ),∀ (k : Type) [Field k] [Fintype k] (F : Poly k 9) (H : Submodule k (Vec k 9))
    (ψ : AddChar k ℂ),p<ringChar k → ψ≠1 → geoForm 3 F → effective F=9 → singularCodim F 3 →
    (∀ Z,maxSingularComponent (geometric F) Z → Z⊆(baseSpace H : Set _)) →
    ¬hasSingularLinearSpace (geometric F) 5 →
    ((∀ y : Vec (Alg k) 9,(hessian (geometric F) y).rank<9) ∨ ¬hasOneBinaryOutput (geometric F) (baseSpace H)) →
    ∀ (A S : Submodule (Alg k) (Vec (Alg k) 9)) (R : ℕ),normalFlag (geometric F) A S (baseSpace H) R →
    finrank (Alg k) S+3=9 → 3≤R →
    (∃ d∈S,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) →
    nineBinaryRankRestrictions (geometric F) A S (baseSpace H) R →
    R≤5 → (R=5 → ¬(nonzeroSquareOutput (geometric F) S (baseSpace H) ∧ squareRadicalPolar (geometric F) A (baseSpace H))) →
    (R=5 → (∃ U : Submodule k (Vec k 9),baseSpace U=S) → squareRadicalPolar (geometric F) A (baseSpace H)) →
    ∃ O : Set (Vec (Alg k) 9),admissibleOpen (baseSpace H) O b ∧
      fitsFifth (fun z : Vec k (9+9) ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

theorem ninePositiveRows_iff_squareRankFivePolars (gauss : Claim.quadraticAndScalarSums)
    (twoMoment : Claim.twoOutputMoment) (squareMoment : Claim.squareOutputMoment)
    (projection : Claim.projectScalarStrata) : ninePositiveRowsIn 9 ↔ ninePositiveRowsWithSquareRankFivePolars := by
  constructor
  · intro full
    obtain ⟨C,b,p,rows⟩ := (ninePositiveRows_iff_remainingLowRanks gauss twoMoment squareMoment projection).1 full
    exact ⟨C,b,p,fun k _ _ F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions low square _ ↦
      rows k F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions low square⟩
  rintro ⟨C,b,p,rest⟩
  apply (ninePositiveRows_iff_binaryRankFivePolars gauss twoMoment squareMoment projection).2
  obtain ⟨K,j,t,_,known⟩ := nineRankFive_nonzeroRestrictionFlag_rows gauss projection
  refine ⟨max C K,max b j,max p (max t 3),?_⟩
  intro k _ _ F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions low square absent _
  have high : 3<ringChar k := ((le_max_right ..).trans (le_max_right ..)).trans_lt char
  have nz (a : ℕ) (pa : 0<a) (cap : a≤3) : (a:k)≠0 := fun z ↦
    (cap.trans_lt high).not_ge (Nat.le_of_dvd pa ((ringChar.spec k a).mp z))
  let _ : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let _ : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  have grow {e : ℕ} {O : Set (Vec (Alg k) 9)} (le : e ≤ max b j) (adm : admissibleOpen (baseSpace H) O e) :
      admissibleOpen (baseSpace H) O (max b j) := by
    obtain ⟨cx,V,m,len,h,cut,stable⟩ := adm
    exact ⟨cx.enlarge le,V,m,len.trans le,h,cut,stable⟩
  by_cases covered : R=5 ∧ (∃ U : Submodule k (Vec k 9),baseSpace U=S) ∧ nonzeroRadicalRestriction (geometric F) A (baseSpace H)
  · obtain ⟨rfl,⟨U,desc⟩,live⟩ := covered
    have six : finrank k U=6 := by rw [←baseSpace_finrank U,desc];omega
    obtain ⟨adm,table⟩ := known k (((le_max_left ..).trans (le_max_right ..)).trans_lt char) F geo.1 eff H U A (desc ▸ flag) six (desc ▸ pos) live
    exact ⟨_,grow (le_max_right ..) adm,((table ψ nt).enlarge (le_max_right ..)).monoConstant (le_max_right ..)⟩
  · have only (five : R=5) (defined : ∃ U : Submodule k (Vec k 9),baseSpace U=S) :
        squareRadicalPolar (geometric F) A (baseSpace H) := by
      subst R
      have factors := rankFive_zeroRestriction_factors (geo.1.map _) ((effective_baseChange F).trans eff) flag width
        (fun live ↦ covered ⟨rfl,defined,live⟩)
      exact factors.resolve_right (fun pr ↦ absent rfl defined (Or.inl (Or.inl pr)))
    obtain ⟨O,adm,table⟩ := rest k F H ψ ((le_max_left ..).trans_lt char) nt geo eff cod comps noPlane resid A S R
      flag width rank pos restrictions low square only
    exact ⟨O,grow (le_max_left ..) adm,(table.enlarge (le_max_left ..)).monoConstant (le_max_left ..)⟩

end DimensionGrowth
