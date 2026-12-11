/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveGeometricRemaining
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplaneSmoothIsotropic

/-! The remaining descended rank-five flags have radical polars of rank at most two. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def ninePositiveRowsWithBinaryRankFivePolars : Prop :=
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
    (R=5 → (∃ U : Submodule k (Vec k 9),baseSpace U=S) →
      ¬((productRadicalPolar (geometric F) A (baseSpace H) ∨ offHyperplaneRadicalDirection (geometric F) A (baseSpace H)) ∨ geometricSmoothRadicalZero (geometric F) A (baseSpace H))) →
    (R=5 → (∃ U : Submodule k (Vec k 9),baseSpace U=S) → ∀ a∈A,(hessian (geometric F) a).rank≤2) →
    ∃ O : Set (Vec (Alg k) 9),admissibleOpen (baseSpace H) O b ∧
      fitsFifth (fun z : Vec k (9+9) ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

theorem ninePositiveRows_iff_binaryRankFivePolars (gauss : Claim.quadraticAndScalarSums)
    (twoMoment : Claim.twoOutputMoment) (squareMoment : Claim.squareOutputMoment)
    (projection : Claim.projectScalarStrata) : ninePositiveRowsIn 9 ↔ ninePositiveRowsWithBinaryRankFivePolars := by
  rw [ninePositiveRows_iff_withoutGeometricRankFiveSlopes gauss twoMoment squareMoment projection]
  constructor
  · rintro ⟨C,b,p,rows⟩
    exact ⟨C,b,p,fun k _ _ F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions low square absent _ ↦
      rows k F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions low square absent⟩
  rintro ⟨C,b,p,rows⟩
  refine ⟨C,b,max p 2,?_⟩
  intro k _ _ F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions low square absent
  apply rows k F H ψ ((le_max_left ..).trans_lt char) nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions low square absent
  intro five defined a ha
  have odd : ringChar (Alg k)≠2 := by rw [←Algebra.ringChar_eq k (Alg k)];omega
  let _ : NeZero (2:Alg k) := ⟨Ring.two_ne_zero odd⟩
  exact radicalHessian_rank_le_two_of_noSmoothIsotropic (geometric F) (geo.1.map _) A (baseSpace H)
    flag.2.2.1 (fun h ↦ absent five defined (Or.inr h)) a ha

end DimensionGrowth
