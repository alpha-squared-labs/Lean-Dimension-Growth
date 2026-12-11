/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineRankSixResidualPencil
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineConjugateGroundTrace
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineConjugateOriginalRows

/-! The remaining rows of the quadric-span count in effective rank nine in nine effective variables,
with the unique residual geometric pencil at full transverse rank. -/

@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def ninePositiveRowsOnLowOrConjugateFlags : Prop :=
  ∃ (C : ℝ) (b p : ℕ),∀ (k : Type) [Field k] [Fintype k] (F : Poly k 9) (H : Submodule k (Vec k 9))
    (ψ : AddChar k ℂ),p<ringChar k → ψ≠1 → geoForm 3 F → effective F=9 → singularCodim F 3 →
    (∀ Z,maxSingularComponent (geometric F) Z → Z⊆(baseSpace H : Set _)) →
    ¬hasSingularLinearSpace (geometric F) 5 →
    ((∀ y : Vec (Alg k) 9,(hessian (geometric F) y).rank<9) ∨ ¬hasOneBinaryOutput (geometric F) (baseSpace H)) →
    ∀ (A S : Submodule (Alg k) (Vec (Alg k) 9)) (R : ℕ),normalFlag (geometric F) A S (baseSpace H) R →
    finrank (Alg k) S+3=9 → 3≤R →
    (∃ d∈S,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) →
    nineBinaryRankRestrictions (geometric F) A S (baseSpace H) R →
    (R≤5 ∨ (R=6 ∧ nineConjugateSharedRootFlag F H S)) →
    ∃ O : Set (Vec (Alg k) 9),admissibleOpen (baseSpace H) O b ∧
      fitsFifth (fun z : Vec k (9+9) ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

theorem ninePositiveRows_iff_lowOrConjugate (gauss : Claim.quadraticAndScalarSums)
    (twoMoment : Claim.twoOutputMoment) (squareMoment : Claim.squareOutputMoment)
    (projection : Claim.projectScalarStrata) :
    ninePositiveRowsIn 9 ↔ ninePositiveRowsOnLowOrConjugateFlags := by
  constructor
  · intro all
    obtain ⟨C,b,p,rows⟩ := ninePositiveRowsIn_iff_restrictedFlags.mp all
    exact ⟨C,b,p,fun k _ _ F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions _ ↦
      rows k F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions⟩
  rintro ⟨C,b,p,rest⟩
  apply (ninePositiveRows_iff_outsideSquareFrames gauss twoMoment squareMoment projection).mpr
  refine ⟨C,b,max p 3,?_⟩
  intro k _ _ F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions multi square
  apply rest k F H ψ ((le_max_left ..).trans_lt char) nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions
  by_cases low : R≤5
  · exact Or.inl low
  have rd := restrictions.1
  have six : R=6 := by omega
  subst R
  have lower : 3<ringChar k := (le_max_right ..).trans_lt char
  have nz (a : ℕ) (pa : 0<a) (cap : a≤3) : (a:k)≠0 := fun z ↦
    (cap.trans_lt lower).not_ge (Nat.le_of_dvd pa ((ringChar.spec k a).mp z))
  let _ : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let _ : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  let _ : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (3:k))⟩
  exact Or.inr ⟨rfl,nineRankSix_remaining_sharedRoot geo.1 flag width pos restrictions multi
    (fun sq ↦ square ⟨rfl,Or.inl sq⟩)⟩

def ninePositiveRowsOnLowRanks : Prop :=
  ∃ (C : ℝ) (b p : ℕ),∀ (k : Type) [Field k] [Fintype k] (F : Poly k 9) (H : Submodule k (Vec k 9))
    (ψ : AddChar k ℂ),p<ringChar k → ψ≠1 → geoForm 3 F → effective F=9 → singularCodim F 3 →
    (∀ Z,maxSingularComponent (geometric F) Z → Z⊆(baseSpace H : Set _)) →
    ¬hasSingularLinearSpace (geometric F) 5 →
    ((∀ y : Vec (Alg k) 9,(hessian (geometric F) y).rank<9) ∨ ¬hasOneBinaryOutput (geometric F) (baseSpace H)) →
    ∀ (A S : Submodule (Alg k) (Vec (Alg k) 9)) (R : ℕ),normalFlag (geometric F) A S (baseSpace H) R →
    finrank (Alg k) S+3=9 → 3≤R →
    (∃ d∈S,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) →
    nineBinaryRankRestrictions (geometric F) A S (baseSpace H) R →
    R≤5 →
    ∃ O : Set (Vec (Alg k) 9),admissibleOpen (baseSpace H) O b ∧
      fitsFifth (fun z : Vec k (9+9) ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

theorem ninePositiveRows_iff_lowRanks (gauss : Claim.quadraticAndScalarSums)
    (twoMoment : Claim.twoOutputMoment) (squareMoment : Claim.squareOutputMoment)
    (projection : Claim.projectScalarStrata) : ninePositiveRowsIn 9 ↔ ninePositiveRowsOnLowRanks := by
  rw [ninePositiveRows_iff_lowOrConjugate gauss twoMoment squareMoment projection]
  constructor
  · rintro ⟨C,b,p,rows⟩
    exact ⟨C,b,p,fun k _ _ F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions low ↦
      rows k F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions (Or.inl low)⟩
  rintro ⟨C,b,p,rest⟩
  obtain ⟨D,j,t,_,known⟩ := nineConjugateSharedRootFlag_originalRows projection
  refine ⟨max C D,max b j,max p (max t 7),?_⟩
  intro k _ _ F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions rem
  have grow {e : ℕ} {O : Set (Vec (Alg k) 9)} (le : e ≤ max b j) (adm : admissibleOpen (baseSpace H) O e) :
      admissibleOpen (baseSpace H) O (max b j) := by
    obtain ⟨cx,V,m,len,h,cut,stable⟩ := adm
    exact ⟨cx.enlarge le,V,m,len.trans le,h,cut,stable⟩
  rcases rem with low | ⟨rfl,branch⟩
  · obtain ⟨O,adm,table⟩ := rest k F H ψ ((le_max_left ..).trans_lt char) nt geo eff cod comps noPlane resid A S R
      flag width rank pos restrictions low
    exact ⟨O,grow (le_max_left ..) adm,(table.enlarge (le_max_left ..)).monoConstant (le_max_left ..)⟩
  · have lower : 7<ringChar k := ((le_max_right ..).trans (le_max_right ..)).trans_lt char
    have size := lower.le.trans (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
    have nz (a : ℕ) (pa : 0<a) (cap : a≤7) : (a:k)≠0 := fun z ↦
      (cap.trans_lt lower).not_ge (Nat.le_of_dvd pa ((ringChar.spec k a).mp z))
    let _ : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
    let _ : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
    let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
    obtain ⟨adm,table⟩ := known k (((le_max_left ..).trans (le_max_right ..)).trans_lt char) size F geo.1 eff H A S flag width branch
    exact ⟨_,grow (le_max_right ..) adm,((table ψ nt).enlarge (le_max_right ..)).monoConstant (le_max_right ..)⟩

end DimensionGrowth
