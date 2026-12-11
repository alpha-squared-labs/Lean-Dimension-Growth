/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineFlagIntrinsicTwoOutputs

/-! Remove the full transverse rank, multiple binary output rows from
the residual nine-variable quadric-span table on their original flags. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

def ninePositiveRowsOnRemainingFlags : Prop :=
  ∃ (C : ℝ) (b p : ℕ),∀ (k : Type) [Field k] [Fintype k] (F : Poly k 9) (H : Submodule k (Vec k 9))
    (ψ : AddChar k ℂ),p<ringChar k → ψ≠1 → geoForm 3 F → effective F=9 → singularCodim F 3 →
    (∀ Z,maxSingularComponent (geometric F) Z → Z⊆(baseSpace H : Set _)) →
    ¬hasSingularLinearSpace (geometric F) 5 →
    ((∀ y : Vec (Alg k) 9,(hessian (geometric F) y).rank<9) ∨ ¬hasOneBinaryOutput (geometric F) (baseSpace H)) →
    ∀ (A S : Submodule (Alg k) (Vec (Alg k) 9)) (R : ℕ),normalFlag (geometric F) A S (baseSpace H) R →
    finrank (Alg k) S+3=9 → 3≤R →
    (∃ d∈S,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) →
    nineBinaryRankRestrictions (geometric F) A S (baseSpace H) R →
    ¬nineDescendedTwoOutputFlag F H S R →
    ∃ O : Set (Vec (Alg k) 9),admissibleOpen (baseSpace H) O b ∧
      fitsFifth (fun z : Vec k (9+9) ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

theorem ninePositiveRows_iff_remainingFlags (moment : Claim.twoOutputMoment) (projection : Claim.projectScalarStrata) :
    ninePositiveRowsIn 9 ↔ ninePositiveRowsOnRemainingFlags := by
  rw [ninePositiveRowsIn_iff_restrictedFlags]
  constructor
  · rintro ⟨C,b,p,rows⟩
    exact ⟨C,b,p,fun k _ _ F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions _ ↦
      rows k F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions⟩
  rintro ⟨C,b,p,rest⟩
  obtain ⟨D,j,t,known⟩ := nineDescendedTwoOutputFlag_rows moment projection
  refine ⟨max C D,max b j,max p (max t 3),?_⟩
  intro k _ _ F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions
  have grow {e : ℕ} {O : Set (Vec (Alg k) 9)} (le : e≤max b j) (adm : admissibleOpen (baseSpace H) O e) :
      admissibleOpen (baseSpace H) O (max b j) := by
    obtain ⟨cx,V,m,len,h,cut,stable⟩ := adm
    exact ⟨cx.enlarge le,V,m,len.trans le,h,cut,stable⟩
  by_cases covered : nineDescendedTwoOutputFlag F H S R
  · have lower : 3<ringChar k := ((le_max_right ..).trans (le_max_right ..)).trans_lt char
    have nz (a : ℕ) (pa : 0<a) (cap : a≤3) : (a:k)≠0 := fun z ↦
      (cap.trans_lt lower).not_ge (Nat.le_of_dvd pa ((ringChar.spec k a).mp z))
    let _ : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
    let _ : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
    let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
    obtain ⟨adm,table⟩ := known k (((le_max_left ..).trans (le_max_right ..)).trans_lt char) F geo.1 eff H A S R flag width covered
    exact ⟨_,grow (le_max_right ..) adm,((table ψ nt).enlarge (le_max_right ..)).monoConstant (le_max_right ..)⟩
  · obtain ⟨O,adm,table⟩ := rest k F H ψ ((le_max_left ..).trans_lt char) nt geo eff cod comps noPlane resid A S R
      flag width rank pos restrictions covered
    exact ⟨O,grow (le_max_left ..) adm,(table.enlarge (le_max_left ..)).monoConstant (le_max_left ..)⟩

end DimensionGrowth
