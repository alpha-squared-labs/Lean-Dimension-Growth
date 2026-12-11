/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareNormalCoordinates

/-! The quadric-span count in effective rank nine after the multiple-output and square-output rows at
full transverse rank, on the original finite-field hyperplane. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineSquareResidueFrame_of_geometric {k : Type} [Field k] [IsGalois k (Alg k)]
    [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    {H : Submodule k (Vec k 9)} {A S : Submodule (Alg k) (Vec (Alg k) 9)}
    (flag : normalFlag (geometric F) A S (baseSpace H) 6) (width : finrank (Alg k) S+3=9)
    (square : nonzeroSquareOutput (geometric F) S (baseSpace H)) : nineSquareResidueFrame F H := by
  obtain ⟨U,A₀,desc,ground,sq⟩ := squareOutput_ground_of_geometric hom cod flag width square
  rw [←desc,baseSpace_finrank] at width
  exact nineSquareResidueFrame_of_ground hom ground (by omega) sq

def ninePositiveRowsOutsideSquareFrames : Prop :=
  ∃ (C : ℝ) (b p : ℕ),∀ (k : Type) [Field k] [Fintype k] (F : Poly k 9) (H : Submodule k (Vec k 9))
    (ψ : AddChar k ℂ),p<ringChar k → ψ≠1 → geoForm 3 F → effective F=9 → singularCodim F 3 →
    (∀ Z,maxSingularComponent (geometric F) Z → Z⊆(baseSpace H : Set _)) →
    ¬hasSingularLinearSpace (geometric F) 5 →
    ((∀ y : Vec (Alg k) 9,(hessian (geometric F) y).rank<9) ∨ ¬hasOneBinaryOutput (geometric F) (baseSpace H)) →
    ∀ (A S : Submodule (Alg k) (Vec (Alg k) 9)) (R : ℕ),normalFlag (geometric F) A S (baseSpace H) R →
    finrank (Alg k) S+3=9 → 3≤R →
    (∃ d∈S,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) →
    nineBinaryRankRestrictions (geometric F) A S (baseSpace H) R →
    ¬nineDescendedTwoOutputFlag F H S R → ¬(R=6 ∧ (nonzeroSquareOutput (geometric F) S (baseSpace H) ∨ nineSquareResidueFrame F H)) →
    ∃ O : Set (Vec (Alg k) 9),admissibleOpen (baseSpace H) O b ∧
      fitsFifth (fun z : Vec k (9+9) ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

theorem ninePositiveRows_iff_outsideSquareFrames (gauss : Claim.quadraticAndScalarSums)
    (twoMoment : Claim.twoOutputMoment) (squareMoment : Claim.squareOutputMoment)
    (projection : Claim.projectScalarStrata) :
    ninePositiveRowsIn 9 ↔ ninePositiveRowsOutsideSquareFrames := by
  rw [ninePositiveRows_iff_remainingFlags twoMoment projection]
  constructor
  · rintro ⟨C,b,p,rows⟩
    exact ⟨C,b,p,fun k _ _ F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions previous _ ↦
      rows k F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions previous⟩
  rintro ⟨C,b,p,rest⟩
  obtain ⟨D,j,t,known⟩ := nineSquareResidueFrame_rows gauss squareMoment projection
  refine ⟨max C D,max b j,max p (max t 3),?_⟩
  intro k _ _ F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions previous
  have grow {e : ℕ} {O : Set (Vec (Alg k) 9)} (le : e ≤ max b j) (adm : admissibleOpen (baseSpace H) O e) :
      admissibleOpen (baseSpace H) O (max b j) := by
    obtain ⟨cx,V,m,len,h,cut,stable⟩ := adm
    exact ⟨cx.enlarge le,V,m,len.trans le,h,cut,stable⟩
  by_cases covered : R=6 ∧ (nonzeroSquareOutput (geometric F) S (baseSpace H) ∨ nineSquareResidueFrame F H)
  · obtain ⟨rfl,form⟩ := covered
    have lower : 3<ringChar k := ((le_max_right ..).trans (le_max_right ..)).trans_lt char
    have nz (a : ℕ) (pa : 0<a) (cap : a≤3) : (a:k)≠0 := fun z ↦
      (cap.trans_lt lower).not_ge (Nat.le_of_dvd pa ((ringChar.spec k a).mp z))
    let _ : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
    let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
    let _ : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
    let _ : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (3:k))⟩
    have frame := form.elim (nineSquareResidueFrame_of_geometric geo.1 cod flag width) id
    obtain ⟨adm,table⟩ := known k (((le_max_left ..).trans (le_max_right ..)).trans_lt char) F geo.1 eff cod H A S flag width frame
    exact ⟨_,grow (le_max_right ..) adm,((table ψ nt).enlarge (le_max_right ..)).monoConstant (le_max_right ..)⟩
  · obtain ⟨O,adm,table⟩ := rest k F H ψ ((le_max_left ..).trans_lt char) nt geo eff cod comps noPlane resid A S R
      flag width rank pos restrictions previous covered
    exact ⟨O,grow (le_max_left ..) adm,(table.enlarge (le_max_left ..)).monoConstant (le_max_left ..)⟩

end DimensionGrowth
