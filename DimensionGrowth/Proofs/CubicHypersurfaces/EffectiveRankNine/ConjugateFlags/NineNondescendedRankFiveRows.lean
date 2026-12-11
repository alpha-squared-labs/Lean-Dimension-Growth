/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquareRadicalPolars
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquareMultiFlag

/-! Every descended rank-five positive flag in nine effective variables
has its original nonopposite table. The remaining rank-five spans have
no field of definition over the residue field. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def ninePositiveRowsWithNondescendedRankFive : Prop :=
  ∃ (C : ℝ) (b p : ℕ),∀ (k : Type) [Field k] [Fintype k] (F : Poly k 9) (H : Submodule k (Vec k 9))
    (ψ : AddChar k ℂ),p<ringChar k → ψ≠1 → geoForm 3 F → effective F=9 → singularCodim F 3 →
    (∀ Z,maxSingularComponent (geometric F) Z → Z⊆(baseSpace H : Set _)) →
    ¬hasSingularLinearSpace (geometric F) 5 →
    ((∀ y : Vec (Alg k) 9,(hessian (geometric F) y).rank<9) ∨ ¬hasOneBinaryOutput (geometric F) (baseSpace H)) →
    ∀ (A S : Submodule (Alg k) (Vec (Alg k) 9)) (R : ℕ),normalFlag (geometric F) A S (baseSpace H) R →
    finrank (Alg k) S+3=9 → 3≤R →
    (∃ d∈S,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) →
    nineBinaryRankRestrictions (geometric F) A S (baseSpace H) R →
    R≤5 → (R=5 → ¬∃ U : Submodule k (Vec k 9),baseSpace U=S) →
    ∃ O : Set (Vec (Alg k) 9),admissibleOpen (baseSpace H) O b ∧
      fitsFifth (fun z : Vec k (9+9) ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

theorem ninePositiveRows_iff_nondescendedRankFive (gauss : Claim.quadraticAndScalarSums)
    (twoMoment : Claim.twoOutputMoment) (squareMoment : Claim.squareOutputMoment)
    (projection : Claim.projectScalarStrata) : ninePositiveRowsIn 9 ↔ ninePositiveRowsWithNondescendedRankFive := by
  constructor
  · intro full
    obtain ⟨C,b,p,rows⟩ := ninePositiveRowsIn_iff_restrictedFlags.mp full
    exact ⟨C,b,p,fun k _ _ F H ψ high nt geo eff cod comps noPlane resid A S R flag width rank pos restr _ _ ↦
      rows k F H ψ high nt geo eff cod comps noPlane resid A S R flag width rank pos restr⟩
  rintro ⟨C,b,p,rest⟩
  apply (ninePositiveRows_iff_squareRankFivePolars gauss twoMoment squareMoment projection).2
  obtain ⟨K,j,t,_,known⟩ := nineRankFive_multiSquareFlag_rows gauss projection
  refine ⟨max C K,max b j,max p (max t 3),?_⟩
  intro k _ _ F H ψ high nt geo eff cod comps noPlane resid A S R flag width rank pos restr low square pure
  have char : 3<ringChar k := ((le_max_right ..).trans (le_max_right ..)).trans_lt high
  have nz (a : ℕ) (pa : 0<a) (cap : a≤3) : (a:k)≠0 := fun z ↦
    (cap.trans_lt char).not_ge (Nat.le_of_dvd pa ((ringChar.spec k a).mp z))
  let _ : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let _ : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  have grow {e : ℕ} {O : Set (Vec (Alg k) 9)} (le : e ≤ max b j) (adm : admissibleOpen (baseSpace H) O e) :
      admissibleOpen (baseSpace H) O (max b j) := by
    obtain ⟨cx,V,m,len,h,cut,stable⟩ := adm
    exact ⟨cx.enlarge le,V,m,len.trans le,h,cut,stable⟩
  by_cases desc : R=5 ∧ ∃ U : Submodule k (Vec k 9),baseSpace U=S
  · obtain ⟨rfl,U,eq⟩ := desc
    have axis := pure rfl ⟨U,eq⟩
    have denied := fun (sq : nonzeroSquareOutput (geometric F) S (baseSpace H)) ↦ square rfl ⟨sq,axis⟩
    have six : finrank k U=6 := by rw [←baseSpace_finrank U,eq];omega
    obtain ⟨adm,rows⟩ := known k (((le_max_left ..).trans (le_max_right ..)).trans_lt high) F geo.1 eff H U A
      (eq ▸ flag) six (eq ▸ pos) (eq ▸ restr) axis (eq ▸ denied)
    exact ⟨_,grow (le_max_right ..) adm,((rows ψ nt).enlarge (le_max_right ..)).monoConstant (le_max_right ..)⟩
  · obtain ⟨O,adm,rows⟩ := rest k F H ψ ((le_max_left ..).trans_lt high) nt geo eff cod comps noPlane resid
      A S R flag width rank pos restr low (fun five ground ↦ desc ⟨five,ground⟩)
    exact ⟨O,grow (le_max_left ..) adm,(rows.enlarge (le_max_left ..)).monoConstant (le_max_left ..)⟩

end DimensionGrowth
