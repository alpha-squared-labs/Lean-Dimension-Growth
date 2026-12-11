/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineNondescendedRankFiveRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourOriginalRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeFactorOriginal
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeSurfaceRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeOriginalRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicMarkedRows

/-! The original nonopposite rows on all descended six-dimensional flags.
The remaining flags of transverse ranks three through five are geometric. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def ninePositiveRowsOnNondescendedFlags : Prop :=
  ∃ (C : ℝ) (b p : ℕ),∀ (k : Type) [Field k] [Fintype k] (F : Poly k 9) (H : Submodule k (Vec k 9))
    (ψ : AddChar k ℂ),p<ringChar k → ψ≠1 → geoForm 3 F → effective F=9 → singularCodim F 3 →
    (∀ Z,maxSingularComponent (geometric F) Z → Z⊆(baseSpace H : Set _)) →
    ¬hasSingularLinearSpace (geometric F) 5 →
    ((∀ y : Vec (Alg k) 9,(hessian (geometric F) y).rank<9) ∨ ¬hasOneBinaryOutput (geometric F) (baseSpace H)) →
    ∀ (A S : Submodule (Alg k) (Vec (Alg k) 9)) (R : ℕ),normalFlag (geometric F) A S (baseSpace H) R →
    finrank (Alg k) S+3=9 → 3≤R →
    (∃ d∈S,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) →
    nineBinaryRankRestrictions (geometric F) A S (baseSpace H) R →
    R≤5 → (¬∃ U : Submodule k (Vec k 9),baseSpace U=S) →
    ∃ O : Set (Vec (Alg k) 9),admissibleOpen (baseSpace H) O b ∧
      fitsFifth (fun z : Vec k (9+9) ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

set_option maxHeartbeats 650000 in
theorem ninePositiveRows_iff_nondescendedFlags (gauss : Claim.quadraticAndScalarSums)
    (twoMoment : Claim.twoOutputMoment) (squareMoment : Claim.squareOutputMoment)
    (projection : Claim.projectScalarStrata) : ninePositiveRowsIn 9 ↔ ninePositiveRowsOnNondescendedFlags := by
  rw [ninePositiveRows_iff_nondescendedRankFive gauss twoMoment squareMoment projection]
  constructor
  · rintro ⟨C,b,p,rows⟩
    exact ⟨C,b,p,fun k _ _ F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions low nonsplit ↦
      rows k F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions low (fun _ ↦ nonsplit)⟩
  rintro ⟨C,b,p,rest⟩
  obtain ⟨Kf,jf,pf,_,factor⟩ := nineRankThree_factor_originalRows gauss
  obtain ⟨Ks,js,ps,_,surface⟩ := nineRankThree_surface_originalRows gauss projection
  obtain ⟨Ka,ja,pa,_,transverse⟩ := nineRankThree_originalRows gauss projection
  obtain ⟨Km,jm,pm,_,marked⟩ := nineRankThree_conicMarked_originalRows gauss projection
  obtain ⟨K₄,j₄,p₄,_,rankFour⟩ := nineRankFour_originalRows gauss projection
  let K := max (max Kf Ks) (max Ka (max Km K₄))
  let j := max (max jf js) (max ja (max jm j₄))
  let t := max (max pf ps) (max pa (max pm p₄))
  refine ⟨max C K,max b j,max p (max t 3),?_⟩
  intro k _ _ F H ψ char nt geo eff cod comps noPlane resid A S R flag width rank pos restrictions low nonsplitFive
  let value (O : Set (Vec (Alg k) 9)) := fun z : Vec k (9+9) ↦
    if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
      scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)
  have take {O : Set (Vec (Alg k) 9)} {b₀ : ℕ} {C₀ : ℝ}
      (depth : b₀ ≤ max b j) (amp : C₀ ≤ max C K) (adm : admissibleOpen (baseSpace H) O b₀)
      (table : fitsFifth (value O) C₀ b₀) :
      ∃ U : Set (Vec (Alg k) 9),admissibleOpen (baseSpace H) U (max b j) ∧
        fitsFifth (value U) (max C K) (max b j) := by
    obtain ⟨cx,V,m,len,h,cut,stable⟩ := adm
    exact ⟨O,⟨cx.enlarge depth,V,m,len.trans depth,h,cut,stable⟩,(table.enlarge depth).monoConstant amp⟩
  by_cases nonsplit : ¬∃ U : Submodule k (Vec k 9),baseSpace U=S
  · obtain ⟨O,adm,table⟩ := rest k F H ψ ((le_max_left ..).trans_lt char) nt geo eff cod comps noPlane resid A S R
      flag width rank pos restrictions low nonsplit
    exact take (le_max_left ..) (le_max_left ..) adm table
  obtain ⟨U,desc⟩ := not_not.mp nonsplit
  have noFive : R≠5 := fun five ↦ nonsplitFive five ⟨U,desc⟩
  have six : finrank k U=6 := by rw [←baseSpace_finrank U,desc];omega
  have high : 3<ringChar k := ((le_max_right ..).trans (le_max_right ..)).trans_lt char
  have threshold : t<ringChar k := ((le_max_left ..).trans (le_max_right ..)).trans_lt char
  have nz (a : ℕ) (pa : 0<a) (cap : a≤3) : (a:k)≠0 := fun z ↦
    (cap.trans_lt high).not_ge (Nat.le_of_dvd pa ((ringChar.spec k a).mp z))
  let _ : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let _ : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  rcases (show R=4 ∨ R=3 by omega) with rfl | rfl
  · obtain ⟨adm,rows⟩ := rankFour k ((show p₄≤t by simp [t,le_max_iff]).trans_lt threshold)
      F geo.1 eff H U A (desc ▸ flag) six (desc ▸ pos)
    exact take (by simp [j,le_max_iff]) (by simp [K,le_max_iff]) adm (rows ψ nt)
  have size := high.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  by_cases regular : noCommonRadicalHyperplane (geometric F) A S
  swap
  · unfold noCommonRadicalHyperplane at regular
    push Not at regular
    obtain ⟨J,dim,_,van⟩ := regular
    obtain ⟨adm,rows⟩ := factor k ((show pf≤t by simp [t]).trans_lt threshold)
      size F geo.1 eff H U A J (desc ▸ flag) six (desc ▸ pos) dim van
    exact take (by simp [j,le_max_iff]) (by simp [K,le_max_iff]) adm (rows ψ nt)
  by_cases conic : transverseRadicalPolarKernel (geometric F) A S
  swap
  · obtain ⟨adm,rows⟩ := surface k ((show ps≤t by simp [t,le_max_iff]).trans_lt threshold)
      F geo.1 eff H U A (desc ▸ flag) six (desc ▸ pos) (desc ▸ regular) (desc ▸ conic)
    exact take (by simp [j,le_max_iff]) (by simp [K,le_max_iff]) adm (rows ψ nt)
  by_cases off : transverseRadicalPolarKernel (geometric F) A (baseSpace H)
  · obtain ⟨adm,rows⟩ := transverse k ((show pa≤t by simp [t,le_max_iff]).trans_lt threshold)
      F geo.1 eff H U A (desc ▸ flag) six (desc ▸ pos) (Or.inr (Or.inr off))
    exact take (by simp [j,le_max_iff]) (by simp [K,le_max_iff]) adm (rows ψ nt)
  obtain ⟨adm,rows⟩ := marked k ((show pm≤t by simp [t,le_max_iff]).trans_lt threshold)
    F geo.1 eff H U A (desc ▸ flag) six (desc ▸ pos) (desc ▸ regular) (desc ▸ conic) off noPlane
  exact take (by simp [j,le_max_iff]) (by simp [K,le_max_iff]) adm (rows ψ nt)

end DimensionGrowth
