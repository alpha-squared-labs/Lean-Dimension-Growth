/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricNondescendedRemaining
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricTenRankFour

/-! The full original table whenever the normal span descends, including
the prescribed common-factor endpoint open and the original section vertex. -/
public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth

theorem quadricAllDescended_originalRows (centre : Claim.regularTernaryCentre referenceEtale)
    (projection : Claim.projectScalarStrata) (gauss : Claim.quadraticAndScalarSums) (N : ℕ) (wide : 7≤N) :
    ∃ (C : ℝ) (b p₀ : ℕ),∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      p₀≤ringChar k → 3<Fintype.card k → ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (H U : Submodule k (Vec k (N+3))) (A : Submodule (Alg k) (Vec (Alg k) (N+3))) (R : ℕ),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) R → finrank k U=N → 3≤R →
      (∃ d∈baseSpace U, ∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) →
      let O := quadricEndpointOpen (geometric F) A (baseSpace H) R
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b := by
  obtain ⟨A,b,p,old⟩ := quadricOddDescended_originalRows centre projection gauss N wide
  obtain ⟨K,e,c,new⟩ := (quadricTen_rankSix_descended projection gauss).or ((quadricTen_rankFour_descended projection gauss).or
    (quadricTen_rankThree_descended projection gauss))
  obtain ⟨d,common⟩ := quadricSingleFactorIntrinsic_rows gauss
  refine ⟨max (max A K) 35,max (max b e) d,max p c,?_⟩
  intro k _ _ _ _ _ char size F hom full H U Z R flag width rank pos O ψ nt
  have dim := baseSpace_finrank U
  have ar : finrank (Alg k) Z+R=finrank (Alg k) (baseSpace U) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := flag
    exact eq
  by_cases cf : quadricDescendedRadicalFactor F Z (baseSpace U) R
  · obtain ⟨_,rfl,rd,J,jd,van⟩ := cf
    have spanWidth : finrank (Alg k) (baseSpace U)+3=N+3 := by rw [baseSpace_finrank,width]
    obtain rfl : N=7 := by omega
    have table := common k size F hom full H U Z J flag spanWidth rd jd pos van ψ nt
    have lim : (if J=baseSpace H then (35:ℝ) else 10)≤35 := by split <;> norm_num
    exact (table.enlarge (le_max_right ..)).monoConstant (lim.trans (le_max_right ..))
  have mask : {x | geomGrid O x}={x | x∉H} := by
    dsimp only [O]
    rw [quadricUnfactoredDescended_open F Z U H cf]
    ext x;change x∉planeFieldPoints k (baseSpace H) ↔ x∉H
    rw [show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H]
  rw [mask]
  by_cases covered : (quadricSweepDescendedRange N R ∨ R=N) ∨ quadricOddSweepRange N R
  · have t := old k ((le_max_left ..).trans char) size F hom full H U Z R flag width pos covered ψ nt
    exact (t.enlarge ((le_max_left b e).trans (le_max_left ..))).monoConstant ((le_max_left A K).trans (le_max_left ..))
  · obtain ⟨rfl,pick⟩ := quadricOddUncovered_widthRank wide rank (by omega) covered
    have t := new k ((le_max_right ..).trans char) size F hom full H U Z R flag width pos
      (by rcases pick with h|h|h <;> simp [h]) cf ψ nt
    exact (t.enlarge ((le_max_right b e).trans (le_max_left ..))).monoConstant ((le_max_right A K).trans (le_max_left ..))

theorem quadricLocalRows_iff_nondescendedSpans (centre : Claim.regularTernaryCentre referenceEtale)
    (projection : Claim.projectScalarStrata) (gauss : Claim.quadraticAndScalarSums) :
    Claim.quadricLocalRows ↔ quadricNondescendedRemainingRows :=
  quadricLocalRows_iff_nondescended centre projection gauss (quadricTen_rankFour_descended projection gauss)

end DimensionGrowth
