/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricFullRankRegular
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricScalarSweepRemaining

/-! The `Claim.quadricLocalRows` nonopposite residual after applying the regular ternary
centre theorem to every full-rank descended span on its prescribed open. -/

@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The numerical descended residual consists of five width and rank pairs. -/
theorem quadricUncoveredDescended_widthRank {N R : ℕ} (width : 7≤N) (rank : 3≤R) (le : R≤N)
    (remaining : ¬(quadricSweepDescendedRange N R ∨ R=N)) :
    (N=7 ∧ (R=3 ∨ R=4 ∨ R=5 ∨ R=6)) ∨ (N=8 ∧ R=5) := by
  unfold quadricSweepDescendedRange quadricSweepRange quadricTernaryRange at remaining
  omega

theorem quadricDescendedRange_of_twelve {N R : ℕ} (width : 9≤N) (rank : 3≤R) (le : R≤N) :
    quadricSweepDescendedRange N R ∨ R=N := by
  by_contra missing
  rcases quadricUncoveredDescended_widthRank (by omega) rank le missing with h|h <;> omega

theorem quadricFullRankDescended_originalRows (centre : Claim.regularTernaryCentre referenceEtale)
    (projection : Claim.projectScalarStrata) (gauss : Claim.quadraticAndScalarSums) (N : ℕ) (large : 7≤N) :
    ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      p₀≤ringChar k → 3<Fintype.card k → ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (H U : Submodule k (Vec k (N+3))) (A : Submodule (Alg k) (Vec (Alg k) (N+3))) (R : ℕ),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) R → finrank k U=N →
      (∃ d∈baseSpace U, ∃ x∈baseSpace H, eval x (polar (geometric F) d)≠0) → (quadricSweepDescendedRange N R ∨ R=N) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | x∉H} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b := by
  obtain ⟨d,old⟩ := quadricSweepDescended_originalRows gauss N large
  by_cases small : N≤9
  · obtain ⟨K,a,p,new⟩ := quadricFullRank_originalRows centre projection gauss N large small
    obtain ⟨b,lift⟩ := quadricBlockRows_to_descended_atChar N a p K (Nat.cast_nonneg _) (fun R ↦ R=N) new
    refine ⟨max 48 K,max d b,p,?_⟩
    intro k _ _ _ _ _ char size F hom full H U A R flag width pos range ψ nt
    rcases range with known|same
    · exact ((old k size F hom full H U A R flag width pos known ψ nt).enlarge
        (le_max_left ..)).monoConstant (le_max_left ..)
    · exact ((lift k char size F hom full H U A R flag width pos (fun _ ↦ same) ψ nt).enlarge
        (le_max_right ..)).monoConstant (le_max_right ..)
  · refine ⟨48,d,0,?_⟩
    intro k _ _ _ _ _ _ size F hom full H U A R flag width pos range ψ nt
    apply old k size F hom full H U A R flag width pos _ ψ nt
    rcases range with known|rfl
    · exact known
    · exact Or.inr (Or.inr ⟨by omega,by omega⟩)

def quadricSingularTransverseRemainingRows : Prop :=
  ∀ n ≥ 10, ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
    p₀<ringChar k → geoForm 3 F → effective F=n → singularCodim F 3 → quadricSpan F →
    let G := geometric F
    ∀ (H : Submodule k (Vec k n)) (A S : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ),
      normalFlag G A S (baseSpace H) R → finrank (Alg k) S+3=n → 3≤R →
      (∃ d∈S, ∃ x∈baseSpace H, eval x (polar G d)≠0) →
      (∀ Z, maxSingularComponent G Z → Z ⊆ (baseSpace H : Set _)) →
      ¬((∃ U : Submodule k (Vec k n),baseSpace U=S) ∧ (quadricSweepDescendedRange (n-3) R ∨ R=n-3)) →
      ¬quadricDescendedRadicalFactor F A S R →
      let O := quadricEndpointOpen G A (baseSpace H) R
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex G (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

theorem quadricLocalRows_iff_singularTransverse (centre : Claim.regularTernaryCentre referenceEtale)
    (projection : Claim.projectScalarStrata) (gauss : Claim.quadraticAndScalarSums) :
    Claim.quadricLocalRows ↔ quadricSingularTransverseRemainingRows := by
  rw [quadricLocalRows_iff_sweepRemaining gauss]
  constructor
  · intro all n hn
    obtain ⟨C,b,p,row⟩ := all n hn
    refine ⟨C,b,p,?_⟩
    intro k _ _ F char geo full cod quad G H A S R flag width rk pos top uncovered common
    apply row k F char geo full cod quad H A S R flag width rk pos top _ common
    rintro ⟨desc,old⟩
    apply uncovered ⟨desc,?_⟩
    exact Or.inl old
  · intro rest n hn
    obtain ⟨N,rfl⟩ : ∃ N,n=N+3 := ⟨n-3,by omega⟩
    obtain ⟨C,b,p,row⟩ := rest (N+3) hn
    obtain ⟨K,d,c,more⟩ := quadricFullRankDescended_originalRows centre projection gauss N (by omega)
    refine ⟨max C K,max b d,max p (max c 3),?_⟩
    intro k _ _ F char geo full cod quad G H A S R flag width rk pos top _ common O ψ nt
    by_cases covered : (∃ U : Submodule k (Vec k (N+3)),baseSpace U=S) ∧ (quadricSweepDescendedRange ((N+3)-3) R ∨ R=(N+3)-3)
    · obtain ⟨⟨U,rfl⟩,high⟩ := covered
      have qchar : 3<ringChar k := (le_max_right c 3).trans_lt ((le_max_right p _).trans_lt char)
      have nz (a : ℕ) (pa : 0<a) (small : a≤3) : (a:k)≠0 := fun h ↦
        (small.trans_lt qchar).not_ge (Nat.le_of_dvd pa ((ringChar.spec k a).mp h))
      let _ : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
      let _ : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
      let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
      have size := qchar.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
      have wu : finrank k U=N := by rw [baseSpace_finrank] at width;omega
      have mask : {x | geomGrid O x}={x | x∉H} := by
        dsimp only [O,G]
        rw [quadricUnfactoredDescended_open F A U H common]
        ext x
        change x∉planeFieldPoints k (baseSpace H) ↔ x∉H
        rw [show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H]
      rw [mask]
      have table := more k ((le_max_left c 3).trans ((le_max_right p _).trans char.le)) size F geo.1 full H U A R flag wu pos (by simpa only [Nat.add_sub_cancel] using high) ψ nt
      exact (table.enlarge (le_max_right ..)).monoConstant (le_max_right ..)
    · exact ((row k F ((le_max_left ..).trans_lt char) geo full cod quad H A S R flag width rk pos top covered common ψ nt).enlarge
        (le_max_left ..)).monoConstant (le_max_left ..)

end DimensionGrowth
