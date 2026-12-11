/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOddRadicalRows
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricFullRankRemaining

/-! Odd transverse rank for positive radical at the original endpoints.
Eleven or more effective coordinates now cover every descended flag. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

def quadricOddSweepRange (N R : ℕ) : Prop :=
  Odd R ∧ 5≤R ∧ R+2≤N ∧ N+7≤3*R

theorem quadricOddSweep_originalRows (gauss : Claim.quadraticAndScalarSums)
    (N : ℕ) (large : 7≤N) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
      p₀≤ringChar k → 3<Fintype.card k → ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → quadricOddSweepRange N M.rank →
      ∀ (B : Fin N → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k), (∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
        scalarPiece ψ F {y | (back (m:=N) y : Vec k 3) 0≠0} (fun _ _ a r ↦ a*r*(a+r)≠0)
          (front z) (back z)) A b := by
  obtain ⟨e,zero⟩ := quadricZeroCentre_original_rankInput_rows N large
  obtain ⟨K,p,kp,reg⟩ := quadricRegularCentre_oddRadical_fitsFifth N
  let n := N+3
  refine ⟨32+K,e+((n+n)+((n+n)+2)+1),p+1,by linarith,?_⟩
  intro k _ _ _ _ char size F cub full M sym range B bh pos C model ψ nt
  obtain ⟨c,ch,value⟩ := quadricModel_residualPolynomial F cub M B C model
  have form (x t) : eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z c) x t := by
    simpa only [value] using model x t
  have ess := quadricZeroCentre_tangentEssential_of_effective size F cub full M sym B C model
  have first := zero k size F cub full M sym B bh pos (Or.inr gauss) C model ψ nt
  have second := reg k (by omega) F cub M sym range.1 B bh ess range.2.2.1 range.2.1 range.2.2.2 c ch form ψ nt
  exact quadricCentre_originalRows_add kp F ψ first second

theorem quadricOddDescended_originalRows (centre : Claim.regularTernaryCentre referenceEtale)
    (projection : Claim.projectScalarStrata) (gauss : Claim.quadraticAndScalarSums) (N : ℕ) (large : 7≤N) :
    ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      p₀≤ringChar k → 3<Fintype.card k → ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (H U : Submodule k (Vec k (N+3))) (A : Submodule (Alg k) (Vec (Alg k) (N+3))) (R : ℕ),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) R → finrank k U=N →
      (∃ d∈baseSpace U, ∃ x∈baseSpace H, eval x (polar (geometric F) d)≠0) → ((quadricSweepDescendedRange N R ∨ R=N) ∨ quadricOddSweepRange N R) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | x∉H} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b := by
  obtain ⟨A,d,c,old⟩ := quadricFullRankDescended_originalRows centre projection gauss N large
  obtain ⟨K,a,p,kp,new⟩ := quadricOddSweep_originalRows gauss N large
  obtain ⟨b,lift⟩ := quadricBlockRows_to_descended_atChar N a p K kp (quadricOddSweepRange N) new
  refine ⟨max A K,max d b,max c p,?_⟩
  intro k _ _ _ _ _ char size F hom full H U D R flag width pos range ψ nt
  rcases range with known|odd
  · exact ((old k ((le_max_left ..).trans char) size F hom full H U D R flag width pos known ψ nt).enlarge
      (le_max_left ..)).monoConstant (le_max_left ..)
  · exact ((lift k ((le_max_right ..).trans char) size F hom full H U D R flag width pos (fun _ ↦ odd) ψ nt).enlarge
      (le_max_right ..)).monoConstant (le_max_right ..)

theorem quadricOddUncovered_widthRank {N R : ℕ} (width : 7≤N) (rank : 3≤R) (le : R≤N)
    (remaining : ¬((quadricSweepDescendedRange N R ∨ R=N) ∨ quadricOddSweepRange N R)) :
    N=7 ∧ (R=3 ∨ R=4 ∨ R=6) := by
  obtain ⟨prior,odd⟩ := not_or.mp remaining
  rcases quadricUncoveredDescended_widthRank width rank le prior with ⟨rfl,h⟩|⟨rfl,rfl⟩
  · rcases h with rfl|rfl|rfl|rfl
    · decide
    · decide
    · exact (odd ⟨⟨2,by decide⟩,by decide,by decide,by decide⟩).elim
    · decide
  · exact (odd ⟨⟨2,by decide⟩,by decide,by decide,by decide⟩).elim

theorem quadricDescendedRange_of_eleven {N R : ℕ} (width : 8≤N) (rank : 3≤R) (le : R≤N) :
    (quadricSweepDescendedRange N R ∨ R=N) ∨ quadricOddSweepRange N R := by
  by_contra missing
  have th := (quadricOddUncovered_widthRank (by omega) rank le missing).1
  omega

def quadricOddCentreRemainingRows : Prop :=
  ∀ n ≥ 10, ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
    p₀<ringChar k → geoForm 3 F → effective F=n → singularCodim F 3 → quadricSpan F →
    let G := geometric F
    ∀ (H : Submodule k (Vec k n)) (A S : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ),
      normalFlag G A S (baseSpace H) R → finrank (Alg k) S+3=n → 3≤R →
      (∃ d∈S, ∃ x∈baseSpace H, eval x (polar G d)≠0) →
      (∀ Z, maxSingularComponent G Z → Z ⊆ (baseSpace H : Set _)) →
      ¬((∃ U : Submodule k (Vec k n),baseSpace U=S) ∧ ((quadricSweepDescendedRange (n-3) R ∨ R=n-3) ∨ quadricOddSweepRange (n-3) R)) →
      ¬quadricDescendedRadicalFactor F A S R →
      let O := quadricEndpointOpen G A (baseSpace H) R
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex G (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

theorem quadricLocalRows_iff_oddRemaining (centre : Claim.regularTernaryCentre referenceEtale)
    (projection : Claim.projectScalarStrata) (gauss : Claim.quadraticAndScalarSums) :
    Claim.quadricLocalRows ↔ quadricOddCentreRemainingRows := by
  rw [quadricLocalRows_iff_singularTransverse centre projection gauss]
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
    obtain ⟨K,d,c,more⟩ := quadricOddDescended_originalRows centre projection gauss N (by omega)
    refine ⟨max C K,max b d,max p (max c 3),?_⟩
    intro k _ _ F char geo full cod quad G H A S R flag width rk pos top _ common O ψ nt
    by_cases covered : (∃ U : Submodule k (Vec k (N+3)),baseSpace U=S) ∧ ((quadricSweepDescendedRange ((N+3)-3) R ∨ R=(N+3)-3) ∨ quadricOddSweepRange ((N+3)-3) R)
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
