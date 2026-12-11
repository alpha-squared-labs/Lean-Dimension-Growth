/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent

/-! The remaining local Fourier estimates of the quadric-span count in effective rank at least
ten, after restoring all high-rank descended flags and the complete prescribed endpoint divisor. -/

@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def quadricDescendedHighRank {k : Type} [Field k] {n : ℕ}
    (S : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ) : Prop :=
  (∃ U : Submodule k (Vec k n), baseSpace U=S) ∧
    (n-3+19≤3*R ∨ R<n-3 ∧ n-3+13≤3*R ∨ 19≤n)

theorem quadricDescendedHighRank_markedRows (n : ℕ) (large : 10≤n) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      3<Fintype.card k → ∀ (F : Poly k n), F.IsHomogeneous 3 → effective F=n →
      ∀ (H : Submodule k (Vec k n)) (A S : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ),
      normalFlag (geometric F) A S (baseSpace H) R → finrank (Alg k) S+3=n →
      (∃ d∈S, ∃ x∈baseSpace H, eval x (polar (geometric F) d)≠0) →
      quadricDescendedHighRank S R → Claim.quadraticAndScalarSums →
      ∀ pair : Option (SplitQuadricEndpointPair (geometric F) A S (baseSpace H) R),
      let O := quadricMarkedEndpointOpen (geometric F) A S (baseSpace H) R pair
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) 34 b := by
  obtain ⟨N,rfl⟩ : ∃ N, n=N+3 := ⟨n-3,by omega⟩
  obtain ⟨b,row⟩ := quadricGroundFlag_fixedRows N (by omega)
  refine ⟨b,?_⟩
  intro k _ _ _ _ _ size F hom full H A S R flag width pos covered gauss pair
  obtain ⟨⟨U,rfl⟩,high⟩ := covered
  obtain ⟨A₀,ground⟩ := normalFlag_ground_of_span hom flag
  have test : N+19≤3*R ∨ R<N ∧ N+13≤3*R ∨ 16≤N := by omega
  have wr : finrank k U=N := by rw [baseSpace_finrank] at width;omega
  have table := row k size F hom full A₀ U H R ground wr test (normalFlag_positive_ground hom ground.2.1 pos) gauss
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rg⟩ := flag
  have ordinary : ¬(R=4 ∧ finrank (Alg k) A=3) := by omega
  cases pair with
  | some p => exact (ordinary ⟨p.rankFour,p.radicalRank⟩).elim
  | none =>
    have mask : quadricMarkedEndpointOpen (geometric F) A (baseSpace U) (baseSpace H) R none =
        {x | x ∉ baseSpace H} := by
      ext x
      exact ⟨And.left,fun hx ↦ ⟨hx,fun _ r d ↦ (ordinary ⟨r,d⟩).elim⟩⟩
    dsimp only
    rwa [mask]

/-- The original nonopposite Fourier bound, restricted to the flags
whose estimates have yet to be supplied. The endpoint divisor is fixed. -/
def quadricLocalRemainingRows : Prop :=
  ∀ n ≥ 10, ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
    p₀<ringChar k → geoForm 3 F → effective F=n → singularCodim F 3 → quadricSpan F →
    let G := geometric F
    ∀ (H : Submodule k (Vec k n)) (A S : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ),
      normalFlag G A S (baseSpace H) R → finrank (Alg k) S+3=n → 3≤R →
      (∃ d∈S, ∃ x∈baseSpace H, eval x (polar G d)≠0) →
      (∀ Z, maxSingularComponent G Z → Z ⊆ (baseSpace H : Set _)) →
      ¬quadricDescendedHighRank S R →
      ∀ pair : Option (SplitQuadricEndpointPair G A S (baseSpace H) R),
      let O := quadricMarkedEndpointOpen G A S (baseSpace H) R pair
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex G (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

theorem quadricLocalRows_iff_remaining (gauss : Claim.quadraticAndScalarSums) :
    Claim.quadricLocalRows ↔ quadricLocalRemainingRows := by
  classical
  constructor
  · intro all n hn
    obtain ⟨C,b,p,rows⟩ := all n hn
    exact ⟨C,b,p,fun k _ _ F char geo full cod quad H A S R flag width rk pos top _ pair ↦
      (rows k F char geo full cod quad H A S R flag width rk pos top pair).2⟩
  · intro rest n hn
    obtain ⟨C,b,p,residual⟩ := rest n hn
    obtain ⟨d,high⟩ := quadricDescendedHighRank_markedRows n hn
    let B := max (n+4) (max b d)
    refine ⟨max C 34,B,max p 3,?_⟩
    intro k _ _ F char geo full cod quad G H A S R flag width rk pos top pair O
    have posChar : 3<ringChar k := (le_max_right ..).trans_lt char
    have nz (a : ℕ) (pa : 0<a) (small : a≤3) : (a:k)≠0 := fun h ↦
      (small.trans_lt posChar).not_ge (Nat.le_of_dvd pa ((ringChar.spec k a).mp h))
    let _ : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
    let _ : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
    let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
    have size := posChar.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
    obtain ⟨cx,V,hV,len,hyp,mask,stable⟩ := quadricMarkedEndpointOpen_admissible geo.1 full flag width pair
    refine ⟨⟨cx.enlarge (le_max_left ..),V,hV,len.trans (le_max_left ..),hyp,mask,stable⟩,?_⟩
    intro ψ nt
    by_cases hc : quadricDescendedHighRank S R
    · exact (((high k size F geo.1 full H A S R flag width pos hc gauss pair).2 ψ nt).enlarge
        ((le_max_right b d).trans (le_max_right ..))).monoConstant (le_max_right ..)
    · exact ((residual k F ((le_max_left ..).trans_lt char) geo full cod quad H A S R flag width rk pos top hc pair ψ nt).enlarge
        ((le_max_left b d).trans (le_max_right ..))).monoConstant (le_max_left ..)

end DimensionGrowth
