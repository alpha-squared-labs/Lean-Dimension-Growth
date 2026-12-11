/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricLocalRemainingRows

/-! The quadric-span count in effective rank at least ten after bounding every pair of distinct
split endpoint marks. -/

@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The original Fourier rows for a single marked flag outside the
descended high-rank family. Its full geometric orbit is removed. -/
def quadricUnpairedRemainingRows : Prop :=
  ∀ n ≥ 10, ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
    p₀<ringChar k → geoForm 3 F → effective F=n → singularCodim F 3 → quadricSpan F →
    let G := geometric F
    ∀ (H : Submodule k (Vec k n)) (A S : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ),
      normalFlag G A S (baseSpace H) R → finrank (Alg k) S+3=n → 3≤R →
      (∃ d∈S, ∃ x∈baseSpace H, eval x (polar G d)≠0) →
      (∀ Z, maxSingularComponent G Z → Z ⊆ (baseSpace H : Set _)) →
      ¬quadricDescendedHighRank S R →
      let O := quadricEndpointOpen G A (baseSpace H) R
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex G (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

theorem quadricLocalRows_iff_unpaired (gauss : Claim.quadraticAndScalarSums) :
    Claim.quadricLocalRows ↔ quadricUnpairedRemainingRows := by
  rw [quadricLocalRows_iff_remaining gauss]
  constructor
  · intro all n hn
    obtain ⟨C,b,p,row⟩ := all n hn
    exact ⟨C,b,p,fun k _ _ F char geo full cod quad H A S R flag width rk pos top exc ↦
      row k F char geo full cod quad H A S R flag width rk pos top exc none⟩
  · intro rest n hn
    obtain ⟨C,b,p,row⟩ := rest n hn
    obtain ⟨d,split⟩ := quadricSplitIntrinsic_markedRows
    refine ⟨max C 10,max b d,max p 3,?_⟩
    intro k _ _ F char geo full cod quad G H A S R flag width rk pos top exc pair
    cases pair with
    | none =>
      intro O ψ nt
      exact ((row k F ((le_max_left ..).trans_lt char) geo full cod quad H A S R flag width rk pos top exc ψ nt).enlarge
        (le_max_left ..)).monoConstant (le_max_left ..)
    | some q =>
      have r := q.rankFour
      have a := q.radicalRank
      have dim : finrank (Alg k) A+R=finrank (Alg k) S := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := flag
        exact eq
      have n10 : n=10 := by omega
      subst n
      subst R
      have posChar : 3<ringChar k := (le_max_right ..).trans_lt char
      have nz (a : ℕ) (pa : 0<a) (small : a≤3) : (a:k)≠0 := fun h ↦
        (small.trans_lt posChar).not_ge (Nat.le_of_dvd pa ((ringChar.spec k a).mp h))
      let _ : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
      let _ : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
      let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
      have size := posChar.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
      intro O ψ nt
      exact ((split k size F geo.1 full H A S flag width q ψ nt).enlarge (le_max_right ..)).monoConstant (le_max_right ..)

end DimensionGrowth
