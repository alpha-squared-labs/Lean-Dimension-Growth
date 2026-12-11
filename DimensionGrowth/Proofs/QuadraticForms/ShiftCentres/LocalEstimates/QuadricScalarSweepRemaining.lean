/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricScalarSweepIntrinsic

/-! The quadric-span count in effective rank at least ten after counting the ternary levels of the
actual radical. Any remaining descended flag has ten to twelve effective variables. -/

@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def quadricSweepRemainingRows : Prop :=
  ∀ n ≥ 10, ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
    p₀<ringChar k → geoForm 3 F → effective F=n → singularCodim F 3 → quadricSpan F →
    let G := geometric F
    ∀ (H : Submodule k (Vec k n)) (A S : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ),
      normalFlag G A S (baseSpace H) R → finrank (Alg k) S+3=n → 3≤R →
      (∃ d∈S, ∃ x∈baseSpace H, eval x (polar G d)≠0) →
      (∀ Z, maxSingularComponent G Z → Z ⊆ (baseSpace H : Set _)) →
      ¬((∃ U : Submodule k (Vec k n),baseSpace U=S) ∧ quadricSweepDescendedRange (n-3) R) →
      ¬quadricDescendedRadicalFactor F A S R →
      let O := quadricEndpointOpen G A (baseSpace H) R
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex G (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

theorem quadricLocalRows_iff_sweepRemaining (gauss : Claim.quadraticAndScalarSums) :
    Claim.quadricLocalRows ↔ quadricSweepRemainingRows := by
  rw [quadricLocalRows_iff_ternaryRemaining gauss]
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
    obtain ⟨d,more⟩ := quadricSweepDescended_originalRows gauss N (by omega)
    refine ⟨max C 48,max b d,max p 3,?_⟩
    intro k _ _ F char geo full cod quad G H A S R flag width rk pos top _ common O ψ nt
    by_cases covered : (∃ U : Submodule k (Vec k (N+3)),baseSpace U=S) ∧ quadricSweepDescendedRange ((N+3)-3) R
    · obtain ⟨⟨U,rfl⟩,high⟩ := covered
      have qchar : 3<ringChar k := (le_max_right ..).trans_lt char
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
      have table := more k size F geo.1 full H U A R flag wu pos (by simpa only [Nat.add_sub_cancel] using high) ψ nt
      exact (table.enlarge (le_max_right ..)).monoConstant (le_max_right ..)
    · exact ((row k F ((le_max_left ..).trans_lt char) geo full cod quad H A S R flag width rk pos top covered common ψ nt).enlarge
        (le_max_left ..)).monoConstant (le_max_left ..)

end DimensionGrowth
