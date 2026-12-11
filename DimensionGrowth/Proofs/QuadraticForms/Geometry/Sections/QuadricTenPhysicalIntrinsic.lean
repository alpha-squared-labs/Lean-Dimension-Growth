/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricTenPhysicalRows

/-! A table proved in the ten-variable ground flag removes its prescribed
ranks from the public residual. The common-factor table is already available
on its marked open. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

def quadricTenDescendedTable (covered : ℕ → Prop) : Prop :=
  ∃ (C : ℝ) (b p₀ : ℕ),∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
    p₀≤ringChar k → 3<Fintype.card k → ∀ (F : Poly k 10), F.IsHomogeneous 3 → effective F=10 →
    ∀ (H U : Submodule k (Vec k 10)) (A : Submodule (Alg k) (Vec (Alg k) 10)) (R : ℕ),
    normalFlag (geometric F) A (baseSpace U) (baseSpace H) R → finrank k U=7 →
    (∃ d∈baseSpace U, ∃ x∈baseSpace H, eval x (polar (geometric F) d)≠0) → covered R →
    ¬quadricDescendedRadicalFactor F A (baseSpace U) R →
    ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k (10+10) ↦
      if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | x∉H} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

theorem quadricTenDescendedTable.or {P Q : ℕ → Prop} (left : quadricTenDescendedTable P)
    (right : quadricTenDescendedTable Q) : quadricTenDescendedTable fun R ↦ P R ∨ Q R := by
  obtain ⟨C,b,p,f⟩ := left
  obtain ⟨D,c,q,g⟩ := right
  refine ⟨max C D,max b c,max p q,?_⟩
  intro k _ _ _ _ _ char size F hom full H U A R flag width positive pick nf ψ nt
  rcases pick with first | second
  · exact ((f k ((le_max_left ..).trans char) size F hom full H U A R flag width positive first nf ψ nt).enlarge
      (le_max_left ..)).monoConstant (le_max_left ..)
  · exact ((g k ((le_max_right ..).trans char) size F hom full H U A R flag width positive second nf ψ nt).enlarge
      (le_max_right ..)).monoConstant (le_max_right ..)

theorem quadricTen_rankSix_descended (projection : Claim.projectScalarStrata) (gauss : Claim.quadraticAndScalarSums) :
    quadricTenDescendedTable (·=6) := by
  obtain ⟨K,a,p,nn,f⟩ := quadricTen_rankSix_originalRows projection gauss
  obtain ⟨b,table⟩ := quadricBlockRows_to_descended_atChar 7 a p K nn (·=6) f
  refine ⟨K,b,p,?_⟩
  intro k _ _ _ _ _ char size F hom full H U A R flag width positive six _ ψ nt
  exact table k char size F hom full H U A R flag width positive (fun _ ↦ six) ψ nt

def quadricTenRemainingRows (covered : ℕ → Prop) : Prop :=
  ∀ n ≥ 10, ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
    p₀<ringChar k → geoForm 3 F → effective F=n → singularCodim F 3 → quadricSpan F →
    let G := geometric F
    ∀ (H : Submodule k (Vec k n)) (A S : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ),
      normalFlag G A S (baseSpace H) R → finrank (Alg k) S+3=n → 3≤R →
      (∃ d∈S, ∃ x∈baseSpace H, eval x (polar G d)≠0) →
      (∀ Z, maxSingularComponent G Z → Z ⊆ (baseSpace H : Set _)) →
      ¬((∃ U : Submodule k (Vec k n),baseSpace U=S) ∧ ((quadricSweepDescendedRange (n-3) R ∨ R=n-3) ∨ quadricOddSweepRange (n-3) R)) →
      ¬((∃ U : Submodule k (Vec k n),baseSpace U=S) ∧ n=10 ∧ covered R) →
      ¬quadricDescendedRadicalFactor F A S R →
      let O := quadricEndpointOpen G A (baseSpace H) R
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex G (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

theorem quadricLocalRows_iff_tenRemaining (centre : Claim.regularTernaryCentre referenceEtale)
    (projection : Claim.projectScalarStrata) (gauss : Claim.quadraticAndScalarSums)
    (P : ℕ → Prop) (new : quadricTenDescendedTable P) :
    Claim.quadricLocalRows ↔ quadricTenRemainingRows P := by
  rw [quadricLocalRows_iff_oddRemaining centre projection gauss]
  constructor
  · intro all n hn
    obtain ⟨C,b,p,f⟩ := all n hn
    exact ⟨C,b,p, fun k _ _ F char geo full cod quad H A S R flag width rk pos top old _ nf ↦
      f k F char geo full cod quad H A S R flag width rk pos top old nf⟩
  · intro rest n hn
    obtain ⟨C,b,p,row⟩ := rest n hn
    obtain ⟨K,d,c,more⟩ := new
    refine ⟨max C K,max b d,max p (max c 3),?_⟩
    intro k _ _ F char geo full cod quad G H A S R flag width rk pos top old common O ψ nt
    by_cases covered : (∃ U : Submodule k (Vec k n),baseSpace U=S) ∧ n=10 ∧ P R
    · obtain ⟨⟨U,rfl⟩,rfl,high⟩ := covered
      have qchar : 3<ringChar k := (le_max_right c 3).trans_lt ((le_max_right p _).trans_lt char)
      have nz (a : ℕ) (pa : 0<a) (small : a≤3) : (a:k)≠0 := fun h ↦
        (small.trans_lt qchar).not_ge (Nat.le_of_dvd pa ((ringChar.spec k a).mp h))
      let _ : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
      let _ : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
      let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
      have size := qchar.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
      have wu : finrank k U=7 := by rw [baseSpace_finrank] at width;omega
      have mask : {x | geomGrid O x}={x | x∉H} := by
        dsimp only [O,G]
        rw [quadricUnfactoredDescended_open F A U H common]
        ext x
        change x∉planeFieldPoints k (baseSpace H) ↔ x∉H
        rw [show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H]
      rw [mask]
      have table := more k ((le_max_left c 3).trans ((le_max_right p _).trans char.le)) size F geo.1 full H U A R flag wu pos high common ψ nt
      exact (table.enlarge (le_max_right ..)).monoConstant (le_max_right ..)
    · exact ((row k F ((le_max_left ..).trans_lt char) geo full cod quad H A S R flag width rk pos top old covered common ψ nt).enlarge
        (le_max_left ..)).monoConstant (le_max_left ..)

end DimensionGrowth
