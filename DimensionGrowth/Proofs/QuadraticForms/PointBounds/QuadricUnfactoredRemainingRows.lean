/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSingleFactorIntrinsicRows
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricUnpairedRemainingRows

/-! The quadric-span count in effective rank at least ten after removing every exceptional single
flag whose span descends and whose radical polars admit a common hyperplane. -/

@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def quadricDescendedRadicalFactor {k : Type} [Field k] {n : ℕ} (F : Poly k n)
    (A S : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ) : Prop :=
  (∃ U : Submodule k (Vec k n),baseSpace U=S) ∧ R=4 ∧ finrank (Alg k) A=3 ∧
    ∃ J : Submodule (Alg k) (Vec (Alg k) n),finrank (Alg k) J+1=n ∧
      ∀ a∈A, ∀ x∈J,eval x (polar (geometric F) a)=0

theorem quadricUnfactoredDescended_open {k : Type} [Field k] {n R : ℕ} (F : Poly k n)
    (A : Submodule (Alg k) (Vec (Alg k) n)) (S H : Submodule k (Vec k n))
    (remaining : ¬quadricDescendedRadicalFactor F A (baseSpace S) R) :
    quadricEndpointOpen (geometric F) A (baseSpace H) R={x | x∉baseSpace H} := by
  ext x
  exact ⟨And.left,fun hx ↦ ⟨hx,fun J rk rd jd _ van ↦ (remaining ⟨⟨S,rfl⟩,rk,rd,J,jd,van⟩).elim⟩⟩

def quadricUnfactoredRemainingRows : Prop :=
  ∀ n ≥ 10, ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
    p₀<ringChar k → geoForm 3 F → effective F=n → singularCodim F 3 → quadricSpan F →
    let G := geometric F
    ∀ (H : Submodule k (Vec k n)) (A S : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ),
      normalFlag G A S (baseSpace H) R → finrank (Alg k) S+3=n → 3≤R →
      (∃ d∈S, ∃ x∈baseSpace H, eval x (polar G d)≠0) →
      (∀ Z, maxSingularComponent G Z → Z ⊆ (baseSpace H : Set _)) →
      ¬quadricDescendedHighRank S R →
      ¬quadricDescendedRadicalFactor F A S R →
      let O := quadricEndpointOpen G A (baseSpace H) R
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex G (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

theorem quadricLocalRows_iff_unfactored (gauss : Claim.quadraticAndScalarSums) :
    Claim.quadricLocalRows ↔ quadricUnfactoredRemainingRows := by
  rw [quadricLocalRows_iff_unpaired gauss]
  constructor
  · intro all n hn
    obtain ⟨C,b,p,row⟩ := all n hn
    exact ⟨C,b,p,fun k _ _ F char geo full cod quad H A S R flag width rk pos top exc _ ↦
      row k F char geo full cod quad H A S R flag width rk pos top exc⟩
  · intro rest n hn
    obtain ⟨C,b,p,row⟩ := rest n hn
    obtain ⟨d,single⟩ := quadricSingleFactorIntrinsic_rows gauss
    refine ⟨max C 35,max b d,max p 3,?_⟩
    intro k _ _ F char geo full cod quad G H A S R flag width rk pos top exc
    by_cases common : quadricDescendedRadicalFactor F A S R
    · obtain ⟨⟨U,rfl⟩,rfl,rd,J,jd,van⟩ := common
      have dim : finrank (Alg k) A+4=finrank (Alg k) (baseSpace U) := by
        obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := flag
        exact eq
      have n10 : n=10 := by omega
      subst n
      have posChar : 3<ringChar k := (le_max_right ..).trans_lt char
      have nz (a : ℕ) (pa : 0<a) (small : a≤3) : (a:k)≠0 := fun h ↦
        (small.trans_lt posChar).not_ge (Nat.le_of_dvd pa ((ringChar.spec k a).mp h))
      let _ : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
      let _ : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
      let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
      have size := posChar.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
      intro O ψ nt
      have lim : (if J=baseSpace H then (35:ℝ) else 10)≤35 := by split <;> norm_num
      exact ((single k size F geo.1 full H U A J flag width rd jd pos van ψ nt).enlarge (le_max_right ..)).monoConstant
        (lim.trans (le_max_right ..))
    · intro O ψ nt
      exact ((row k F ((le_max_left ..).trans_lt char) geo full cod quad H A S R flag width rk pos top exc common ψ nt).enlarge
        (le_max_left ..)).monoConstant (le_max_left ..)

end DimensionGrowth
