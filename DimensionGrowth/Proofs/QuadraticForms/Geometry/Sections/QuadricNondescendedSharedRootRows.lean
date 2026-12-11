/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricOneBinaryAllRows
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricAllDescendedRows
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricNonDescendedAlternatives

/-! The quadric-span count in effective rank at least ten's residue-table reduction to the
nondescended shared-root pencil with the cubic vanishing on the second span. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def quadricSharedRootRemainingRows : Prop :=
  ∀ n ≥ 10, ∃ (C : ℝ) (b p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
    p₀<ringChar k → geoForm 3 F → effective F=n → singularCodim F 3 → quadricSpan F →
    let G := geometric F
    ∀ (H : Submodule k (Vec k n)) (A S : Submodule (Alg k) (Vec (Alg k) n)) (R : ℕ),
      normalFlag G A S (baseSpace H) R → finrank (Alg k) S+3=n → 3≤R →
      (∃ d∈S, ∃ x∈baseSpace H, eval x (polar G d)≠0) →
      (∀ Z, maxSingularComponent G Z → Z ⊆ (baseSpace H : Set _)) →
      ¬(∃ U : Submodule k (Vec k n),baseSpace U=S) →
      ∀ (T : Submodule (Alg k) (Vec (Alg k) n)),sharedRootTensorFlag G (sectionVertexSpace G (baseSpace H)) S T (baseSpace H) →
      (∀ x∈T,eval x G=0) →
      let O := quadricEndpointOpen G A (baseSpace H) R
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k (n+n) ↦
        if geomGrid (sectionVertex G (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b

theorem quadricLocalRows_iff_sharedRoot {H₀ : EtaleData} (ratio : Claim.cubicRatio H₀)
    (trace : Claim.traceAndWeights H₀) (betti : Claim.uniformBetti H₀) (weil : Claim.smoothLeadingFormSum)
    (centre : Claim.regularTernaryCentre referenceEtale) (projection : Claim.projectScalarStrata)
    (gauss : Claim.quadraticAndScalarSums) : Claim.quadricLocalRows ↔ quadricSharedRootRemainingRows := by
  rw [quadricLocalRows_iff_nondescendedSpans centre projection gauss]
  constructor
  · intro known n hn
    obtain ⟨C,b,p,row⟩ := known n hn
    exact ⟨C,b,p,fun k _ _ F char geo full cod quad H A S R flag width rk pos top missing _ _ _ ↦
      row k F char geo full cod quad H A S R flag width rk pos top missing⟩
  intro shared n hn
  obtain ⟨N,rfl⟩ : ∃ N,n=N+4 := ⟨n-4,by omega⟩
  obtain ⟨C,b,p,row⟩ := shared (N+4) hn
  obtain ⟨K,d,q,one⟩ := quadricOneBinary_all_originalRows ratio trace betti projection weil N (by omega)
  refine ⟨max K C,max d b,max (max p q) 3,?_⟩
  intro k _ _ F char geo full cod quad G H A S R flag width rk pos top missing
  have large : 3<ringChar k := by omega
  have nz (a : ℕ) (pa : 0<a) (small : a≤3) : (a:k)≠0 := fun h ↦
    (small.trans_lt large).not_ge (Nat.le_of_dvd pa ((ringChar.spec k a).mp h))
  let _ : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let _ : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  let _ : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (3:k))⟩
  rcases quadricNondescended_binaryAlternatives geo.1 cod flag width pos missing with binary|⟨T,tensor,van⟩
  · intro O ψ nt
    have size := large.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
    exact ((one k (by omega) size F geo.1 full H A _ S R flag width binary ψ nt).enlarge (le_max_left ..)).monoConstant (le_max_left ..)
  intro O ψ nt
  exact ((row k F (by omega) geo full cod quad H A S R flag width rk pos top missing T tensor van ψ nt).enlarge
    (le_max_right ..)).monoConstant (le_max_right ..)

end DimensionGrowth
