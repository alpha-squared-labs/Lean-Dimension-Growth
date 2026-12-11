/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootPositiveRows
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricNondescendedSharedRootRows
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricNondescendedSharedRootRows
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootRankRange

/-! The full original-field transform for a nonsplit shared-root flag
with vanishing cubic on its descended codimension-two span. -/
public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

theorem quadricSharedRoot_nondescendedOriginalRows (projection : Claim.projectScalarStrata) (d : ℕ) (seven : 7≤d) :
    let m := d+1
    ∃ (A : ℝ) (B p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
    p₀<ringChar k → 3≤Fintype.card k → ∀ {F : Poly k (m+2)},F.IsHomogeneous 3 → effective F=m+2 →
    ∀ {H : Submodule k (Vec k (m+2))} {D E S T : Submodule (Alg k) (Vec (Alg k) (m+2))} {R : ℕ},
    normalFlag (geometric F) D S (baseSpace H) R → finrank (Alg k) S+3=m+2 →
    sharedRootTensorFlag (geometric F) E S T (baseSpace H) → (∀ v∈T,eval v (geometric F)=0) →
    (¬∃ U : Submodule k (Vec k (m+2)),baseSpace U=S) →
    3≤R →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (n:=m+2) (fun z ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
      scalarPiece ψ F {x | geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) x}
        (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) A B := by
  intro m
  obtain ⟨A,B,p,nn,known⟩ := quadricSharedRoot_rankRange_originalRows projection d seven
  obtain ⟨C,b,positive⟩ := quadricSharedRoot_positiveOriginalRows m (by dsimp [m];omega)
  refine ⟨max A C,max B b,max p m,nn.trans (le_max_left ..),?_⟩
  intro k _ _ _ _ _ _ char card F hom full H D E S T R flag width tensor zero nonsplit low ψ nt
  by_cases range : 10≤d ∨ d=9 ∧ R≠6 ∨ d=8 ∧ R≠5 ∨ d=7 ∧ 6≤R
  · exact ((known k ((le_max_left ..).trans_lt char) card hom full flag width tensor zero nonsplit range ψ nt).enlarge
      (le_max_left ..)).monoConstant (le_max_left ..)
  have size : m≤Fintype.card k := ((le_max_right p m).trans_lt char).le.trans
    (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have remain := positive k size card hom full flag width tensor zero nonsplit low
    (by dsimp [m];omega) (by dsimp [m];omega) ψ nt
  exact (remain.enlarge (le_max_right ..)).monoConstant (le_max_right ..)

theorem quadricSharedRoot_remainingRows (projection : Claim.projectScalarStrata) : quadricSharedRootRemainingRows := by
  intro n hn
  obtain ⟨d,rfl⟩ : ∃ d,n=(d+1)+2 := ⟨n-3,by omega⟩
  obtain ⟨C,b,p,_,all⟩ := quadricSharedRoot_nondescendedOriginalRows projection d (by omega)
  refine ⟨C,b,max p 3,?_⟩
  intro k _ _ F char geo full _ _ G H A S R flag width rk _ _ missing T tensor van O ψ nt
  have large : 3<ringChar k := (le_max_right ..).trans_lt char
  have nz (i : ℕ) (pos : 0 < i) (cap : i≤3) : (i:k)≠0 := fun eq ↦
    (cap.trans_lt large).not_ge (Nat.le_of_dvd pos ((ringChar.spec k i).mp eq))
  let _ : NeZero (2:k) := ⟨nz 2 (by decide) (by decide)⟩
  let _ : NeZero (3:k) := ⟨nz 3 (by decide) (by decide)⟩
  let _ : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (NeZero.ne (2:k))⟩
  have size := large.le.trans (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  exact all k ((le_max_left ..).trans_lt char) size geo.1 full flag width tensor van missing rk ψ nt

end DimensionGrowth
