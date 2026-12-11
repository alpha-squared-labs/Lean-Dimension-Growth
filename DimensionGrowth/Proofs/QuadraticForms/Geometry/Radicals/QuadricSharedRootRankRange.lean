/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootPhysicalRows
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootWideRows

/-! Numerical ranges for the original zero-cube, nonsplit shared-root
flag. Only one transverse rank in each of dimensions eleven and twelve
lies outside these estimates. -/
public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

theorem quadricSharedRoot_rankRange_originalRows (projection : Claim.projectScalarStrata) (d : ℕ) (seven : 7≤d) :
    let m := d+1
    ∃ (A : ℝ) (B p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
    p₀<ringChar k → 3≤Fintype.card k → ∀ {F : Poly k (m+2)},F.IsHomogeneous 3 → effective F=m+2 →
    ∀ {H : Submodule k (Vec k (m+2))} {D E S T : Submodule (Alg k) (Vec (Alg k) (m+2))} {R : ℕ},
    normalFlag (geometric F) D S (baseSpace H) R → finrank (Alg k) S+3=m+2 →
    sharedRootTensorFlag (geometric F) E S T (baseSpace H) → (∀ v∈T,eval v (geometric F)=0) →
    (¬∃ U : Submodule k (Vec k (m+2)),baseSpace U=S) →
    (10≤d ∨ d=9 ∧ R≠6 ∨ d=8 ∧ R≠5 ∨ d=7 ∧ 6≤R) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (n:=m+2) (fun z ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
      scalarPiece ψ F {x | geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) x}
        (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) A B := by
  dsimp only
  by_cases wide : 11≤d
  · obtain ⟨A,B,rows⟩ := quadricSharedRoot_wideOriginalRows (d+1) (by omega)
    exact ⟨A,B,0,Nat.cast_nonneg _,fun k _ _ _ _ _ _ _ card F hom full H D E S T R flag width tensor zero nonsplit _ ↦
      rows k card hom full flag width tensor zero nonsplit (Or.inl (by omega))⟩
  rcases (show d=7 ∨ d=8 ∨ d=9 ∨ d=10 by omega) with rfl|rfl|rfl|rfl
  · obtain ⟨A,B,p,nn,rows⟩ := quadricSharedRoot_physicalOriginalRows projection 7 12 (by decide)
      (by decide) (by decide) 6 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨A,B,p,nn,?_⟩
    intro k _ _ _ _ _ _ char card F hom full H D E S T R flag width tensor zero nonsplit covered
    apply rows k char card hom full flag width tensor zero nonsplit (by omega) (by norm_num)
    intro f hf cap lim
    by_cases two : f≤2
    · rw [ite_eq_left two]
      have hi : (6:ℝ)≤(max R (8-f-2):ℕ) := by exact_mod_cast (show 6≤ max R (8-f-2) by omega)
      change (8:ℝ)-((max R (8-f-2):ℕ):ℝ)/2+1≤6
      linarith only [hi]
    · rw [ite_eq_right two]
      have hi : (4:ℝ)≤(max R (8-f-2):ℕ) := by exact_mod_cast (show 4≤ max R (8-f-2) by omega)
      change (8:ℝ)-((max R (8-f-2):ℕ):ℝ)/2+0≤6
      linarith only [hi]
  · obtain ⟨A,B,p,nn,rows⟩ := quadricSharedRoot_physicalOriginalRows projection 8 14 (by decide)
      (by decide) (by decide) 7 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨A,B,p,nn,?_⟩
    intro k _ _ _ _ _ _ char card F hom full H D E S T R flag width tensor zero nonsplit covered
    apply rows k char card hom full flag width tensor zero nonsplit (by omega) (by norm_num)
    intro f hf cap lim
    by_cases two : f≤2
    · rw [ite_eq_left two]
      have hi : (6:ℝ)≤(max R (9-f-2):ℕ) := by exact_mod_cast (show 6≤ max R (9-f-2) by omega)
      change (9:ℝ)-((max R (9-f-2):ℕ):ℝ)/2+1≤7
      linarith only [hi]
    · rw [ite_eq_right two]
      have hi : (4:ℝ)≤(max R (9-f-2):ℕ) := by exact_mod_cast (show 4≤ max R (9-f-2) by omega)
      change (9:ℝ)-((max R (9-f-2):ℕ):ℝ)/2+0≤7
      linarith only [hi]
  · obtain ⟨A,B,p,nn,rows⟩ := quadricSharedRoot_physicalOriginalRows projection 9 15 (by decide)
      (by decide) (by decide) (15/2) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨A,B,p,nn,?_⟩
    intro k _ _ _ _ _ _ char card F hom full H D E S T R flag width tensor zero nonsplit covered
    apply rows k char card hom full flag width tensor zero nonsplit (by omega) (by norm_num)
    intro f hf cap lim
    by_cases two : f≤2
    · rw [ite_eq_left two]
      have hi : (7:ℝ)≤(max R (10-f-2):ℕ) := by exact_mod_cast (show 7≤ max R (10-f-2) by omega)
      change (10:ℝ)-((max R (10-f-2):ℕ):ℝ)/2+1≤15/2
      linarith only [hi]
    · rw [ite_eq_right two]
      have hi : (5:ℝ)≤(max R (10-f-2):ℕ) := by exact_mod_cast (show 5≤ max R (10-f-2) by omega)
      change (10:ℝ)-((max R (10-f-2):ℕ):ℝ)/2+0≤15/2
      linarith only [hi]
  · obtain ⟨A,B,p,nn,rows⟩ := quadricSharedRoot_physicalOriginalRows projection 10 17 (by decide)
      (by decide) (by decide) (17/2) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨A,B,p,nn,?_⟩
    intro k _ _ _ _ _ _ char card F hom full H D E S T R flag width tensor zero nonsplit covered
    apply rows k char card hom full flag width tensor zero nonsplit (by omega) (by norm_num)
    intro f hf cap lim
    by_cases two : f≤2
    · rw [ite_eq_left two]
      have hi : (7:ℝ)≤(max R (11-f-2):ℕ) := by exact_mod_cast (show 7≤ max R (11-f-2) by omega)
      change (11:ℝ)-((max R (11-f-2):ℕ):ℝ)/2+1≤17/2
      linarith only [hi]
    · rw [ite_eq_right two]
      have hi : (5:ℝ)≤(max R (11-f-2):ℕ) := by exact_mod_cast (show 5≤ max R (11-f-2) by omega)
      change (11:ℝ)-((max R (11-f-2):ℕ):ℝ)/2+0≤17/2
      linarith only [hi]

end DimensionGrowth
