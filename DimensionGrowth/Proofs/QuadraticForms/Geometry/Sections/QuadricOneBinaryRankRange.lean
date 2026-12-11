/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricOneBinaryPhysicalRows

/-! Numerical specialization of the original single-output estimates in
dimensions ten through thirteen, together with the direct higher-dimensional
bound. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem quadricOneBinary_rankRange_originalRows {H₀ : EtaleData} (ratio : Claim.cubicRatio H₀)
    (trace : Claim.traceAndWeights H₀) (betti : Claim.uniformBetti H₀) (projection : Claim.projectScalarStrata)
    (N : ℕ) (wide : 6≤N) :
    ∃ (K : ℝ) (b p₀ : ℕ),∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)]
      [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)],p₀<ringChar k → 3<Fintype.card k →
      ∀ (F : Poly k (N+4)),F.IsHomogeneous 3 → effective F=(N+4) → ∀ (H : Submodule k (Vec k (N+4)))
      (A E S : Submodule (Alg k) (Vec (Alg k) (N+4))) (R : ℕ),normalFlag (geometric F) A S (baseSpace H) R →
      finrank (Alg k) S+3=(N+4) → oneBinaryOutput (geometric F) E S (baseSpace H) → (9≤N ∨ R≤N-1 ∧ (7≤N ∨ R≤4)) →
      ∀ ψ : AddChar k ℂ,ψ≠1 → fitsFifth (fun z : Vec k ((N+4)+(N+4)) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid (quadricEndpointOpen (geometric F) A (baseSpace H) R) x}
            (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) K b := by
  by_cases large : 10≤N
  · obtain ⟨K,b,p,old⟩ := quadricOneBinary_originalRows_of_regularBudget ratio trace betti N wide
    refine ⟨K,b,p,?_⟩
    intro k _ _ _ _ _ _ _ char size F hom full H A E S R flag width one _
    exact old k char size F hom full H A E S R flag width one (by have := min_le_right R N;omega)
  have small : N≤9 := by omega
  rcases (show N=6 ∨ N=7 ∨ N=8 ∨ N=9 by omega) with rfl|rfl|rfl|rfl
  · obtain ⟨K,b,p,row⟩ := quadricOneBinary_originalRows_of_physicalBudget ratio trace betti projection 6 12
      (by decide) (by decide) (by decide) (6) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨K,b,p,?_⟩
    intro k _ _ _ _ _ _ _ char size F hom full H A E S R flag width one numeric
    apply row k char size F hom full H A E S R flag width one
    have h : min R 6≤4 := by omega
    have lim : ((min R 6:ℕ):ℝ)≤4 := by exact_mod_cast h
    linarith
  · obtain ⟨K,b,p,row⟩ := quadricOneBinary_originalRows_of_physicalBudget ratio trace betti projection 7 14
      (by decide) (by decide) (by decide) (7) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨K,b,p,?_⟩
    intro k _ _ _ _ _ _ _ char size F hom full H A E S R flag width one numeric
    apply row k char size F hom full H A E S R flag width one
    have h : min R 7≤6 := by omega
    have lim : ((min R 7:ℕ):ℝ)≤6 := by exact_mod_cast h
    linarith
  · obtain ⟨K,b,p,row⟩ := quadricOneBinary_originalRows_of_physicalBudget ratio trace betti projection 8 15
      (by decide) (by decide) (by decide) (15/2) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨K,b,p,?_⟩
    intro k _ _ _ _ _ _ _ char size F hom full H A E S R flag width one numeric
    apply row k char size F hom full H A E S R flag width one
    have h : min R 8≤7 := by omega
    have lim : ((min R 8:ℕ):ℝ)≤7 := by exact_mod_cast h
    linarith
  · obtain ⟨K,b,p,row⟩ := quadricOneBinary_originalRows_of_physicalBudget ratio trace betti projection 9 17
      (by decide) (by decide) (by decide) (17/2) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨K,b,p,?_⟩
    intro k _ _ _ _ _ _ _ char size F hom full H A E S R flag width one numeric
    apply row k char size F hom full H A E S R flag width one
    have h : min R 9≤9 := by omega
    have lim : ((min R 9:ℕ):ℝ)≤9 := by exact_mod_cast h
    linarith

end DimensionGrowth
