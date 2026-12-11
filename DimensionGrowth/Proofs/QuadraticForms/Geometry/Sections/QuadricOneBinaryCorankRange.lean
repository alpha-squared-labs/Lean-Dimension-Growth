/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricOneBinaryRankRange
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricOneBinaryTangentBudget

/-! Numerical specialization of the original single-output estimates in
dimensions ten through thirteen, together with the direct higher-dimensional
bound. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem quadricOneBinary_allButCorankOne_originalRows {H₀ : EtaleData} (ratio : Claim.cubicRatio H₀)
    (trace : Claim.traceAndWeights H₀) (betti : Claim.uniformBetti H₀) (projection : Claim.projectScalarStrata)
    (weil : Claim.smoothLeadingFormSum)
    (N : ℕ) (wide : 6≤N) :
    ∃ (K : ℝ) (b p₀ : ℕ),∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)]
      [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)],p₀<ringChar k → 3<Fintype.card k →
      ∀ (F : Poly k (N+4)),F.IsHomogeneous 3 → effective F=(N+4) → ∀ (H : Submodule k (Vec k (N+4)))
      (A E S : Submodule (Alg k) (Vec (Alg k) (N+4))) (R : ℕ),normalFlag (geometric F) A S (baseSpace H) R →
      finrank (Alg k) S+3=(N+4) → oneBinaryOutput (geometric F) E S (baseSpace H) → (7≤N ∨ R≤4 ∨ 8≤R) →
      ∀ ψ : AddChar k ℂ,ψ≠1 → fitsFifth (fun z : Vec k ((N+4)+(N+4)) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid (quadricEndpointOpen (geometric F) A (baseSpace H) R) x}
            (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) K b := by
  by_cases large : 9≤N
  · obtain ⟨K,b,p,row⟩ := quadricOneBinary_rankRange_originalRows ratio trace betti projection N wide
    refine ⟨K,b,p,?_⟩
    intro k _ _ _ _ _ _ _ char size F hom full H A E S R flag width one _
    exact row k char size F hom full H A E S R flag width one (Or.inl large)
  rcases (show N=6 ∨ N=7 ∨ N=8 by omega) with rfl|rfl|rfl
  · obtain ⟨K,b,p,row⟩ := quadricOneBinary_originalRows_of_tangentBudget ratio trace betti projection weil 6 12
      (by decide) (by decide) (by decide) 6 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨K,b,p,?_⟩
    intro k _ _ _ _ _ _ _ char size F hom full H A E S R flag width one numeric
    apply row k char size F hom full H A E S R flag width one
    intro r hr hi
    by_cases eq : r=6
    · exact Or.inl ⟨eq,by norm_num⟩
    · right
      have rsmall : r≤4 := by omega
      have limit : (r:ℝ)≤4 := by exact_mod_cast rsmall
      linarith
  · obtain ⟨K,b,p,row⟩ := quadricOneBinary_originalRows_of_tangentBudget ratio trace betti projection weil 7 14
      (by decide) (by decide) (by decide) 7 (by norm_num) (by norm_num) (by norm_num)
    refine ⟨K,b,p,?_⟩
    intro k _ _ _ _ _ _ _ char size F hom full H A E S R flag width one numeric
    apply row k char size F hom full H A E S R flag width one
    intro r hr hi
    by_cases eq : r=7
    · exact Or.inl ⟨eq,by norm_num⟩
    · right
      have rsmall : r≤6 := by omega
      have limit : (r:ℝ)≤6 := by exact_mod_cast rsmall
      linarith
  · obtain ⟨K,b,p,row⟩ := quadricOneBinary_originalRows_of_tangentBudget ratio trace betti projection weil 8 15
      (by decide) (by decide) (by decide) (15/2) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨K,b,p,?_⟩
    intro k _ _ _ _ _ _ _ char size F hom full H A E S R flag width one numeric
    apply row k char size F hom full H A E S R flag width one
    intro r hr hi
    by_cases eq : r=8
    · exact Or.inl ⟨eq,by norm_num⟩
    · right
      have rsmall : r≤7 := by omega
      have limit : (r:ℝ)≤7 := by exact_mod_cast rsmall
      linarith

end DimensionGrowth
