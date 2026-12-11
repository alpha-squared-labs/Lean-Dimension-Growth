/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroLineDegenerateRow
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Canonical two-endpoint zero-centre estimates for at least two
independent binary outputs, including every common-direction type. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

theorem fitsFifth.enlarge {k : Type} [Field k] [Fintype k] {n b d : ℕ}
    {G : Vec k (n+n) → ℂ} {C : ℝ} (h : fitsFifth G C b) (le : b ≤ d) : fitsFifth G C d := by
  obtain ⟨A,len,budget,S,cs,cover⟩ := h
  exact ⟨A,len.trans le,budget,S,fun a ha ↦ ⟨(cs a ha).1.enlarge le,(cs a ha).2⟩,cover⟩

/-- The original zero-output sum on the two open endpoints, uniformly in
the ground field, the polynomial, and the type of the common binary root. -/
theorem quadricZeroOutput_original_rankTwo_fitsFifth (N : ℕ) (large : 7 ≤ N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3 < Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k), (∀ d p, eval (Fin.append d p) F=quadricZeroCentreModel M B C d p) →
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → fitsFifth (quadricZeroOutputScalarPiece F M B ψ) 3 b := by
  classical
  obtain ⟨a,nonzero⟩ := quadricZeroOutput_original_fitsFifth N large
  obtain ⟨b,zero⟩ := quadricZeroLine_degenerate_original_fitsFifth N large
  refine ⟨max a b,?_⟩
  intro k _ _ _ q F cubic full M sym B hom rank C model ψ nontriv
  by_cases good : quadricZeroOutputCubicNonzero F B
  · exact (nonzero k q F cubic full M sym B hom rank good C model ψ nontriv).enlarge (le_max_left ..)
  · simp only [quadricZeroOutputCubicNonzero,not_forall,not_not] at good
    obtain ⟨g,ng,root,van⟩ := good
    exact (zero k q F cubic full M sym B hom rank g ng root van C model ψ nontriv).enlarge (le_max_right ..)

open scoped Classical in
/-- All outputs and both original scalars on the canonical open endpoints
of the split zero centre, for every effective model with binary rank ≥ 2. -/
theorem quadricZeroCentre_original_rankTwo_allOutputs_fitsFifth (N : ℕ) (large : 7 ≤ N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3 < Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k), (∀ d p, eval (Fin.append d p) F=quadricZeroCentreModel M B C d p) →
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 →
      fitsFifth (fun x : Vec k ((N+3)+(N+3)) ↦
        let h : Vec k (N+3) := front x
        let w : Vec k (N+3) := back x
        let p : Vec k 3 := back h
        if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun _ ↦ True) {t : Vec k 3 | t 0 ≠ 0}
          ψ (front h) (front w) p (back w)) 7 b := by
  obtain ⟨b,zero⟩ := quadricZeroOutput_original_rankTwo_fitsFifth N large
  obtain ⟨c,merge⟩ := quadricZeroCentre_original_allOutputs_of_zeroOutput N large
  refine ⟨b+c,?_⟩
  intro k _ _ _ q F cubic full M sym B hom rank C model ψ nontriv
  exact merge k q F cubic full M sym B hom rank C model ψ nontriv b
    (zero k q F cubic full M sym B hom rank C model ψ nontriv)

end DimensionGrowth
