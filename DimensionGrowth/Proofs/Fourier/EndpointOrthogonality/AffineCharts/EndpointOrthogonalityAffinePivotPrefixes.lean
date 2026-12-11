/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffinePivotStrata

/-! Prefixes of the ordered list of slopes agree with the defining equations
of the first-unit charts, even when different slopes happen to be equal. -/
@[expose] public section
namespace DimensionGrowth.EndpointOrthogonality
variable {A : Type} {f : ℕ} (v : Fin f → A)

/-- The pivot's position is determined by its prefix length. Repetition of
polynomials or of the opens that they define causes no ambiguity. -/
theorem ofFn_pivotPrefix (before : List A) (p : A) (after : List A)
    (eq : List.ofFn v = before ++ p :: after) :
    ∃ i : Fin f, v i = p ∧ before = List.ofFn (fun b : Fin i.val ↦ v ⟨b.val,b.isLt.trans i.isLt⟩) := by
  have len := congrArg List.length eq
  simp only [List.length_ofFn,List.length_append,List.length_cons] at len
  let i : Fin f := ⟨before.length,by omega⟩
  have lookup (b : Fin f) : (before ++ p :: after)[b.val]'(by simp only [List.length_append,List.length_cons]; omega) = v b := by
    simp [←eq]
  refine ⟨i,?_,?_⟩
  · simpa [i,List.getElem_append_right] using (lookup i).symm
  · apply List.ext_getElem
    · simp [i]
    · intro n hb he
      let b : Fin f := ⟨n,by omega⟩
      have hn := lookup b
      rw [List.getElem_append_left (show b.val < before.length from hb)] at hn
      simpa [b] using hn

end DimensionGrowth.EndpointOrthogonality
