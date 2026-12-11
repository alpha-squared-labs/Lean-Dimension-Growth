/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroOutputOriginal
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension

/-! Adding the zero-output and nonzero-output terms on their original
parameter grid gives a single fifth-scale table for the full zero centre. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

private theorem zeroCentre_codim_union {K : Type} [Field K] {n j : ℕ} {S T : Set (Vec K n)}
    (s : codimAtLeast S j) (t : codimAtLeast T j) : codimAtLeast (S ∪ T) j := codimAtLeast_union s t

/-- Add fifth-scale tables using the larger exponent at each rational point. -/
theorem fitsFifth_add {k : Type} [Field k] [Fintype k] {n b d : ℕ}
    {G H : Vec k (n+n) → ℂ} {C D : ℝ} (c : 0 ≤ C) (e : 0 ≤ D)
    (first : fitsFifth G C b) (second : fitsFifth H D d) :
    fitsFifth (fun x ↦ G x+H x) (C+D) (b+d) := by
  obtain ⟨A,lenA,budA,one⟩ := first
  obtain ⟨B,lenB,budB,two⟩ := second
  exact ⟨A++B,by simpa using Nat.add_le_add lenA lenB,fun a mem ↦
    (List.mem_append.mp mem).elim (budA a) (budB a),rows_add c e one two⟩

open scoped Classical in
/-- Combine any zero-output certificate of constant three with the
original nonzero-output estimate, using the same two open endpoints. -/
theorem quadricZeroCentre_original_allOutputs_of_zeroOutput (N : ℕ) (large : 7 ≤ N) :
    ∃ c, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3 < Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k), (∀ d p, eval (Fin.append d p) F=quadricZeroCentreModel M B C d p) →
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ b, fitsFifth (quadricZeroOutputScalarPiece F M B ψ) 3 b →
      fitsFifth (fun x : Vec k ((N+3)+(N+3)) ↦
        let h : Vec k (N+3) := front x
        let w : Vec k (N+3) := back x
        let p : Vec k 3 := back h
        if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun _ ↦ True) {t : Vec k 3 | t 0 ≠ 0}
          ψ (front h) (front w) p (back w)) 7 (b+c) := by
  classical
  obtain ⟨c,bound1⟩ := quadricZeroCentre_original_nonzero_fitsFifth N large
  refine ⟨c,?_⟩
  intro k _ _ _ card F cubic full M sym B hom rank C model ψ nontriv b zeroOutput
  let O := {t : Vec k 3 | t 0 ≠ 0}
  have add := fitsFifth_add (by norm_num : (0:ℝ)≤3) (by norm_num : (0:ℝ)≤4)
    zeroOutput
    (bound1 k card F cubic full M sym B hom rank C model O ψ nontriv)
  norm_num at add
  refine (congrArg (fun G : Vec k ((N+3)+(N+3)) → ℂ ↦ fitsFifth G 7 (b+c)) ?_).mpr add
  funext x
  let h : Vec k (N+3) := front x
  let w : Vec k (N+3) := back x
  let p : Vec k 3 := back h
  let d : Vec k N := front h
  let v : Vec k N := front w
  let l : Vec k 3 := back w
  let R (u : k) := v+u • quadricZeroCentreShift M B d p
  change (if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun _ ↦ True) O ψ d v p l) =
    (if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun u ↦ R u=0) O ψ d v p l) +
    (if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun u ↦ R u≠0) O ψ d v p l)
  by_cases zero : p 0=0
  · simp [zero]
  simp only [ite_eq_right zero]
  rw [quadricZeroCentre_scalarPiece_reindexOn F M B C model,quadricZeroCentre_scalarPiece_reindexOn F M B C model,
    quadricZeroCentre_scalarPiece_reindexOn F M B C model]
  simp only [Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases n0 : u=0 <;> by_cases hit : R u=0 <;> simp [n0,hit]

open scoped Classical in
/-- The whole original two-scalar zero-centre contribution when the cubic
is nonzero on every rational common binary direction. -/
theorem quadricZeroCentre_original_allOutputs_fitsFifth (N : ℕ) (large : 7 ≤ N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3 < Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → ∀ (B : Fin N → Poly k 3), (∀ i, (B i).IsHomogeneous 2) →
      2 ≤ finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      quadricZeroOutputCubicNonzero F B →
      ∀ (C : Vec k 3 → k), (∀ d p, eval (Fin.append d p) F=quadricZeroCentreModel M B C d p) →
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 →
      fitsFifth (fun x : Vec k ((N+3)+(N+3)) ↦
        let h : Vec k (N+3) := front x
        let w : Vec k (N+3) := back x
        let p : Vec k 3 := back h
        if p 0=0 then 0 else quadricZeroCentreScalarPieceOn F (fun _ ↦ True) {t : Vec k 3 | t 0 ≠ 0}
          ψ (front h) (front w) p (back w)) 7 b := by
  obtain ⟨b,zero⟩ := quadricZeroOutput_original_fitsFifth N large
  obtain ⟨c,merge⟩ := quadricZeroCentre_original_allOutputs_of_zeroOutput N large
  refine ⟨b+c,?_⟩
  intro k _ _ _ q F cubic full M sym B hom rank good C model ψ nontriv
  exact merge k q F cubic full M sym B hom rank C model ψ nontriv b
    (zero k q F cubic full M sym B hom rank good C model ψ nontriv)

end DimensionGrowth
