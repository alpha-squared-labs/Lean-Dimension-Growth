/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricScalarSweepAssembly
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricTernaryRemainingRows

/-! Descended the quadric-span count in effective rank at least ten flags after the sweep through
the radical levels. Thirteen or more effective coordinates suffice for every transverse rank. -/

@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def quadricSweepDescendedRange (N R : ℕ) : Prop :=
  quadricTernaryRange N R ∨ quadricSweepRange N R ∨ 10≤N ∧ 3≤R

theorem quadricSweepDescended_originalRows (gauss : Claim.quadraticAndScalarSums) (N : ℕ) (large : 7≤N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      3<Fintype.card k → ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (H U : Submodule k (Vec k (N+3))) (A : Submodule (Alg k) (Vec (Alg k) (N+3))) (R : ℕ),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) R → finrank k U=N →
      (∃ d∈baseSpace U, ∃ x∈baseSpace H, eval x (polar (geometric F) d)≠0) → quadricSweepDescendedRange N R →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | x∉H} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) 48 b := by
  classical
  obtain ⟨a,new⟩ := quadricSweep_original_fitsFifth gauss N large
  obtain ⟨b,lift⟩ := quadricBlockRows_to_descended N a 48 (by norm_num) (quadricSweepRange N) new
  obtain ⟨d,old⟩ := quadricTernaryRange_originalRows gauss N large
  refine ⟨max d b,?_⟩
  intro k _ _ _ _ _ size F hom full H U A R flag width pos range ψ nt
  by_cases known : quadricTernaryRange N R
  · exact ((old k size F hom full H U A R flag width pos known ψ nt).enlarge
      (le_max_left ..)).monoConstant (by norm_num)
  apply (lift k size F hom full H U A R flag width pos ?_ ψ nt).enlarge (le_max_right ..)
  intro nullity
  unfold quadricSweepDescendedRange quadricSweepRange quadricTernaryRange at *
  omega

end DimensionGrowth
