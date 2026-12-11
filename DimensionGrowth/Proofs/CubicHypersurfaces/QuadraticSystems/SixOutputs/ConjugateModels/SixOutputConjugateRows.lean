/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputConjugateWittRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputConjugateOriginalRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputHyperbolicRows

/-! Complete nonopposite rows for the marked ternary system with a binary
quadratic block of either Witt class over the actual residue field. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.SixOutputConjugate

/-- The original finite-field transform has a square-root saving outside a
bounded geometric set of codimension eight, for every value of the residual
cube coefficient and every nonsingular symmetric binary form in a frame
with nonzero diagonal coefficients. -/
theorem high_row : ∃ (B : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k]
    (M : SixPolarBinaryModel k) (c : k), (∀ x,M.ternary.mapValue x=ternarySquareCentreMap x) →
    (∀ x,M.factor x=x 0) → (∀ i,M.mixed i=0) → (∀ x,eval x M.ternary.residual=c*(x 2)^3) →
    (∀ i,M.matrix i i≠0) → 3<ringChar k → ∀ ψ : AddChar k ℂ,ψ≠1 →
    ∃ S : Set (Vec (Alg k) 20),complexity S B ∧ codimAtLeast S 8 ∧ ∀ p l v d h w,
      ¬geomGrid S (pack p l v d h w) → ‖trace M ψ p l v d h w‖≤C*residueSize k^6*Real.sqrt (residueSize k) := by
  obtain ⟨b,C,pos,split⟩ := hyperbolic_high_row
  obtain ⟨B,D,dp,transfer⟩ := high_row_transfer b
  refine ⟨B,D+C,add_pos dp pos,?_⟩
  intro k _ _ M c output factor mixed residual diag high ψ nt
  obtain ⟨S,cx,dim,bound⟩ := split k M c output factor mixed residual high ψ nt
  obtain ⟨T,ct,dt,compare⟩ := transfer k M mixed diag S cx dim
  exact ⟨T,ct,dt,compare ψ nt (by omega) C pos.le bound⟩

/-- The four rows are (5,0), (6,2), (13/2,5) and (7,8) in the twenty
original coordinates, with constants independent of the equation, all
coordinate changes, and the finite field of characteristic greater than three. -/
theorem model_rows (b : ℕ) : ∃ (B : ℕ) (C : ℝ),0<C ∧
    ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k 10 6 4) (indep : LinearIndependent (Alg k) E.H),
      (endpointNormalForms E indep).genericallyFinite → 3<ringChar k → complexity E.openSet b →
      (∀ x∈E.normalOpen,(fun i ↦ eval x (E.H i))≠0) → ∀ (M : SixPolarBinaryModel k)
      (e : Vec k 10 ≃ₗ[k] (Vec k 5 × Vec k (2+3))) (c : k),
      (∀ a w x,eval (e.symm (a,Fin.append w x)) E.F=dot a (M.ternary.mapValue x)+M.tailValue w x) →
      (∀ y,geomGrid E.openSet y ↔ M.ternary.mapValue (back (m:=2) (e y).2)≠0) →
      (∀ x,M.ternary.mapValue x=ternarySquareCentreMap x) → (∀ x,M.factor x=x 0) →
      (∀ i,M.mixed i=0) → (∀ x,eval x M.ternary.residual=c*(x 2)^3) → (∀ i,M.matrix i i≠0) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → rows (fun z : Vec k 20 ↦ scalarPiece ψ E.F {x | geomGrid E.openSet x}
        (fun _ _ b r ↦ b*r*(b+r)≠0) (front (m:=10) (n:=10) z) (back (m:=10) (n:=10) z)) table B C := by
  obtain ⟨n,H,_,high⟩ := high_row
  obtain ⟨B,C,pos,all⟩ := original_rows_of_high b n H
  refine ⟨B,C,pos,?_⟩
  intro k _ _ E indep gen char mask nonzero M e c form visible outputs factor mixed residual diag ψ nt
  exact scalar_rows_of_high E ψ (all k E indep gen (by omega) mask nonzero M e form visible ψ nt
    (high k M c outputs factor mixed residual diag char ψ nt))

end DimensionGrowth.SixOutputConjugate
