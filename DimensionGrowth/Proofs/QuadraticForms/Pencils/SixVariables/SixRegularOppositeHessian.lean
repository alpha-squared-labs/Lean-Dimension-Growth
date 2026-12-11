/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilDisplacementHessianBlocks

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.SixRegular
variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] {n : ℕ}

/-- The normal part of an arbitrary displacement selects a Hessian block
of rank exactly the pencil member rank. At rank at most two a tangential
displacement belongs to the radical of a nonzero pencil direction. -/
theorem hessian_displacement (P : Pencil k 6) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k 6 × Vec k 2)) (onto : Function.Surjective R)
    (model : ∀ z,eval z F=quad (P.matrix (R z).2) (R z).1+dot (fun i ↦ eval (R z).2 (P.b i)) (R z).1+eval (R z).2 P.C)
    (minimum : P.minRank 3) (h : Vec k n) :
    (P.matrix (R h).2).rank≤(hessian F h).rank ∧
    ((hessian F h).rank≤2 → (R h).2=0 ∧ ∃ q : Vec k 2,q≠0 ∧ P.matrix q *ᵥ (R h).1=0) := by
  obtain ⟨block,low,_⟩ := P.displacementHessianBlocks hom R onto model minimum h
  exact ⟨block,low⟩

end DimensionGrowth.SixRegular
