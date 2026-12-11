/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootTensorFlag
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces

/-! On the marked span the section vertex lies in the kernel of both
independent shared-root pencil outputs. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem sharedRootTensor_vertexOnSpan {L : Type} [Field L] [Infinite L]
    {n : ℕ} {G : Poly L n} (hom : G.IsHomogeneous 3) {D S T H : Submodule L (Vec L n)}
    (tensor : sharedRootTensorFlag G D S T H) : S ⊓ sectionVertexSpace G H≤D := by
  obtain ⟨_,_,_,_,N,u,onto,_,_,_,ker,pair⟩ := tensor
  intro s hs
  let w : S := ⟨s,hs.1⟩
  apply (ker w).mp
  let M := binarySymmetricEntries (sharedRootMatrix *ᵥ u w)
  have zero (x y : Vec L 2) : x ⬝ᵥ M *ᵥ y=0 := by
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,rfl⟩ := onto y
    rw [show (N a ⬝ᵥ M *ᵥ N b)=_ from (pair w a b).symm,cubicHessian_mul_swap hom w.val b.val,hessian_doublePolar]
    exact polar_vanishes_on_subspace (F:=polar G s) (U:=H) hs.2.2 a.property b.val b.property
  have entry (i j : Fin 2) : M i j=0 := by
    simpa [mulVec_single_one,Matrix.col_apply] using zero (Pi.single i 1) (Pi.single j 1)
  funext i
  fin_cases i
  · simpa [M,binarySymmetricEntries,sharedRootMatrix,mulVec,dotProduct,Fin.sum_univ_two] using entry 0 1
  · simpa [M,binarySymmetricEntries,sharedRootMatrix,mulVec,dotProduct,Fin.sum_univ_two] using entry 1 1

end DimensionGrowth
