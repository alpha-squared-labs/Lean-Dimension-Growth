/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineFlagIntrinsicTwoOutputs
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootCubicSection
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces

/-! At a common-root pencil the transverse cubic separates the marked
span whenever it is nonzero on the intermediate hyperplane. Otherwise
the finite-field descent problem is confined to its identically zero
restriction. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem nineDescendedTwoOutputFlag_of_sharedRootCube {k : Type} [Field k] [IsGalois k (Alg k)]
    [NeZero (2:k)] [NeZero (2:Alg k)] [NeZero (3:Alg k)] {F : Poly k 9}
    (hom : F.IsHomogeneous 3) {A E S T : Submodule (Alg k) (Vec (Alg k) 9)}
    {H : Submodule k (Vec k 9)} (flag : normalFlag (geometric F) A S (baseSpace H) 6)
    (width : finrank (Alg k) S+3=9) (output : sharedRootTensorFlag (geometric F) E S T (baseSpace H))
    (live : ∃ x∈T,eval x (geometric F)≠0) : nineDescendedTwoOutputFlag F H S 6 := by
  let G := geometric F
  have gh : (geometric F).IsHomogeneous 3 := hom.map _
  have span := sharedRootCube_intrinsicSpan_of_odd gh flag output live
  apply nineDescendedTwoOutputFlag_of_intrinsic hom flag span
  have inside : sectionVertexSpace G (baseSpace H)≤S := fun x hx ↦ (Set.ext_iff.mp span x).mpr
    ⟨hx.1,fun w hw ↦ sectionVertex_tangentVanishing_of_odd gh hx hw⟩
  have size := sharedRootTensor_kernelRank output
  obtain ⟨_,_,_,_,L,u,onto,_,_,_,ker,tensor⟩ := output
  have inE : sectionVertexSpace G (baseSpace H)≤E := by
    intro s hs
    let s' : S := ⟨s,inside hs⟩
    apply (ker s').mp
    let M := binarySymmetricEntries (sharedRootMatrix *ᵥ u s')
    have null (x y : Vec (Alg k) 2) : x ⬝ᵥ M *ᵥ y=0 := by
      obtain ⟨a,rfl⟩ := onto x
      obtain ⟨b,rfl⟩ := onto y
      rw [show (L a ⬝ᵥ M *ᵥ L b)=_ from (tensor s' a b).symm,cubicHessian_mul_swap gh s'.val b.val,hessian_doublePolar]
      exact polar_vanishes_on_subspace (F:=polar G s) (U:=baseSpace H) hs.2 a.property b.val b.property
    have entry (i j : Fin 2) : M i j=0 := by
      simpa [mulVec_single_one,Matrix.col_apply] using null (Pi.single i 1) (Pi.single j 1)
    funext i
    fin_cases i
    · simpa [M,binarySymmetricEntries,sharedRootMatrix,mulVec,dotProduct,Fin.sum_univ_two] using entry 0 1
    · simpa [M,binarySymmetricEntries,sharedRootMatrix,mulVec,dotProduct,Fin.sum_univ_two] using entry 1 1
  exact (Submodule.finrank_mono inE).trans (by omega)

end DimensionGrowth
