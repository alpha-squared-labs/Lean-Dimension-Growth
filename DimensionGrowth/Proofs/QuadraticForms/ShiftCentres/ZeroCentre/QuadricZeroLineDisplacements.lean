/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFreeSupport
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.FlagFieldsOfDefinition
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! The displacement locus when two scalars attain the full row. The
common binary root drops the dimension of the output space to two,
including at N=7 where this one condition is needed. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem quadricZeroLine_freeDisplacements {k : Type} [Field k] [NeZero (2:k)] {N : ℕ}
    (M : Mat k N) (sym : M.IsSymm) (B : Fin N → Poly k 3) (hom : ∀ i, (B i).IsHomogeneous 2)
    (essential : quadricZeroCentreTangentEssential M B) (g : Vec k 2) (ng : g ≠ 0)
    (root : ∀ i, eval g (quadricZeroCentreRestriction B i)=0) :
    ∃ H : Set (Vec (Alg k) (N+3)), complexity H ((N+3)+((N+3)+1)+1) ∧ affineDim H ≤ 5 ∧
      ∀ d p, p 0 ≠ 0 → quadricZeroCentreShift M B d p=0 → geomGrid H (Fin.append d p) := by
  let Q := quadricZeroCentreRestriction B
  have quad (i) : (Q i).IsHomogeneous 2 := homogeneous_linearPullback _ (hom i)
  let J := (binaryMomentRows Q).mulVecLin
  let W := LinearMap.range J
  have inside (z : Vec k 2) : (fun i ↦ eval z (Q i)) ∈ W := ⟨binaryMomentValue z,
    funext fun i ↦ (binaryMomentRows_eval Q quad z i).symm⟩
  have kernel : binaryMomentValue g ∈ J.ker := funext fun i ↦ (binaryMomentRows_eval Q quad g i).symm.trans (root i)
  have nz : binaryMomentValue g ≠ 0 := by
    intro eq
    have a : (g 0)^2=0 := congrFun eq 0
    have b : (g 1)^2=0 := congrFun eq 2
    exact ng (funext fun i ↦ by fin_cases i <;> first | exact sq_eq_zero_iff.mp a | exact sq_eq_zero_iff.mp b)
  have positive := (finrank_pos_iff_exists_ne_zero (R:=k) (M:=J.ker)).mpr
    ⟨⟨_,kernel⟩,fun eq ↦ nz (congrArg Subtype.val eq)⟩
  have dims := J.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at dims
  have cap : finrank k W ≤ 2 := by dsimp [W]; omega
  obtain ⟨A,onto,cut⟩ := quadricZeroCentre_displacement_quotient M sym B hom essential W inside
  let H := planeFieldExtension (Alg k) A.ker
  refine ⟨(H : Set _),quadricZeroCentre_linearSpace_complexity H,?_,?_⟩
  · rw [subspace_affineDim,show finrank (Alg k) H=finrank k A.ker from planeFieldExtension_finrank A.ker]
    have rank := A.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun] at rank
    have q := W.finrank_quotient_add_finrank
    rw [finrank_fin_fun] at q
    change finrank k ((Fin N → k) ⧸ W)+finrank k A.ker=N+3 at rank
    have small : finrank k A.ker ≤ finrank k W+3 := by omega
    exact_mod_cast small.trans (Nat.add_le_add_right cap 3)
  · intro d p hp z
    change Fin.append d p ∈ planeFieldPoints k (planeFieldExtension (Alg k) A.ker)
    rw [planeFieldPoints_extension,LinearMap.mem_ker,cut d p hp,z]
    exact W.zero_mem

end DimensionGrowth
