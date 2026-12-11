/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.FlagFieldsOfDefinition
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-! The rank of a bilinear restriction at a ground-field point is
unchanged by extension to the algebraic closure. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

theorem frameEmbedding_overField {K L : Type} [Field K] [Field L] [Algebra K L] {n r : ℕ} {U : Submodule K (Vec K n)}
    (b : Basis (Fin r) K U) :
    let A := (frameEmbedding b).toMatrix'.map (algebraMap K L)
    Function.Injective A.mulVecLin ∧ LinearMap.range A.mulVecLin = planeFieldExtension L U := by
  let ι := algebraMap K L
  let T := frameEmbedding b
  let z (i : Fin r) := (b i : Vec K n)
  let A := T.toMatrix'.map ι
  have cols : A.col = ((Matrix.of z).map ι).row := by
    funext i j
    change ι (T (Pi.single i 1) j) = ι ((b i : Vec K n) j)
    simp [T, frameEmbedding]
  have hi : LinearIndependent K z := b.linearIndependent.map' U.subtype U.ker_subtype
  have extended : LinearIndependent L A.col := cols ▸ (linearIndependent_algebraMap_comp_iff (S := L) (v := z)).mpr hi
  have range : LinearMap.range A.mulVecLin = planeFieldExtension L U := by
    rw [Matrix.range_mulVecLin, cols, ← planeFieldExtension_frame, subspaceBasis_span b]
  exact ⟨Matrix.mulVec_injective_iff.mpr extended,range⟩

/-- The restricted radical has the same dimension on both sides of
scalar extension, including degenerate matrices and zero-dimensional spaces. -/
theorem restrictedMatrixRadical_finrank_overField {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (Q : Mat K n) (E : Submodule K (Vec K n)) :
    finrank K (restrictedMatrixRadical Q E) =
      finrank L (restrictedMatrixRadical (Q.map (algebraMap K L)) (planeFieldExtension L E)) := by
  let b := finBasis K E
  let B := (frameEmbedding b).toMatrix'
  let ι := algebraMap K L
  have range : B.mulVecLin.range = E := by
    simp [B,frameEmbedding,LinearMap.range_comp_of_range_eq_top _ b.equivFun.symm.range]
  have original := flagFrame_gramRank B Q (by simpa [B] using frameEmbedding_injective b)
  obtain ⟨inj,extended⟩ := frameEmbedding_overField (L:=L) b
  have geometric := flagFrame_gramRank (B.map ι) (Q.map ι) inj
  let G := Bᵀ * Q * B
  have same : (G.map ι).rank=G.rank := by
    apply eq_of_forall_le_iff
    intro r
    rw [flagFrame_rank_iff_minor,flagFrame_rank_iff_minor]
    have minor (a c : Fin r ↪ Fin (finrank K E)) :
        ((G.map ι).submatrix a c).det=ι (G.submatrix a c).det := (ι.map_det _).symm
    simp only [minor,map_ne_zero]
  rw [range] at original
  rw [extended,← Matrix.transpose_map,← Matrix.map_mul,← Matrix.map_mul,same] at geometric
  exact Nat.add_right_cancel (original.trans geometric.symm)

theorem restrictedMatrixRadical_finrank_baseChange {K : Type} [Field K] {n : ℕ}
    (Q : Mat K n) (E : Submodule K (Vec K n)) :
    finrank K (restrictedMatrixRadical Q E) =
      finrank (Alg K) (restrictedMatrixRadical (Q.map (algebraMap K (Alg K))) (baseSpace E)) :=
  restrictedMatrixRadical_finrank_overField (L:=Alg K) Q E

/-- The rank of the restriction of the Hessian to a ground-field
subspace is the geometric restricted rank at the same point. -/
theorem restrictedHessianRank_overField {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}
    (F : Poly K n) (p : Vec K n) (E : Submodule K (Vec K n)) :
    finrank K E - finrank K (restrictedMatrixRadical (hessian F p) E) =
      finrank L (planeFieldExtension L E) - finrank L (restrictedMatrixRadical
        (hessian (map (algebraMap K L) F) (extendVec (algebraMap K L) p)) (planeFieldExtension L E)) := by
  let ι := algebraMap K L
  have matrix : hessian (map (algebraMap K L) F) (extendVec ι p) = (hessian F p).map ι :=
    Matrix.ext (hessianSamples_map ι F p)
  rw [matrix,planeFieldExtension_finrank,restrictedMatrixRadical_finrank_overField (L:=L)]

theorem restrictedHessianRank_baseChange {K : Type} [Field K] {n : ℕ}
    (F : Poly K n) (p : Vec K n) (E : Submodule K (Vec K n)) :
    finrank K E - finrank K (restrictedMatrixRadical (hessian F p) E) =
      finrank (Alg K) (baseSpace E) - finrank (Alg K) (restrictedMatrixRadical
        (hessian (geometric F) (extendVec (algebraMap K (Alg K)) p)) (baseSpace E)) :=
  restrictedHessianRank_overField (L:=Alg K) F p E

end DimensionGrowth
