/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceSectionCriteria
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-! The restricted polynomial in the short arithmetic frame satisfies
the geometric good-surface criteria over the algebraic closure. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem linearPullback_baseChange {k E : Type} [Field k] [Field E] {m n : ℕ}
    (ι : k →+* E) (L : Vec k m →ₗ[k] Vec k n) (F : Poly k n) :
    MvPolynomial.map ι (linearPullback L F) =
      linearPullback (L.toMatrix'.map ι).mulVecLin (MvPolynomial.map ι F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [linearPullback]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F i hF =>
    simp only [map_mul, MvPolynomial.map_X, hF]
    congr 1
    simp [linearPullback, linForm]

theorem frameEmbedding_baseChange {K : Type} [Field K] {n r : ℕ} {U : Submodule K (Vec K n)}
    (b : Basis (Fin r) K U) :
    let A := (frameEmbedding b).toMatrix'.map (algebraMap K (Alg K))
    Function.Injective A.mulVecLin ∧ LinearMap.range A.mulVecLin = baseSpace U := by
  let ι := algebraMap K (Alg K)
  let L := frameEmbedding b
  let z (i : Fin r) := (b i : Vec K n)
  let A := L.toMatrix'.map ι
  have cols : A.col = ((Matrix.of z).map ι).row := by
    funext i j
    change ι (L (Pi.single i 1) j) = ι ((b i : Vec K n) j)
    simp [L, frameEmbedding]
  have hi : LinearIndependent K z := b.linearIndependent.map' U.subtype U.ker_subtype
  have extended : LinearIndependent (Alg K) A.col := cols ▸ (linearIndependent_algebraMap_comp_iff (S := Alg K) (v := z)).mpr hi
  have range : LinearMap.range A.mulVecLin = baseSpace U := by
    rw [Matrix.range_mulVecLin, cols, ← baseSpace_span_frame, subspaceBasis_span b]
  exact ⟨Matrix.mulVec_injective_iff.mpr extended,range⟩

theorem goodSurface_in_frame {K : Type} [Field K] {n : ℕ} {U : Submodule K (Vec K n)}
    (b : Basis (Fin 4) K U) {F : Poly K n} (hom : F.IsHomogeneous 3)
    (good : ¬badSurfaceSection (geometric F) (baseSpace U)) :
    let G := linearPullback (frameEmbedding b) F
    geoForm 3 G ∧ dimAtMost (singularCone (geometric G)) 1 ∧ effective G = 4 := by
  let ι := algebraMap K (Alg K)
  let L := frameEmbedding b
  let A := L.toMatrix'.map ι
  obtain ⟨inj,range⟩ := frameEmbedding_baseChange b
  let G := linearPullback L F
  have geo : geometric G = linearPullback A.mulVecLin (geometric F) := linearPullback_baseChange ι L F
  have criteria : Irreducible (geometric G) ∧ dimAtMost (singularCone (geometric G)) 1 ∧ effective (geometric G) = 4 := by
    by_contra h
    exact good ⟨A.mulVecLin, inj, congrArg SetLike.coe range, geo ▸ h⟩
  exact ⟨⟨homogeneous_linearPullback L hom, criteria.1⟩, criteria.2.1,
    (effective_baseChange (E := Alg K) G).symm.trans criteria.2.2⟩

end DimensionGrowth
