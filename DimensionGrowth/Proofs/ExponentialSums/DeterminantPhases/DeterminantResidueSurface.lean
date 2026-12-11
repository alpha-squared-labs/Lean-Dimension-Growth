/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantSmoothSection
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarResidueGraphRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarResidueGraphRows
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothCubicGoodReductions

/-! A bounded integral shear realizing a smooth four-variable block at
the prescribed residue prime of the determinant or its trace section. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

/-- The bound on all entries and the lower characteristic threshold
precede the residue field and the cubic. -/
theorem detHigh_residueGraph (s : ℕ) :
    ∃ D p₀ : ℕ, 3≤p₀ ∧ ∀ (k : Type) [Field k], p₀<ringChar k →
      ∀ F : Poly k (4+(s+1)), F.IsHomogeneous 3 → detHigh (geometric F) →
        ∃ W : Matrix (Fin (s+1)) (Fin 4) (Fin (D+1)),
          let G := linearPullback (polarGraphShear (polarIntegerGraph k W).mulVecLin) F
          let f := freezeTrailing (0:Vec k (s+1)) G
          f≠0 ∧ singularCone (geometric f)⊆{0} := by
  obtain ⟨D,test⟩ := graphSection_cubicSmoothPolynomial 3 s (4+s)
  refine ⟨D,max 3 D,le_max_left ..,?_⟩
  intro k _ large F hom model
  have ch := Algebra.ringChar_eq k (Alg k)
  have high : 3<ringChar (Alg k) := ((le_max_left 3 D).trans_lt large).trans_eq ch
  let : NeZero (3:Alg k) := ⟨fun zero ↦ high.not_ge (Nat.le_of_dvd (by decide : 0<3)
    ((ringChar.spec (Alg k) 3).mp (by simpa using zero)))⟩
  have nf : geometric F≠0 := by
    obtain ⟨u,_,_,deg⟩ := detHigh_smoothFour (hom.map _) model
    intro zero
    change (restricted (geometric F) u).totalDegree=3 at deg
    rw [zero] at deg
    simp [restricted] at deg
  have dim := detHigh_singularCone_dim (hom.map _) model
  rw [show 4+(s+1)-4=s+1 by omega] at dim
  obtain ⟨P,nz,degree,good⟩ := test (Alg k) (geometric F) finSumFinEquiv (hom.map _) nf dim
  obtain ⟨u,hit⟩ := positiveChar_boundedPolynomialValue P nz degree (((le_max_right 3 D).trans_lt large).trans_eq ch)
  refine ⟨graphMatrix u,?_⟩
  have clean := good _ hit
  rw [←integerGraph_geometricTop u F hom ((le_max_left 3 D).trans_lt large)] at clean
  exact ⟨smoothCubic_nonzero clean,clean⟩

end DimensionGrowth
