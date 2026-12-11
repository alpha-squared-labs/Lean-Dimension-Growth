/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzJacobianSliceDimension
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzJacobianAffineRegularity
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveSmoothness
import TauCeti.Topology.KrullDimension.Basic
import Mathlib.Topology.LocalAtTarget

/-! Dimension of the intrinsic singular locus of a projective homogeneous
intersection from the geometric rank defect on its affine cone. -/

public noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
namespace DimensionGrowth.Katz
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

private theorem singularLocus_bound_of_cover {X : Scheme.{0}} {ι : Type} (U : ι → X.Opens)
    (cover : ⨆ j, U j = ⊤) (d : ℕ)
    (bounds : ∀ j, topologicalKrullDim (singularLocus (U j).toScheme) ≤ d) :
    topologicalKrullDim (singularLocus X) ≤ d := by
  let S := singularLocus X
  let W (j : ι) : Set (U j).toScheme := (U j).ι ⁻¹' S
  let incl (j : ι) : W j → S := S.restrictPreimage (U j).ι
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding incl (fun j ↦
    Topology.IsOpenEmbedding.restrictPreimage S (U j).ι.isOpenEmbedding) (by
      intro x
      obtain ⟨j,hj⟩ : ∃ j, x.val ∈ U j := Opens.mem_iSup.mp (cover.symm ▸ (show x.val ∈ (⊤ : X.Opens) from trivial))
      exact ⟨j, ⟨⟨x.val,hj⟩,x.property⟩, rfl⟩)]
  apply iSup_le
  intro j
  apply ((Topology.IsEmbedding.inclusion (show W j ⊆ singularLocus (U j).toScheme from ?_)).isInducing.topologicalKrullDim_le).trans (bounds j)
  intro x singular regular
  have : IsRegularLocalRing ((U j).toScheme.presheaf.stalk x) := regular
  exact singular (IsRegularLocalRing.of_ringEquiv (asIso ((U j).ι.stalkMap x)).symm.commRingCatIsoToRingEquiv)

variable {k : Type} [Field k] [IsAlgClosed k] {n r : ℕ}
    (fs : Fin r → Poly k n) (ds : Fin r → ℕ) (hom : ∀ i, (fs i).IsHomogeneous (ds i))
local notation "I" => Marmon.equationsIdeal k fs ds hom
local notation "pieces" => quotientPieces (I)
local notation "coord" => fun j : Fin n ↦ Ideal.Quotient.mk (I).toIdeal (X j)
local notation "Z" => AlgebraicGeometry.Proj pieces

/-- Every singular point on a projective chart is detected by the affine
Jacobian. The dimension drops by one on setting a nonzero coordinate to one. -/
theorem projectiveJacobian_dimension {degrees : Fin r → ℕ}
    (positiveForms : ∀ i, (fs i).IsHomogeneous (degrees i + 1))
    (a : ℕ) (bound : dimAtMost (singularCI fs) (a+1)) :
    topologicalKrullDim (singularLocus (Z)) ≤ a := by
  let U := fun j : Fin n ↦ Proj.basicOpen pieces ((coord) j)
  apply singularLocus_bound_of_cover U (Marmon.chartCover fs ds hom)
  intro j
  let e := Proj.basicOpenIsoSpec pieces ((coord) j) (Marmon.coordDegree fs ds hom j) one_pos ≪≫
    Scheme.Spec.mapIso (Marmon.normalizedChartEquiv fs ds hom j).toRingEquiv.toCommRingCatIso.symm.op
  have chart := (singularLocus_dim_le_of_iso e).trans (affinePresentation_singularLocus_dimension (Fin.snoc fs (X j-1)))
  have cap := (normalizedJacobian_dimension fs positiveForms j).trans (affineDim_le_of_dimAtMost bound)
  apply chart.trans
  have cancel : IsAddLeftRegular (1 : WithBot ℕ∞) :=
    (show IsAddLeftRegular (1 : ℕ∞) from ENat.add_right_injective_of_ne_top (by simp)).withBot
  by_contra! large
  rw [Nat.cast_add,Nat.cast_one] at cap
  exact (lt_of_le_of_ne (add_le_add_left large.le 1) (fun eq ↦ large.ne (cancel (by simpa [add_comm] using eq)))).not_ge cap

end DimensionGrowth.Katz
