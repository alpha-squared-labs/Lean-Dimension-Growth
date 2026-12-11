/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.ProjectiveCurveInput
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.CubicSurfacePencils
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface

/-! The curve input for a plane section of a cubic surface with no
contained rational line. Integrality over the fixed number field is
sufficient. A minimum frame compares the original point heights. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

theorem cubicPlaneSection_irreducible [Infinite k] (F : Poly k 4) (hom : F.IsHomogeneous 3)
    (P : Submodule k (Vec k 4)) (b : Basis (Fin 3) k P)
    (good : ∀ U ∈ surfaceLines F, ¬ U ≤ P) : Irreducible (linearPullback (frameEmbedding b) F) := by
  by_contra red
  obtain ⟨W,rank,van⟩ := reducibleCubic_contains_hyperplane (n := 2)
    (homogeneous_linearPullback (frameEmbedding b) hom) red
  let j := frameEmbedding b
  have contained : W.map j ∈ surfaceLines F := by
    refine ⟨(Submodule.equivMapOfInjective j (frameEmbedding_injective b) W).finrank_eq.symm.trans rank,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (eval_linearPullback j x F).symm.trans (van x hx)
  apply good _ contained
  rintro _ ⟨x,_,rfl⟩
  exact (b.equivFun.symm x).property

theorem ternaryCubic_pointCount_of_curves (curveBounds : ProjectiveCurvePointBounds) (K : Type) [Field K] [NumberField K] :
    ∃ H : ℝ, 0 < H ∧ ∀ G : Poly K 3, G.IsHomogeneous 3 → Irreducible G → ∀ R : ℝ, 2 ≤ R →
      CardBound (atHeight (hypersurface G) R) (H*R^(3/4:ℝ)) := by
  obtain ⟨c,hc,curve⟩ := curveBounds K 2 (by decide)
  obtain ⟨D,hD,logs⟩ := logPower_height_bound 12 (by norm_num : (0:ℝ) < 1/12)
  refine ⟨c*9*D,by positivity,?_⟩
  intro G hom irr R hR
  have bound := (curve (Ideal.span {G}) 3 R (projectiveIdeal_of_irreducibleForm hom irr (by decide))
    (hypersurface_dimDegree hom irr.ne_zero (by decide)) hR) (by decide)
  rw [idealPoints_span_form] at bound
  refine bound.weaken ?_
  push_cast
  have p : 0 < R := by linarith
  calc
    _ ≤ c*3^2*R^(2/3:ℝ)*(D*R^(1/12:ℝ)) := mul_le_mul_of_nonneg_left (logs R hR) (by positivity)
    _ = _ := by rw [show (3/4:ℝ) = 2/3+1/12 by norm_num,Real.rpow_add p]; ring

theorem ternaryCubic_pointCount (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K] :
    ∃ H : ℝ, 0 < H ∧ ∀ G : Poly K 3, G.IsHomogeneous 3 → Irreducible G → ∀ R : ℝ, 2 ≤ R →
      CardBound (atHeight (hypersurface G) R) (H*R^(3/4:ℝ)) :=
  ternaryCubic_pointCount_of_curves (projectiveCurvePointBounds_of_published pub) K

/-- A bound in the original four coordinates, uniform in the section
plane as well as the surface. -/
theorem cubicPlaneSection_pointCount_of_curves (curveBounds : ProjectiveCurvePointBounds) (K : Type) [Field K] [NumberField K] :
    ∃ H : ℝ, 0 < H ∧ ∀ (F : Poly K 4), F.IsHomogeneous 3 →
      ∀ P : Submodule K (Vec K 4), finrank K P = 3 → (∀ U ∈ surfaceLines F, ¬ U ≤ P) →
        ∀ R : ℝ, 2 ≤ R → CardBound (atHeight (hypersurface F ∩ linearPoints P) R) (H*R^(3/4:ℝ)) := by
  obtain ⟨c,hc,frames⟩ := minimumFrame_sectionTransfer K 4 3 (by decide)
  obtain ⟨a,ha,curves⟩ := ternaryCubic_pointCount_of_curves curveBounds K
  let D := max 1 c
  have one : 1 ≤ D := le_max_left ..
  have pos : 0 < D := zero_lt_one.trans_le one
  refine ⟨a*D^(3/4:ℝ),by positivity,?_⟩
  intro F hom P rank good R hR
  have pr : 0 < R := by linarith
  have rle : R ≤ D*R := le_mul_of_one_le_left pr.le one
  obtain ⟨b,_,transfer⟩ := frames P rank
  let G := linearPullback (frameEmbedding b) F
  have est := curves G (homogeneous_linearPullback _ hom) (cubicPlaneSection_irreducible F hom P b good)
    (D*R) (hR.trans rle)
  have μ : 1 ≤ relMinimum P 1 := relMinimum_one_le P (by decide) (by omega)
  have inner : CardBound (atHeight (hypersurface G ∩ Set.univ) (c*R/relMinimum P 1)) (a*(D*R)^(3/4:ℝ)) :=
    est.subset (fun _ h ↦ ⟨h.1.1,h.2.trans ((div_le_self (by positivity) μ).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) pr.le))⟩)
  have outer := transfer F 3 hom Set.univ R _ inner
  refine (outer.subset (fun q (h : q ∈ atHeight (hypersurface F ∩ linearPoints P) R) ↦
    ⟨⟨h.1.1,h.1.2,Set.mem_univ _⟩,h.2⟩)).weaken ?_
  rw [Real.mul_rpow pos.le pr.le,mul_assoc]

theorem cubicPlaneSection_pointCount (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K] :
    ∃ H : ℝ, 0 < H ∧ ∀ (F : Poly K 4), F.IsHomogeneous 3 →
      ∀ P : Submodule K (Vec K 4), finrank K P = 3 → (∀ U ∈ surfaceLines F, ¬ U ≤ P) →
        ∀ R : ℝ, 2 ≤ R → CardBound (atHeight (hypersurface F ∩ linearPoints P) R) (H*R^(3/4:ℝ)) :=
  cubicPlaneSection_pointCount_of_curves (projectiveCurvePointBounds_of_published pub) K

end DimensionGrowth
