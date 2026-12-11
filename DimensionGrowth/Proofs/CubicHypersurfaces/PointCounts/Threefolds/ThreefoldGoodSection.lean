/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldSectionRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldPlaneSections
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.RuledCubicSurface
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceSectionCriteria

/-! Existence of an integral nonruled hyperplane section in the cubic threefold count.
The same first three columns witness smoothness and allow the choice
of a fourth column giving full effective rank. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- A smooth plane section excludes a positive-dimensional projective
singular locus on the surface, including reducible surfaces. -/
theorem cubicSurface_of_smoothBoundary [IsAlgClosed k] {G : Poly k 4} (hom : G.IsHomogeneous 3)
    (smooth : ∀ x ∈ singularCone (linearPullback (cubicInfinity k) G), x = 0) :
    Irreducible G ∧ dimAtMost (singularCone G) 1 := by
  have dim := singularCone_dimension_of_centre hom 0 (by
    intro z hz zero
    have eq : cubicInfinity k (Fin.tail z) = z := by
      change Fin.cons 0 (Fin.tail z) = z
      rw [← zero,Fin.cons_self_tail]
    have vanish := smooth (Fin.tail z) (singularPullback (cubicInfinity k) (eq.symm ▸ hz))
    rw [← eq,vanish,map_zero])
  have small := dimAtMost_of_affineDim_le (d := 1) _ dim
  exact ⟨cubicSurface_irreducible_of_small_singularCone hom small, small⟩

/-- Take a triple in a prescribed nonempty smoothness open. The rank
extension keeps that very triple in the selected four-space. -/
theorem extend_smoothTernaryTest [CharZero k] {n : ℕ} (F : Poly k n) (hom : F.IsHomogeneous 3)
    (rank : 4 ≤ effective F) (P : Poly k (3*n)) (np : P ≠ 0)
    (test : ∀ A : Fin 3 → Vec k n, eval (ternaryFrameEntries A) P ≠ 0 →
      ∀ x ∈ singularCone (restricted F A), x = 0) :
    ∃ (A : Fin 3 → Vec k n) (w : Vec k n), eval (ternaryFrameEntries A) P ≠ 0 ∧
      effective (linearPullback (extendTernaryFrame (ternaryFrameMap A) w) F) = 4 := by
  obtain ⟨u,nonzero⟩ := boundedPolynomialValue P np le_rfl
  let A (j : Fin 3) (i : Fin n) : k := ((u (finProdFinEquiv (j,i))).val:k)
  have hit : eval (ternaryFrameEntries A) P ≠ 0 := by
    have eq : ternaryFrameEntries A = fun i ↦ ((u i).val:k) := by
      funext i
      simp only [ternaryFrameEntries,A,Prod.mk.eta,Equiv.apply_symm_apply]
    rwa [eq]
  have smooth := test A hit
  rw [restricted_eq_linearPullback] at smooth
  obtain ⟨w,full⟩ := exists_fullRank_cubicExtension F rank _ (smoothTernary_polar_injective
    (homogeneous_linearPullback _ hom) smooth)
  exact ⟨A,w,hit,full⟩

/-- A normal cubic of effective rank at least four admits a nonruled
integral surface section, with zero vector vertex on that section. -/
theorem exists_nonruledSurfaceSection [IsAlgClosed k] [CharZero k] {n : ℕ} (hn : 3 ≤ n)
    (F : Poly k n) (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (rank : 4 ≤ effective F) (sing : dimAtMost (singularCone F) (n-3:ℕ)) :
    ∃ J : Vec k 4 →ₗ[k] Vec k n, Function.Injective J ∧
      Irreducible (linearPullback J F) ∧ dimAtMost (singularCone (linearPullback J F)) 1 ∧
      effective (linearPullback J F) = 4 ∧ ¬ruled (linearPullback J F) := by
  obtain ⟨_,certificate⟩ := ternarySection_certificate n hn
  obtain ⟨P,np,_,test⟩ := certificate k F hom irr.ne_zero sing
  obtain ⟨A,w,hit,full⟩ := extend_smoothTernaryTest F hom rank P np test
  let J := extendTernaryFrame (ternaryFrameMap A) w
  have smooth := test A hit
  rw [restricted_eq_linearPullback,← extendTernaryFrame_boundary _ w] at smooth
  obtain ⟨integral,small⟩ := cubicSurface_of_smoothBoundary (homogeneous_linearPullback J hom) smooth
  exact ⟨J,fullRank_cubicFrame_injective J F full,integral,small,full,fun ruled ↦
    (ruledSurfaceGeometry k _ (homogeneous_linearPullback J hom) integral
      (affineDim_le_of_dimAtMost (d := 1) small) ruled).ne full⟩

/-- Every cubic threefold in the normal branch has a geometrically
integral, nonruled hyperplane section, also for a one-point vertex. -/
theorem exists_goodThreefoldSection [IsAlgClosed k] [CharZero k] (F : Poly k 5) (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (rank : 4 ≤ effective F) (sing : dimAtMost (singularCone F) 2) :
    ∃ J : Vec k 4 →ₗ[k] Vec k 5, Function.Injective J ∧
      Irreducible (linearPullback J F) ∧ dimAtMost (singularCone (linearPullback J F)) 1 ∧
      effective (linearPullback J F) = 4 ∧ ¬ruled (linearPullback J F) :=
  exists_nonruledSurfaceSection (by decide) F hom irr rank sing

/-- The contribution of all contained geometric planes under the
original rank and singularity hypotheses of the cubic threefold count. -/
theorem threefold_containedPlanePoints (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly (Alg K) 5), F.IsHomogeneous 3 → Irreducible F →
      4 ≤ effective F → dimAtMost (singularCone F) 2 → ∀ B : ℝ, 1 ≤ B →
      CardBound (atHeight {p : Point K 5 | ∃ U ∈ sectionPlanes F ⊤, extendVec (algebraMap K (Alg K)) p.rep ∈ U} B)
        (C*B^3) := by
  obtain ⟨C,hC,count⟩ := threefoldPlanePoints_of_nonruledSection K
  refine ⟨C,hC,?_⟩
  intro F hom irr rank sing
  obtain ⟨J,inj,intg,_,_,nonruled⟩ := exists_goodThreefoldSection F hom irr rank sing
  exact count F hom irr rank J inj intg nonruled

end DimensionGrowth
