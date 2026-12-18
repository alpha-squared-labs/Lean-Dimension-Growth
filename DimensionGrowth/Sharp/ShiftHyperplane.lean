/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointGaussFibres
public import DimensionGrowth.Statements.Polars
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ExceptionalCubicComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceSectionCriteria
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialCubicSections
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicHyperplaneGauss
public import DimensionGrowth.Sharp.QuadricPair
public import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.AmbientSexticSingularities
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic

/-! Exact endpoint. Adapted from CubicHyperplaneGauss. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpShift


variable {k : Type} [Field k] {n : ℕ}

theorem hyperplaneInside {U : Submodule k (Vec k n)} (h : n-1 ≤ finrank k U) :
    ∃ L : Vec k (n-1) →ₗ[k] Vec k n, Function.Injective L ∧ LinearMap.range L ≤ U := by
  have le : finrank k (Vec k (n-1)) ≤ finrank k U := by rwa [finrank_fin_fun]
  obtain ⟨e,he⟩ := finrank_le_iff_exists_linearMap.mp le
  exact ⟨U.subtype.comp e,U.subtype_injective.comp he,by rintro _ ⟨x,rfl⟩; exact (e x).2⟩

theorem annihilator {a : Vec k n} :
    n-1 ≤ finrank k (LinearMap.ker (dotProductEquiv k _ a)) := by
  let L := dotProductEquiv k _ a
  have h := L.finrank_range_add_finrank_ker
  have small := L.range.finrank_le
  rw [finrank_fin_fun] at h
  rw [finrank_self] at small
  change n-1 ≤ finrank k L.ker
  omega

theorem avoidPair {K : Type} [Field K] [CharZero K] {F : Poly K n} {b : ℕ}
    (hom : F.IsHomogeneous 3) (cod : singularCodim F 4) (ambient : n=b+6)
    {Q R : Poly (Alg K) n} (hq : Q.IsHomogeneous 2) (hr : R.IsHomogeneous 2) :
    geometric F ∉ Ideal.span {Q,R} := by
  intro mem
  obtain ⟨a,c,eq⟩ := Ideal.mem_span_pair.mp mem
  have top := congrArg (homogeneousComponent 3) eq
  rw [map_add,component_mul_form hq,component_mul_form hr,
    homogeneousComponent_eq_self (show (geometric F).IsHomogeneous 3 from hom.map _)] at top
  let u := homogeneousComponent 1 a
  let v := homogeneousComponent 1 c
  have form : u*Q+v*R=geometric F := by simpa only [ite_true,show 2 ≤ 3 by decide] using top
  obtain ⟨w,hw⟩ := homogeneous_one (homogeneousComponent_mem 1 a)
  obtain ⟨L,inj,sub⟩ := hyperplaneInside (annihilator (a:=w))
  have irr := (codimFourHyperplane_integral hom cod ambient L inj (by omega)).1
  have prod : linearPullback L (geometric F) = linearPullback L v * linearPullback L R := by
    apply MvPolynomial.funext
    intro x
    have zero : w ⬝ᵥ L x = 0 := sub (LinearMap.mem_range_self L x)
    have van : eval (L x) u = 0 := by simpa [u,hw,linForm,dotProduct] using zero
    rw [eval_linearPullback,map_mul,eval_linearPullback,eval_linearPullback,← form,map_add,
      map_mul,van,zero_mul,zero_add,map_mul]
  have nv := left_ne_zero_of_mul (prod ▸ irr.ne_zero : linearPullback L v * linearPullback L R ≠ 0)
  have nr := right_ne_zero_of_mul (prod ▸ irr.ne_zero : linearPullback L v * linearPullback L R ≠ 0)
  have dv := (homogeneous_linearPullback L (homogeneousComponent_mem 1 c)).totalDegree nv
  have dr := (homogeneous_linearPullback L hr).totalDegree nr
  rcases irr.isUnit_or_isUnit prod with hv|hr'
  · exact one_ne_zero (dv.symm.trans (isUnit_iff_totalDegree_of_isReduced.mp hv).2)
  · exact (by decide : (2:ℕ) ≠ 0) (dr.symm.trans (isUnit_iff_totalDegree_of_isReduced.mp hr').2)

end DimensionGrowth.SharpShift
