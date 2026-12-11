/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricsThroughSpanningCone
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoSpanRestriction
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import Mathlib.Algebra.MvPolynomial.Funext

/-! Integral curve components of the geometric projective base in
the count for a maximal linear singular component. Passing to the span gives the actual quadratic equation
on its plane and its scheme-theoretic divisibility for each output. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {f d : ℕ}

/-- Four independent quaternary quadrics cannot have a spanning
integral curve or surface in their common projective base. -/
theorem quaternaryBase_properSpan (M : NormalForms k 4 f) (four : 4≤f)
    (Z : Set (Vec k 4)) (cone : closedCone Z) (prime : (vanishingIdeal k Z).IsPrime)
    (base : ∀ x∈Z, M.mapValue x=0) (dim : affineDim Z=d) (curve : 2≤d) :
    Submodule.span k Z≠⊤ := by
  intro span
  have le := (affineDim_mono (Set.subset_univ Z)).trans_eq (affineDim_univ 4)
  rw [dim] at le
  have cap : d≤4 := by exact_mod_cast le
  let W := coneQuadrics Z
  let Q (i : Fin f) : W := ⟨M.outputs i,M.quadratic i,fun x hx ↦ congrFun (base x hx) i⟩
  have ind : LinearIndependent k Q := LinearIndependent.of_comp W.subtype M.independent
  have lower := ind.fintype_card_le_finrank
  rw [Fintype.card_fin] at lower
  have upper := quadraticIdealOfSpan_bound.1 k 4 (4-d) Z cone prime span (by omega)
    (by rwa [show 4-(4-d)=d by omega])
  change finrank k W ≤ _ at upper
  interval_cases d <;> omega

private theorem ternaryPlaneBase (M : NormalForms k 4 f) (L : Vec k 3 →ₗ[k] Vec k 4)
    (inj : Function.Injective L) (T : Set (Vec k 3)) (cone : closedCone T)
    (prime : (vanishingIdeal k T).IsPrime) (spans : Submodule.span k T=⊤) (dim : affineDim T=2)
    (base : ∀ x∈T,M.mapValue (L x)=0) : containsPlane M.base ∨ M.vanishesOnPlaneConic 3 := by
  let W := coneQuadrics T
  let Q (i : Fin f) : W := ⟨linearPullback L (M.outputs i),homogeneous_linearPullback L (M.quadratic i),
    fun x hx ↦ (eval_linearPullback L x _).trans (congrFun (base x hx) i)⟩
  by_cases all : ∀ i, Q i=0
  · left
    refine ⟨L.range,(LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k),?_⟩
    rintro p ⟨x,hx⟩
    apply _root_.funext
    intro i
    change eval p.rep (M.outputs i)=0
    rw [←hx,←eval_linearPullback]
    exact congrArg (eval x) (congrArg Subtype.val (all i))
  · push Not at all
    obtain ⟨j,nz⟩ := all
    have cap : finrank k W≤1 := quadraticIdealOfSpan_bound.1 k 3 1 T cone prime spans (by decide) dim
    have pos : 0 < finrank k W := finrank_pos_iff_exists_ne_zero.mpr ⟨Q j,nz⟩
    let A := quadricHessian k 3 (Q j).val
    obtain ⟨sym,_,diag⟩ := quadricHessian_spec (Q j).property.1
    have nonzero : ∃ x, eval x (Q j).val ≠ 0 := by
      by_contra! zero
      exact nz (Subtype.ext (MvPolynomial.funext (fun x ↦ (zero x).trans (map_zero _).symm)))
    obtain ⟨x,atX⟩ := nonzero
    have rank : 3≤A.rank := spanningQuadric_matrixRank prime spans A sym
      (fun z hz ↦ by rw [diag,show eval z (Q j).val=0 from (Q j).property.2 _ hz,mul_zero])
      ⟨x,(diag x).trans_ne (mul_ne_zero (by norm_num) atX)⟩
    refine Or.inr ⟨L,A,inj,sym,rank,fun i ↦ ?_⟩
    obtain ⟨c,eq⟩ := exists_smul_eq_of_finrank_eq_one (show finrank k W=1 by omega) nz (Q i)
    refine ⟨c/2,fun z ↦ ?_⟩
    have ev := congrArg (fun q : W ↦ eval z q.val) eq
    change eval z (c • (Q j).val) = eval z (linearPullback L (M.outputs i)) at ev
    rw [smul_eq_C_mul,map_mul,eval_C] at ev
    rw [←eval_linearPullback L z (M.outputs i),←ev,diag]
    ring

/-- In the plane spanned by an integral projective base curve, all
outputs vanish identically or all are multiples of one rank-three
ternary quadric. The latter gives the actual conic input of `Claim.skewLinesOrConic`. -/
theorem quaternaryBase_planeCurve (M : NormalForms k 4 f) (Z : Set (Vec k 4))
    (cone : closedCone Z) (prime : (vanishingIdeal k Z).IsPrime) (base : ∀ x∈Z,M.mapValue x=0)
    (dim : affineDim Z=2) (planar : finrank k (Submodule.span k Z)=3) :
    containsPlane M.base ∨ M.vanishesOnPlaneConic 3 := by
  have coords := spanCoordinates Z
  dsimp only at coords
  rw [planar] at coords
  obtain ⟨L,J,inv,_,image,span,size⟩ := coords
  exact ternaryPlaneBase M L (show Function.LeftInverse J L from inv).injective _
    (closedCone_preimage L cone) (prime_linear_preimage prime inv image) span (size.trans dim)
    (fun x hx ↦ base _ hx)

end DimensionGrowth
