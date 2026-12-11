/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectedScrolls
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AmbientSectionAvoidance
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.AmbientSmoothCentre
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A single projective three-space for the boundary of the inverse and
the tangent directions of the original component. A further exceptional
cone of sufficiently small dimension may be avoided at the same time. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n d : ℕ}

/-- A proper equation on an irreducible affine set cuts its closure in
dimension at most d-1, even when the cut has several components. -/
theorem primeSet_boundaryDimension [Infinite k] {S : Set (Vec k n)}
    (prime : (vanishingIdeal k S).IsPrime) (dim : affineDim S = ↑(d+1)) {D : Poly k n}
    (proper : D ∉ vanishingIdeal k S) :
    dimAtMost {x ∈ zeroLocus k (vanishingIdeal k S) | eval x D = 0} d := by
  let I := vanishingIdeal k S
  let T := {x ∈ zeroLocus k I | eval x D = 0}
  let J := vanishingIdeal k T
  have : I.IsPrime := prime
  have incl : I ≤ J := fun f hf x hx ↦ hx.1 f hf
  have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor incl) (Ideal.Quotient.factor_surjective incl)
    (mem_nonZeroDivisors_of_ne_zero (show Ideal.Quotient.mk I D ≠ 0 from fun h ↦ proper (Ideal.Quotient.eq_zero_iff_mem.mp h)))
    (show Ideal.Quotient.mk J D = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr fun x hx ↦ hx.2)
  change affineDim T + 1 ≤ affineDim S at drop
  rcases dimAtMost_of_affineDim_le T ((affineDim_mono (Set.subset_univ T)).trans_eq (affineDim_univ _)) with empty | ⟨e,val,_⟩
  · exact Or.inl empty
  · rw [val,dim] at drop
    have ed : e+1 ≤ d+1 := by exact_mod_cast drop
    exact Or.inr ⟨e,val,by exact_mod_cast Nat.le_of_succ_le_succ ed⟩

namespace SpanningCubicProjection

variable {F : Poly k (n+1)} {S : Set (Vec k (n+1))} {p : Vec k (n+1)}

/-- Forget the coordinate of the centre in the chosen frame, starting
from the original coordinates on the cubic. -/
def directionMap (P : SpanningCubicProjection F S p) : Vec k (n+1) →ₗ[k] Vec k n :=
  (LinearMap.pi fun i : Fin n ↦ LinearMap.proj (R:=k) (φ:=fun _ : Fin (n+1) ↦ k) i.succ).comp P.frame.symm.toLinearMap

theorem directionMap_ker (P : SpanningCubicProjection F S p) : P.directionMap.ker = k ∙ p := by
  let e : Vec k (n+1) := Pi.single 0 1
  have radial : P.directionMap p = 0 := by
    apply (congrArg P.directionMap P.centre.symm).trans
    funext i
    change P.frame.symm (P.frame e) i.succ = 0
    simp [e,Fin.succ_ne_zero]
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem ..).mpr radial)
  intro x hx
  let z := P.frame.symm x
  have eq : z = z 0 • e := by
    funext j
    cases j using Fin.cases with
    | zero => simp [e]
    | succ j =>
      have h : z j.succ = 0 := congrFun (show P.directionMap x = 0 from hx) j
      simp [e,h,Fin.succ_ne_zero]
  exact Submodule.mem_span_singleton.mpr ⟨z 0,by
    rw [←P.centre,←P.frame.map_smul]
    exact (congrArg P.frame eq.symm).trans (P.frame.apply_symm_apply x)⟩

/-- The affine cone of projected tangent directions loses exactly the
radial dimension. Its complement has vector dimension four in `Claim.ambientSpanRecognition`. -/
theorem tangentDirection_rank [Infinite k] (P : SpanningCubicProjection F S p) (point : p ∈ S)
    (nz : p ≠ 0) (cone : closedCone S) :
    let T := curveConeTangent (vanishingIdeal k S) p
    finrank k (T.map P.directionMap) + 1 = finrank k T := by
  intro T
  have le : P.directionMap.ker ≤ T := by
    rw [P.directionMap_ker]
    exact (Submodule.span_singleton_le_iff_mem ..).mpr (conePoint_mem_tangent cone.2 point)
  have eq := (P.directionMap.domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← T.finrank_map_subtype_eq,Submodule.map_comap_subtype,inf_of_le_right le,
    P.directionMap_ker,finrank_span_singleton nz] at eq
  exact eq

def imageClosure (P : SpanningCubicProjection F S p) : Set (Vec k n) :=
  zeroLocus k (vanishingIdeal k (Fin.tail '' (P.frame ⁻¹' S)))

/-- The two equations and their Jacobian minors vanish on the
entire closure of the projection, including its inverse boundary. -/
theorem imageClosure_singular (P : SpanningCubicProjection F S p) :
    P.imageClosure ⊆ singularCI ![P.quadric,P.residual] := by
  let U := Fin.tail '' (P.frame ⁻¹' S)
  have image (u : Vec k n) (hu : u∈U) := (innerProjection_pairCriterion P.quadric P.residual u).mp
    (innerProjection_singularImage P.quadric P.residual ((Set.image_mono P.component.2.2.1) hu))
  intro v hv
  refine (innerProjection_pairCriterion ..).mpr
    ⟨hv _ (fun u hu ↦ (image u hu).1),hv _ (fun u hu ↦ (image u hu).2.1),fun i j ↦ ?_⟩
  let B := pderiv i P.quadric * pderiv j P.residual - pderiv j P.quadric * pderiv i P.residual
  have value (z : Vec k n) : eval z B =
      gradientAt P.quadric z i * gradientAt P.residual z j - gradientAt P.quadric z j * gradientAt P.residual z i := by
    simp only [B,map_sub,map_mul,gradientAt]
  exact sub_eq_zero.mp ((value v).symm.trans (hv B (fun u hu ↦ (value u).trans (sub_eq_zero.mpr ((image u hu).2.2 i j)))))

theorem imageClosure_scale (P : SpanningCubicProjection F S p) (a : k) {x : Vec k n}
    (on : x ∈ P.imageClosure) : a • x ∈ P.imageClosure := by
  let L := a • LinearMap.id (R:=k) (M:=Vec k n)
  intro f hf
  have pull : linearPullback L f ∈ vanishingIdeal k (Fin.tail '' (P.frame ⁻¹' S)) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (eval_linearPullback ..).trans (hf _ ⟨a • z,P.component.1.2 a z hz,rfl⟩)
  exact (eval_linearPullback L x f).symm.trans (on _ pull)

/-- A single partial chart contains the complement of a
codimension-one boundary in the projected component. -/
theorem inverseBoundary [IsAlgClosed k] [CharZero k] (P : SpanningCubicProjection F S p)
    (wide : 4 ≤ n) : ∃ j : Fin n,
      dimAtMost {x ∈ P.imageClosure | eval x (pderiv j P.quadric) = 0} (n-4 : ℕ) := by
  let U := P.frame ⁻¹' S
  obtain ⟨j,dense⟩ := P.inverse_chart
  let D := pderiv j P.quadric
  have proper : D ∉ vanishingIdeal k (Fin.tail '' U) := by
    intro h
    have empty : {z ∈ U | gradientAt P.quadric (Fin.tail z) j ≠ 0} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun z hz ↦ hz.2 (h _ ⟨z,hz.1,rfl⟩))
    exact P.component.2.1.ne_top (dense.symm.trans (empty ▸ vanishingIdeal_empty))
  let B := {x ∈ P.imageClosure | eval x D = 0}
  have dimB : dimAtMost B (n-4 : ℕ) := primeSet_boundaryDimension
    (innerProjection_imageGeometry P.component.2.1 P.spans).1
    (P.image_dimension.trans (congrArg _ (show n-3 = n-4+1 by omega))) proper
  exact ⟨j,dimB⟩

/-- Choose a three-space disjoint from the inverse boundary, the
projected tangent directions, and any prescribed exceptional cone
of affine dimension at most n-4. Every nonzero projected point on
it has the explicit lift on the original singular component. -/
theorem transverseThreeSpace [IsAlgClosed k] [CharZero k] (P : SpanningCubicProjection F S p)
    (wide : 4 ≤ n) (point : p ∈ S) (nz : p ≠ 0) (cone : closedCone S)
    (smooth : finrank k (curveConeTangent (vanishingIdeal k S) p) = n-3)
    (E : Set (Vec k n)) (scale : ∀ c : k, ∀ x ∈ E, c • x ∈ E) (small : dimAtMost E (n-4 : ℕ)) :
    ∃ (W : Submodule k (Vec k n)) (j : Fin n), finrank k W = 4 ∧
      (curveConeTangent (vanishingIdeal k S) p ⊓ W.comap P.directionMap) = k ∙ p ∧
      (∀ x ∈ W, x ∈ E → x = 0) ∧ ∀ x ∈ W, x ∈ P.imageClosure → x ≠ 0 →
        gradientAt P.quadric x j ≠ 0 ∧
        P.frame (Fin.cons (-gradientAt P.residual x j / gradientAt P.quadric x j) x) ∈ S := by
  let T := curveConeTangent (vanishingIdeal k S) p
  let V := T.map P.directionMap
  have rank := P.tangentDirection_rank point nz cone
  change finrank k V + 1 = finrank k T at rank
  change finrank k T = n-3 at smooth
  have dimV : dimAtMost (V : Set (Vec k n)) (n-4 : ℕ) := dimAtMost_of_affineDim_le _ (by
    rw [subspace_affineDim]; exact_mod_cast (show finrank k V ≤ n-4 by omega))
  obtain ⟨j,dimB⟩ := P.inverseBoundary wide
  let D := pderiv j P.quadric
  let B := {x ∈ P.imageClosure | eval x D = 0}
  have dimAll := dimAtMost_union dimV (dimAtMost_union dimB small)
  obtain ⟨W,rwW,avoid⟩ := cone_avoidingSubspace (r:=4) (Or.inl V.zero_mem) (S:=(V : Set _) ∪ (B ∪ E))
    (fun c x hx ↦ by
      rcases hx with hv | ⟨on,zero⟩ | he
      · exact Or.inl (V.smul_mem c hv)
      · refine Or.inr (Or.inl ⟨P.imageClosure_scale c on,?_⟩)
        change eval (c • x) (pderiv j P.quadric) = 0
        rw [(show (pderiv j P.quadric).IsHomogeneous 1 from P.quadric_hom.pderiv).eval_smul,zero,mul_zero]
      · exact Or.inr (Or.inr (scale c x he))) dimAll (by omega)
  refine ⟨W,j,rwW,?_,fun x hw he ↦ avoid x hw (Or.inr (Or.inr he)),?_⟩
  · rw [←P.directionMap_ker]
    exact le_antisymm (fun v hv ↦ avoid _ hv.2 (Or.inl ⟨v,hv.1,rfl⟩))
      (le_inf (P.directionMap_ker ▸ (Submodule.span_singleton_le_iff_mem ..).mpr (conePoint_mem_tangent cone.2 point))
        (fun v hv ↦ show P.directionMap v ∈ W from (show P.directionMap v = 0 from hv) ▸ W.zero_mem))
  · intro x hw on ne
    have good : gradientAt P.quadric x j ≠ 0 := fun zero ↦ ne (avoid x hw (Or.inr (Or.inl ⟨on,zero⟩)))
    exact ⟨good,innerProjection_closureInverse P.component.1 P.component.2.2.1 on j good⟩

end SpanningCubicProjection
end DimensionGrowth
