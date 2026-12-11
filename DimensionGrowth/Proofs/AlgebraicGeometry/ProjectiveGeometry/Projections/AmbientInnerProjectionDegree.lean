/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionHilbert
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionTangent
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionSections
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientSpanDegreeBound
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveCoordinateChange
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Degree of the actual image of the singular component under inner
projection. Only the upper bound for the loss is needed to obtain five. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n d a b : ℕ}

/-- A rational inverse given by x₀ A=B and a smooth centre imply that
inner projection loses at most one unit of embedded degree. -/
theorem innerProjection_degreeLoss_le_one [Infinite k] (I : Ideal (Poly k (n+1)))
    (projective : IsProjectiveIdeal I) (source : DimDegree I d a)
    (image : DimDegree (RingHom.ker (projectionTailMap I).toRingHom) d b)
    (on : Pi.single 0 1 ∈ zeroLocus k I) (radial : Pi.single 0 1 ∈ curveConeTangent I (Pi.single 0 1))
    (smooth : finrank k (curveConeTangent I (Pi.single 0 1)) ≤ d+1)
    {A B : Poly k n} (linear : A.IsHomogeneous 1) (quad : B.IsHomogeneous 2)
    (proper : projectionTailMap I A ≠ 0)
    (inverse : Ideal.Quotient.mk I (X 0)*projectionTailMap I A = projectionTailMap I B) : a ≤ b+1 := by
  obtain ⟨M,tail⟩ := partialEliminationIdeal_smoothHilbert I projective.1 on radial smooth
  apply degree_le_shiftedHilbert_add_projectiveSpace source image (M:=M)
  intro t large
  exact (partialElimination_hilbertBound I projective.1 M d t large tail).trans (Nat.add_le_add_right
    (projectionFilteredRank_clearDenominator I projective.2.1 linear quad proper inverse M t large) _)

/-- The elimination kernel is exactly the vanishing ideal of the
actual projected set of field-valued points. -/
theorem projectionTailMap_ker (S : Set (Vec k (n+1))) :
    RingHom.ker (projectionTailMap (vanishingIdeal k S)).toRingHom = vanishingIdeal k (Fin.tail '' S) := by
  ext f
  change Ideal.Quotient.mk (vanishingIdeal k S) (rename Fin.succ f)=0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro h _ ⟨z,hz,rfl⟩
    exact (eval_rename Fin.succ z f).symm.trans (h z hz)
  · intro h z hz
    exact (eval_rename Fin.succ z f).trans (h _ ⟨z,hz,rfl⟩)

/-- The vanishing ideal of the preimage under an invertible linear
frame is the change of coordinates of the original ideal. -/
theorem vanishingIdeal_preimage_linearFrame [Infinite k] (S : Set (Vec k n)) (E : Vec k n ≃ₗ[k] Vec k n) :
    vanishingIdeal k (E ⁻¹' S) = linearChangeIdeal E (vanishingIdeal k S) := by
  ext f
  change f ∈ vanishingIdeal k (E ⁻¹' S) ↔ linearPullback E.symm.toLinearMap f ∈ vanishingIdeal k S
  constructor
  · intro h x hx
    have here : E.symm x ∈ E ⁻¹' S := by change E (E.symm x)∈S; rwa [E.apply_symm_apply]
    exact (eval_linearPullback ..).trans (h (E.symm x) here)
  · intro h z hz
    have van := h (E z) hz
    change eval (E z) (linearPullback E.symm.toLinearMap f)=0 at van
    rw [eval_linearPullback] at van
    change eval z f=0
    simpa only [LinearEquiv.coe_toLinearMap,E.symm_apply_apply] using van

/-- The frame embeds the tangent space of the preimage in the tangent
space of the original set. -/
theorem curveConeTangent_preimage_frame_finrank_le (S : Set (Vec k n)) (E : Vec k n ≃ₗ[k] Vec k n) (x : Vec k n) :
    finrank k (curveConeTangent (vanishingIdeal k (E ⁻¹' S)) x) ≤ finrank k (curveConeTangent (vanishingIdeal k S) (E x)) := by
  let T := curveConeTangent (vanishingIdeal k (E ⁻¹' S)) x
  have incl : T.map E.toLinearMap ≤ curveConeTangent (vanishingIdeal k S) (E x) := by
    rintro _ ⟨v,hv,rfl⟩
    apply (mem_curveConeTangent ..).mpr
    intro f hf
    have pull : linearPullback E.toLinearMap f ∈ vanishingIdeal k (E ⁻¹' S) :=
      fun z hz ↦ (eval_linearPullback ..).trans (hf (E z) hz)
    have e := (mem_curveConeTangent ..).mp hv _ pull
    rw [polar_linearPullback,eval_linearPullback] at e
    exact e
  exact (E.finrank_map_eq T).symm.trans_le (Submodule.finrank_mono incl)

namespace SpanningCubicProjection

variable [IsAlgClosed k] [CharZero k] {F : Poly k (n+1)} {S : Set (Vec k (n+1))} {p : Vec k (n+1)}

/-- The degree of the actual image of the singular component is at
least deg Σ−1. The centre is the given smooth mark of that component. -/
theorem imageDegree_lower (P : SpanningCubicProjection F S p) (wide : 7 ≤ n) (point : p ∈ S)
    (smooth : finrank k (curveConeTangent (vanishingIdeal k S) p) = n-3)
    (degree : coneDegree S (n-4) a) :
    ∃ b, coneDegree P.imageClosure (n-4) b ∧ a ≤ b+1 := by
  let U := P.frame ⁻¹' S
  let I := vanishingIdeal k U
  let J := vanishingIdeal k (Fin.tail '' U)
  let e : Vec k (n+1) := Pi.single 0 1
  have source : DimDegree I (n-4) a := by
    rw [show I=linearChangeIdeal P.frame (vanishingIdeal k S) from vanishingIdeal_preimage_linearFrame S P.frame]
    exact linearChangeIdeal_dimDegree P.frame degree
  have hp := spanningCone_projectiveIdeal P.component.1 P.component.2.1 P.spans (by omega)
  have centre : e ∈ U := by change P.frame e ∈ S; rwa [show P.frame e=p from P.centre]
  have reg : finrank k (curveConeTangent I e) ≤ (n-4)+1 := by
    have bound := curveConeTangent_preimage_frame_finrank_le S P.frame e
    rw [show P.frame e=p from P.centre,smooth] at bound
    exact bound.trans (by omega)
  have rad := conePoint_mem_tangent P.component.1.2 centre
  obtain ⟨pj,spanImage⟩ := innerProjection_imageGeometry P.component.2.1 P.spans
  have radical : vanishingIdeal k P.imageClosure=J := (vanishingIdeal_zeroLocus_eq_radical (K:=k) J).trans pj.radical
  have cone : closedCone P.imageClosure := ⟨by change zeroLocus k _=zeroLocus k J; rw [radical],
    fun c _ hx ↦ P.imageClosure_scale c hx⟩
  have primeZ : (vanishingIdeal k P.imageClosure).IsPrime := by rw [radical]; exact pj
  have spanning : Submodule.span k P.imageClosure=⊤ := top_unique
    (by rw [←spanImage]; exact Submodule.span_mono (zeroLocus_vanishingIdeal_le (k:=k) (Fin.tail '' U)))
  have dimZ : affineDim P.imageClosure = ↑((n-4)+1) := by
    change ringKrullDim (Poly k n ⧸ vanishingIdeal k P.imageClosure) = _
    rw [radical]
    exact P.image_dimension.trans (congrArg _ (show n-3=n-4+1 by omega))
  obtain ⟨b,degreeZ,_⟩ := spanningCone_exists_degree_ge_codimension cone primeZ spanning dimZ (c:=3) (by omega)
  have ker : RingHom.ker (projectionTailMap I).toRingHom=J := projectionTailMap_ker U
  have image : DimDegree (RingHom.ker (projectionTailMap I).toRingHom) (n-4) b := by
    rw [ker,←radical]
    exact degreeZ
  obtain ⟨j,chart⟩ := P.inverse_chart
  let A := pderiv j P.quadric
  let B := -(pderiv j P.residual)
  have good : projectionTailMap I A ≠ 0 := by
    intro h
    have van : A∈J := ker ▸ (show A∈RingHom.ker (projectionTailMap I).toRingHom from h)
    have empty : {z ∈ U | gradientAt P.quadric (Fin.tail z) j ≠ 0}=∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun z hz ↦ hz.2 (van _ ⟨z,hz.1,rfl⟩))
    exact P.component.2.1.ne_top (chart.symm.trans (empty ▸ vanishingIdeal_empty))
  have inv : X 0*rename Fin.succ A-rename Fin.succ B∈I := by
    intro z hz
    have h := ((innerProjectionForm_singular P.quadric P.residual (z 0) (Fin.tail z)).mp
      (by simpa only [Fin.cons_self_tail] using P.component.2.2.1 hz)).2.2 j
    change eval z (X 0*rename Fin.succ A-rename Fin.succ B)=0
    rw [map_sub,map_mul,eval_X,eval_rename,eval_rename]
    change z 0 * eval (Fin.tail z) A - eval (Fin.tail z) (-(pderiv j P.residual))=0
    rw [map_neg,sub_neg_eq_add]
    exact h
  have inverse : Ideal.Quotient.mk I (X 0)*projectionTailMap I A=projectionTailMap I B := by
    have eq := Ideal.Quotient.eq_zero_iff_mem.mpr inv
    rw [map_sub,map_mul,sub_eq_zero] at eq
    exact eq
  exact ⟨b,degreeZ,innerProjection_degreeLoss_le_one I hp source image
    (zeroLocus_vanishingIdeal_le (k:=k) U centre) rad reg (A:=A) (B:=B) P.quadric_hom.pderiv
    P.residual_hom.pderiv.neg good inverse⟩

/-- The comparison also applies to any specified Hilbert degree for
the image in these coordinates. -/
theorem degreeLoss_le_one (P : SpanningCubicProjection F S p) (wide : 7 ≤ n) (point : p ∈ S)
    (smooth : finrank k (curveConeTangent (vanishingIdeal k S) p) = n-3)
    (original : coneDegree S (n-4) a) (image : coneDegree P.imageClosure (n-4) b) : a ≤ b+1 := by
  obtain ⟨c,degree,cap⟩ := P.imageDegree_lower wide point smooth original
  exact cap.trans (Nat.add_le_add_right (degree_le_of_ideal_le le_rfl image degree) 1)

end SpanningCubicProjection
end DimensionGrowth
