/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeQuadricsRank
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeInnerProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeSmallCodimension
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientInnerProjectionDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Covers.CurveCoordinateChange
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import TauCeti.RingTheory.MvPolynomial.Finrank
import all DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientOuterProjection
import all DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.BirationalPlaneSections
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents

/-! For every integral nondegenerate variety of minimal degree, the
space of its quadrics has dimension c(c+1)/2. Projection away from any
nonvertex point removes exactly c dimensions of quadratic equations. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d c δ : ℕ}

/-- The closed image of a projection from any nonvertex direction of
the given variety has the same dimension and degree one less. -/
theorem minimalDegree_projectFrom {S : Set (Vec k (n+1))} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (degree : coneDegree S d (δ+1)) (ambient : d+δ=n) (positive : 1≤δ)
    (p : Vec k (n+1)) (on : p∈S) (nonvertex : ∃ x∈S,∃ a : k,x+a • p∉S) :
    ∃ T : Vec k (n+1) →ₗ[k] Vec k n,Function.Surjective T ∧ T.ker=k ∙ p ∧
      let Z := zeroLocus k (vanishingIdeal k (T '' S))
      closedCone Z ∧ (vanishingIdeal k Z).IsPrime ∧ Submodule.span k Z=⊤ ∧ coneDegree Z d δ := by
  obtain ⟨x,hx,a,out⟩ := nonvertex
  have nz : p≠0 := by rintro rfl;simp [hx] at out
  obtain ⟨E,frame⟩ := coordinatePointFrame p nz
  let U := E ⁻¹' S
  let tail := LinearMap.funLeft k k (Fin.succ : Fin n → Fin (n+1))
  let T := tail.comp E.symm.toLinearMap
  have imageU : E.symm.toLinearMap '' S=U := by
    ext z
    exact ⟨fun ⟨y,hy,eq⟩ ↦ by rw [←eq];simpa [U] using hy,fun hz ↦ ⟨E z,hz,E.symm_apply_apply z⟩⟩
  have projImage : T '' S=Fin.tail '' U := by rw [←imageU,Set.image_image];rfl
  have closedU := closedCone_preimage E.toLinearMap closed
  have primeU := imageU ▸ linearImage_primeIdeal E.symm.toLinearMap S prime
  have spans : Submodule.span k U=⊤ := by rw [←imageU,←Submodule.map_span,span,Submodule.map_top];exact E.symm.range
  have degU : coneDegree U d (δ+1) := by
    change DimDegree (vanishingIdeal k (E ⁻¹' S)) _ _
    rw [vanishingIdeal_preimage_linearFrame]
    exact linearChangeIdeal_dimDegree E degree
  have translate (z : Vec k (n+1)) (b : k) :
      Fin.cons (z 0+b) (Fin.tail z)=z+b • Pi.single 0 1 := by
    funext i;cases i using Fin.cases <;> simp [Fin.succ_ne_zero,Fin.tail]
  have miss : ∃ z∈U,∃ t : k,Fin.cons t (Fin.tail z)∉U := by
    refine ⟨E.symm x,by simpa [U] using hx,(E.symm x) 0+a,?_⟩
    rw [translate]
    change E (E.symm x+a • Pi.single 0 1)∉S
    rwa [map_add,map_smul,E.apply_symm_apply,frame]
  refine ⟨T,fun y ↦ ⟨E (Fin.cons 0 y),by change Fin.tail (E.symm (E (Fin.cons 0 y)))=y;rw [E.symm_apply_apply,Fin.tail_cons]⟩,?_,?_⟩
  · ext z
    change Fin.tail (E.symm z)=0 ↔ _
    constructor
    · intro killed
      refine Submodule.mem_span_singleton.mpr ⟨(E.symm z) 0,?_⟩
      apply E.symm.injective
      rw [map_smul,←frame,E.symm_apply_apply]
      ext i
      cases i using Fin.cases with
      | zero => simp
      | succ j => simpa [Fin.succ_ne_zero,Fin.tail] using (congrFun killed j).symm
    · rintro h
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp h
      rw [map_smul,←frame,E.symm_apply_apply]
      funext i;simp [Fin.tail,Fin.succ_ne_zero]
  rw [projImage]
  exact minimalDegree_innerProjection_axis closedU primeU spans degU ambient positive (show E (Pi.single 0 1)∈S from frame ▸ on) miss

omit [IsAlgClosed k] [CharZero k] in
private theorem spanningCone_nonvertex {S : Set (Vec k n)} (cl : closedCone S) (ne : S.Nonempty)
    (span : Submodule.span k S=⊤) (proper : S≠Set.univ) : ∃ p∈S,∃ x∈S,∃ a : k,x+a • p∉S := by
  by_contra! stable
  let V : Submodule k (Vec k n) :=
    { carrier := S
      zero_mem' := by obtain ⟨x,on⟩ := ne;simpa only [zero_smul] using cl.2 0 x on
      add_mem' := fun hx hy ↦ by simpa only [one_smul] using stable _ hy _ hx 1
      smul_mem' := fun a _ hx ↦ cl.2 a _ hx }
  have full : V=⊤ := top_unique (span ▸ (Submodule.span_le.mpr (show S⊆V from fun _ h ↦ h)))
  apply proper
  change (V : Set (Vec k n))=Set.univ
  rw [full];rfl

/-- The number of independent homogeneous quadratic equations of an
embedded nondegenerate integral variety of degree c+1 and codimension c. -/
theorem minimalDegree_coneQuadrics_finrank {S : Set (Vec k n)}
    (cl : closedCone S) (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (degree : coneDegree S d (c+1)) (ambient : d+1+c=n) :
    2*finrank k (coneQuadrics S)=c*(c+1) := by
  have dim : affineDim S=↑(d+1) := coneDimension_of_dimDegree _ (spanningCone_projectiveIdeal cl prime span (by omega)) degree
  have upper : finrank k (coneQuadrics S)≤c*(c+1)/2 := quadraticIdealOfSpan_bound.1 k n c S cl prime span
    (by omega) ((show n-c=d+1 by omega) ▸ dim)
  apply Nat.le_antisymm (by omega)
  clear dim upper
  induction c generalizing n with
  | zero => simp
  | succ c ih =>
    by_cases none : c=0
    · subst c
      obtain rfl : n=d+2 := by omega
      obtain ⟨q,hom,irr,eq,_⟩ := codimensionOneCone_equation cl prime span degree
      have member : q∈coneQuadrics S := ⟨hom,eq ▸ Ideal.mem_span_singleton_self _⟩
      have pos : 0<finrank k (coneQuadrics S) := finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨q,member⟩,fun h ↦ irr.ne_zero (congrArg Subtype.val h)⟩
      omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have projected (p : Vec k (m+1)) (on : p∈S) (moves : ∃ x∈S,∃ a : k,x+a • p∉S) :
        c*(c+1)≤2*finrank k ((polarEvaluation p).domRestrict (coneQuadrics S)).ker := by
      obtain ⟨T,onto,ker,closedZ,primeZ,spanZ,degreeZ⟩ := minimalDegree_projectFrom cl prime span degree (by omega) (by omega) p on moves
      have tp : T p=0 := LinearMap.mem_ker.mp (ker ▸ Submodule.mem_span_singleton_self p)
      rw [coneQuadrics_projectionKernel_finrank S T onto p tp ker.le]
      exact ih closedZ primeZ spanZ degreeZ (by omega)
    have proper : S≠Set.univ := by
      have dim : affineDim S=↑(d+1) := coneDimension_of_dimDegree _ (spanningCone_projectiveIdeal cl prime span (by omega)) degree
      intro eq
      rw [eq,affineDim_univ] at dim
      have : m+1=d+1 := by exact_mod_cast dim
      omega
    have ne : S.Nonempty := Set.ne_empty_iff_nonempty.mp fun e ↦ prime.ne_top (by rw [e,vanishingIdeal_empty])
    obtain ⟨p,on,nonvertex⟩ := spanningCone_nonvertex cl ne span proper
    let e := (polarEvaluation p).domRestrict (coneQuadrics S)
    have proj := projected p on nonvertex
    have pos : 0<finrank k (coneQuadrics S) := by
      have ker := e.finrank_range_add_finrank_ker
      change c*(c+1)≤2*finrank k e.ker at proj
      have : 0<c*(c+1) := Nat.mul_pos (Nat.pos_of_ne_zero none) (Nat.succ_pos _)
      omega
    exact coneQuadrics_lower_of_projectedKernels prime span pos fun z hz rz ↦
      projected z hz (coneQuadrics_positiveRank_nonvertex span z rz)

/-- At each nonvertex point the original quadratic equations have full
conormal rank, including singular cones with an arbitrary vertex. -/
theorem minimalDegree_nonvertex_polarRank {S : Set (Vec k (n+1))} (cl : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (degree : coneDegree S d (c+2)) (ambient : d+c+1=n)
    (p : Vec k (n+1)) (on : p∈S) (nonvertex : ∃ x∈S,∃ a : k,x+a • p∉S) :
    finrank k ((polarEvaluation p).domRestrict (coneQuadrics S)).range=c+1 := by
  obtain ⟨T,onto,ker,closedZ,primeZ,spanZ,degreeZ⟩ := minimalDegree_projectFrom cl prime span degree (by omega) (by omega) p on nonvertex
  have tp : T p=0 := LinearMap.mem_ker.mp (ker ▸ Submodule.mem_span_singleton_self p)
  let e := (polarEvaluation p).domRestrict (coneQuadrics S)
  have rk := e.finrank_range_add_finrank_ker
  have cut : finrank k e.ker=_ := coneQuadrics_projectionKernel_finrank S T onto p tp ker.le
  have whole := minimalDegree_coneQuadrics_finrank cl prime span degree (by omega)
  have image := minimalDegree_coneQuadrics_finrank closedZ primeZ spanZ degreeZ (by omega)
  change finrank k e.range=c+1
  rw [←cut] at image
  nlinarith

/-- Exact dimension of the degree-two coordinate piece, in the original
embedding, as the difference of two triangular numbers. -/
theorem minimalDegree_hilbertFunction_two {S : Set (Vec k n)}
    (cl : closedCone S) (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (degree : coneDegree S d (c+1)) (ambient : d+1+c=n) :
    hilbertFunction (vanishingIdeal k S) 2+(c+1).choose 2=(n+1).choose 2 := by
  let I := vanishingIdeal k S
  let H := homogeneousSubmodule (Fin n) k 2
  let f := (Ideal.Quotient.mkₐ k I).toLinearMap.comp H.subtype
  have image : f.ker.map H.subtype=coneQuadrics S := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.property,Ideal.Quotient.eq_zero_iff_mem.mp hp⟩
    · intro h
      exact ⟨⟨q,h.1⟩,Ideal.Quotient.eq_zero_iff_mem.mpr h.2,rfl⟩
  have ker := (Submodule.equivMapOfInjective H.subtype H.subtype_injective f.ker).finrank_eq
  rw [image] at ker
  have range : f.range=H.map (Ideal.Quotient.mkₐ k I).toLinearMap :=
    (LinearMap.range_comp ..).trans (congrArg (Submodule.map _) H.range_subtype)
  have rank := f.finrank_range_add_finrank_ker
  rw [range,ker,show H=homogeneousSubmodule (Fin n) k 2 from rfl,TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
    Fintype.card_fin,Nat.multichoose_eq,show n+2-1=n+1 by omega] at rank
  have exactDim := minimalDegree_coneQuadrics_finrank cl prime span degree ambient
  have forms : finrank k (coneQuadrics S)=(c+1).choose 2 := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel, Nat.mul_comm]
    omega
  simpa only [hilbertFunction,I,←forms] using rank

end DimensionGrowth
