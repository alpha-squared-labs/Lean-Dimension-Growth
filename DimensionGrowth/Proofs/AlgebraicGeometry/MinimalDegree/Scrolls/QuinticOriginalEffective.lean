/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.DoubleCentreDiscriminantVertex
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPolarEvaluation
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints

/-! The original cubic in the quintic equality branch has at most eight
effective coordinates. Only vertex-free base dimension six can still
require the exclusion of a quintic singular component. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d : ℕ}

/-- The original two axes and the leading linear form cost at most three
effective variables beyond those of the discriminant, in all dimensions. -/
theorem innerPencil_effective_le_discriminant {L A B C₀ : Poly k n} (lin : L.IsHomogeneous 1) (nl : L≠0)
    (qa : A.IsHomogeneous 2) (qb : B.IsHomogeneous 2) (nonfactor : ¬L∣L*C₀-B*A) :
    effective (innerProjectionForm (innerProjectionForm L A) (innerProjectionForm B C₀))≤effective (L*C₀-B*A)+3 := by
  let D := L*C₀-B*A
  let H := innerProjectionForm (innerProjectionForm L A) (innerProjectionForm B C₀)
  let V := (Fintype.linearCombination k (fun i ↦ pderiv i D)).ker
  let K := (Fintype.linearCombination k (fun i ↦ pderiv i H)).ker
  obtain ⟨c,lc⟩ := homogeneous_one lin
  let l : Vec k n →ₗ[k] k := Fintype.linearCombination k c
  have val (x : Vec k n) : eval x L=l x := by simp [lc,linForm,l,Fintype.linearCombination_apply,mul_comm]
  let R := l.domRestrict V
  let J := V.subtype.comp R.ker.subtype
  let π : Vec k ((n+1)+1) →ₗ[k] Vec k n := LinearMap.pi fun i ↦ LinearMap.proj i.succ.succ
  have cover : J.range≤K.map π := by
    rintro _ ⟨w,rfl⟩
    let y := w.val.val
    have dD : polar D y=0 := w.val.property
    have dy : l y=0 := w.property
    have dL : polar L y=0 := by rw [polar_homogeneous_one lin,val,dy,map_zero]
    obtain ⟨p,q,h⟩ := innerPencil_cubicVertexLift lin nl qa qb nonfactor y dL dD
    refine ⟨Fin.cons p (Fin.cons q y),h,?_⟩
    funext i
    simp [π,J,y]
  have inj : Function.Injective J := V.subtype_injective.comp R.ker.subtype_injective
  have cmp : finrank k R.ker≤finrank k K := (LinearMap.finrank_range_of_inj inj).symm.le.trans
    ((Submodule.finrank_mono cover).trans (Submodule.finrank_map_le π K))
  have one : finrank k R.range≤1 := R.range.finrank_le.trans_eq (by simp)
  have rk : finrank k R.range+finrank k R.ker=finrank k V := R.finrank_range_add_finrank_ker
  have dh : effective D+finrank k V=n := (vertex_kernel_rank D).2
  have hh : effective H+finrank k K=(n+1)+1 := (vertex_kernel_rank H).2
  change effective H≤effective D+3
  omega

omit [CharZero k] in
/-- Original singular source and its double projection, in the same
linear frame as the double-centre cubic equation. -/
theorem SpanningCubicProjection.doubleCentre_source {F : Poly k ((n+1)+1)} {S : Set (Vec k ((n+1)+1))}
    {p : Vec k ((n+1)+1)} (P : SpanningCubicProjection F S p)
    (E : Vec k (n+1) ≃ₗ[k] Vec k (n+1)) (t : k) {L A B C₀ : Poly k n}
    (qsplit : linearPullback E.toLinearMap P.quadric=innerProjectionForm L A)
    (gsplit : linearPullback E.toLinearMap P.residual+(C t*X 0)*linearPullback E.toLinearMap P.quadric=innerProjectionForm B C₀) :
    let Z := (doubleCentreFrame E t) ⁻¹' (P.frame ⁻¹' S)
    (vanishingIdeal k Z).IsPrime ∧ Submodule.span k Z=⊤ ∧
      Z⊆singularCone (innerProjectionForm (innerProjectionForm L A) (innerProjectionForm B C₀)) ∧
      ∀ x∈Z,Fin.tail (Fin.tail x)∈zeroLocus k (vanishingIdeal k (Fin.tail '' (E ⁻¹' P.imageClosure))) := by
  let T := doubleCentreFrame E t
  let U := P.frame ⁻¹' S
  let Z := T ⁻¹' U
  let H := innerProjectionForm (innerProjectionForm L A) (innerProjectionForm B C₀)
  have eq : linearPullback T.toLinearMap (innerProjectionForm P.quadric P.residual)=H :=
    doubleCentreFrame_equation E t _ _ _ _ _ _ qsplit gsplit
  have comp := maxSingularComponent_pullback T.toLinearMap T.surjective _ P.component
  have prime : (vanishingIdeal k Z).IsPrime := comp.2.1
  have sing : Z⊆singularCone H := eq ▸ comp.2.2.1
  have images : T.symm '' U=Z := Set.ext fun x ↦
    ⟨fun ⟨y,hy,hit⟩ ↦ hit ▸ (show T (T.symm y)∈U by simpa),fun h ↦ ⟨T x,h,T.symm_apply_apply x⟩⟩
  have sp : Submodule.span k Z=⊤ := by
    rw [←images,←show Submodule.map T.symm.toLinearMap (Submodule.span k U)=Submodule.span k (T.symm '' U)
      from Submodule.map_span ..,show Submodule.span k U=⊤ from P.spans,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr T.symm.surjective
  refine ⟨prime,sp,sing,fun x hx ↦ zeroLocus_vanishingIdeal_le _ ⟨Fin.tail x,?_,rfl⟩⟩
  apply (zeroLocus_vanishingIdeal_le _)
  exact ⟨T x,hx,doubleCentreFrame_tail E t x⟩

/-- The inequality for the discriminant in any double-centre frame
of the actual cubic, preserving its given singular component. -/
theorem SpanningCubicProjection.doubleCentre_effective {F : Poly k ((n+1)+1)} {S : Set (Vec k ((n+1)+1))}
    {p : Vec k ((n+1)+1)} (P : SpanningCubicProjection F S p)
    (E : Vec k (n+1) ≃ₗ[k] Vec k (n+1)) (t : k) {L A B C₀ : Poly k n}
    (lin : L.IsHomogeneous 1) (nl : L≠0) (qa : A.IsHomogeneous 2) (qb : B.IsHomogeneous 2)
    (qsplit : linearPullback E.toLinearMap P.quadric=innerProjectionForm L A)
    (gsplit : linearPullback E.toLinearMap P.residual+(C t*X 0)*linearPullback E.toLinearMap P.quadric=innerProjectionForm B C₀) :
    effective F≤effective (L*C₀-B*A)+2 := by
  let T := doubleCentreFrame E t
  have eq := doubleCentreFrame_equation E t _ _ _ _ _ _ qsplit gsplit
  obtain ⟨prime,sp,sing,_⟩ := P.doubleCentre_source E t qsplit gsplit
  have rank := doubleCentreCubic_effective_le prime sp sing lin nl qa qb
  have first := surjectiveQuotient_effective P.frame.toLinearMap P.frame.surjective (fun x ↦ eval_linearPullback P.frame.toLinearMap x F)
  have second := surjectiveQuotient_effective T.toLinearMap T.surjective (fun x ↦ eval_linearPullback T.toLinearMap x
    (innerProjectionForm P.quadric P.residual))
  rw [P.equation] at first
  rw [eq] at second
  exact first.symm.le.trans (second.symm.le.trans rank)

/-- A putative quintic spanning singular component alone forces the
vertex-free base of the original cubic to have dimension at most six. -/
theorem SpanningCubicProjection.quintic_originalEffective {F : Poly k ((d+4)+1)} {S : Set (Vec k ((d+4)+1))}
    {p : Vec k ((d+4)+1)} (P : SpanningCubicProjection F S p) (wide : 3≤d) (point : p∈S)
    (smooth : finrank k (curveConeTangent (vanishingIdeal k S) p)=d+1) (quintic : coneDegree S d 5) :
    effective F≤8 := by
  obtain ⟨E,q,hq,ind,axis,dg,ss,t,L,A,B,C₀,lin,qa,qb,_,proper,qsplit,gsplit,_,_,_,_,low⟩ :=
    P.quinticScroll_quarticDiscriminant wide point smooth quintic
  have nl : L≠0 := fun h ↦ proper (h ▸ Ideal.zero_mem _)
  exact (P.doubleCentre_effective E t lin nl qa qb qsplit gsplit).trans (Nat.add_le_add_right low 2)

/-- For the actual cone of a spanning singular component, no projection
data or chosen smooth point need be supplied. A quintic in codimension
four in a vertex-free cubic with at least eight coordinates requires exactly eight. -/
theorem spanningSingular_quintic_small {F : Poly k n} {S : Set (Vec k n)}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (full : effective F=n) (high : 8≤n)
    (component : maxSingularComponent F S) (spans : Submodule.span k S=⊤)
    (quintic : coneDegree S (n-5) 5) : n≤8 := by
  obtain ⟨d,rfl⟩ : ∃ d,n=(d+4)+1 := ⟨n-5,by omega⟩
  have degree : coneDegree S d 5 := by simpa using quintic
  have proj := spanningCone_projectiveIdeal component.1 component.2.1 spans (by omega)
  have dim : affineDim S=↑(d+1) := coneDimension_of_dimDegree _ proj degree
  obtain ⟨p,hp,np,_,smooth⟩ := spanningSet_regularCentre component.2.1 spans dim
    (A:=1) (fun h ↦ component.2.1.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  obtain ⟨P⟩ := spanningCubicProjection_exists hom irr full (by omega) component spans (by simpa using dim) hp np
  exact full ▸ P.quintic_originalEffective (by omega) hp smooth degree

/-- The degree-six starting bound in `Claim.ambientSpanRecognition` is independent of the general
minimal-degree classification in every vertex-free base dimension ≥7. -/
theorem spanningSingular_degree_ge_six_high {F : Poly k n} {S : Set (Vec k n)} {δ : ℕ}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (full : effective F=n) (high : 9≤n)
    (component : maxSingularComponent F S) (spans : Submodule.span k S=⊤)
    (degree : coneDegree S (n-5) δ) : 6≤δ := by
  have lb := spanningCone_degree_ge_codimension component.1 component.2.1 spans degree (c:=4) (by omega)
  by_contra! small
  have eq : δ=5 := by omega
  have impossible := spanningSingular_quintic_small hom irr full (by omega) component spans (eq ▸ degree)
  omega

end DimensionGrowth
