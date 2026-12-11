/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AmbientMarkedThreeSpace
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.AmbientSexticComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionComponents

/-! An actual pencil, a three-space embedding, and five distinct
projective marks from the original hypotheses of the classification for a spanning singular component. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth
attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d : ℕ}

omit [IsAlgClosed k] [CharZero k] in
theorem projectiveMarks_in_section (L : Vec k 4 →ₗ[k] Vec k n)
    (M : Finset (Vec k n)) (size : 5≤M.card)
    (on : ∀ v∈M, v≠0 ∧ v∈L.range) (rays : ∀ v∈M, ∀ w∈M, w∈k ∙ v → w=v) :
    ∃ T : Finset (Point k 4), T.card=5 ∧ ∀ q∈T, ∃ v∈M, ∃ a : kˣ, L q.rep=(a:k) • v := by
  classical
  obtain ⟨s,sub,num⟩ := Finset.exists_subset_card_eq size
  choose z val using fun u : s ↦ (show ∃ v, L v=u.val from (on u.val (sub u.property)).2)
  have nz (u : s) : z u≠0 := fun h ↦ (on _ (sub u.property)).1 ((val u).symm.trans (h ▸ L.map_zero))
  let point (u : s) := Projectivization.mk k (z u) (nz u)
  have inj : Function.Injective point := by
    intro u v eq
    obtain ⟨a,scale⟩ := (Projectivization.mk_eq_mk_iff' k ..).mp eq
    have rel := congrArg L scale
    rw [map_smul,val,val] at rel
    exact Subtype.ext (rays v.val (sub v.property) u.val (sub u.property) (Submodule.mem_span_singleton.mpr ⟨a,rel⟩))
  refine ⟨Finset.univ.map ⟨point,inj⟩,by simpa using num,?_⟩
  intro q hq
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp hq
  obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep k (z u) (nz u)
  refine ⟨u.val,sub u.property,a,?_⟩
  change (a:k) • z u=(point u).rep at rep
  change L (point u).rep=(a:k) • u.val
  rw [←rep,map_smul,val]

namespace SpanningCubicProjection

variable {F : Poly k (n+1)} {S : Set (Vec k (n+1))} {p : Vec k (n+1)}

/-- These marks can be supplied directly to the three-space
complete-intersection theorem, in its own four coordinates. -/
@[expose] def fiveMarks (P : SpanningCubicProjection F S p) (L : Vec k 4 →ₗ[k] Vec k n)
    (T : Finset (Point k 4)) : Prop :=
  Function.Injective L ∧ T.card=5 ∧ ∀ q∈T,
    L q.rep∈P.imageClosure ∧ L q.rep∈singularCI ![P.quadric,P.residual] ∧
      ∀ J∈(Ideal.span {P.quadric,P.residual}).minimalPrimes,
        L q.rep∈zeroLocus k J ↔ P.imageClosure⊆zeroLocus k J

omit [IsAlgClosed k] [CharZero k] in
theorem fiveMarks_of_vectors (P : SpanningCubicProjection F S p) (L : Vec k 4 →ₗ[k] Vec k n)
    (inj : Function.Injective L) (M : Finset (Vec k n)) (size : 5≤M.card)
    (on : ∀ v∈M, v≠0 ∧ v∈L.range ∧ v∈P.imageClosure ∧
      ∀ J∈(Ideal.span {P.quadric,P.residual}).minimalPrimes,
        v∈zeroLocus k J ↔ P.imageClosure⊆zeroLocus k J)
    (rays : ∀ v∈M, ∀ w∈M, w∈k ∙ v → w=v) : ∃ T, P.fiveMarks L T := by
  obtain ⟨T,five,points⟩ := projectiveMarks_in_section L M size (fun v hv ↦ ⟨(on v hv).1,(on v hv).2.1⟩) rays
  refine ⟨T,inj,five,?_⟩
  intro q hq
  obtain ⟨v,hv,a,rep⟩ := points q hq
  obtain ⟨_,_,vz,comps⟩ := on v hv
  have zq : L q.rep∈P.imageClosure := rep ▸ P.imageClosure_scale a vz
  refine ⟨zq,P.imageClosure_singular zq,fun J hJ ↦ ⟨fun hit ↦ ?_,fun inc ↦ inc zq⟩⟩
  have gJ := homogeneous_minimal_prime (projectedPair_homogeneousIdeal P.quadric_hom P.residual_hom) hJ
  have scale := homogeneous_zeroLocus_smul J (fun _ h t ↦ homogeneousComponent_mem_of_mem gJ h t) hit (a:k)⁻¹
  rw [rep,inv_smul_smul₀ a.ne_zero] at scale
  exact (comps J hJ).mp scale

theorem fiveMarks_of_pencil (P : SpanningCubicProjection F S p) (codim : d+4=n)
    (A : Vec k (n+1) →ₗ[k] Vec k (d+2)) (center : A p=Pi.single 0 1) (onto : Function.Surjective A)
    {H : Poly k (d+2)} (irr : Irreducible H) (high : 5≤H.degreeOf 0)
    (cover : A '' S = {z | eval z H=0}) (finite : ∀ y, {x ∈ S | A x=y}.Finite) :
    (∃ e, coneDegree P.imageClosure d e ∧ H.degreeOf 0≤e) ∧
    ∃ (L : Vec k 4 →ₗ[k] Vec k n) (T : Finset (Point k 4)), P.fiveMarks L T := by
  obtain ⟨e,degree,lower,W,M,rank,num,mark,rays⟩ := P.markedThreeSpace codim A center onto irr (by omega) cover finite
  let b := (finBasisOfFinrankEq k W rank).equivFun
  let L := W.subtype.comp b.symm.toLinearMap
  have rangeL : L.range=W := by
    dsimp only [L]
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr b.symm.surjective,Submodule.map_top,Submodule.range_subtype]
  refine ⟨⟨e,degree,lower⟩,L,P.fiveMarks_of_vectors L (W.subtype_injective.comp b.symm.injective) M (by omega) ?_ rays⟩
  intro v hv
  obtain ⟨nz,hw,z,_,comps⟩ := mark v hv
  exact ⟨nz,rangeL.symm ▸ hw,z,comps⟩

end SpanningCubicProjection

/-- For the original spanning singular component, MIN supplies a
Hilbert degree at least six. A single original smooth centre gives an
inner image of degree at least five and five marked points on one
three-space, with the ambient-component membership test at each. -/
theorem spanningSingular_fiveMarks (minimal : Claim.minimalDegree) {F : Poly k (n+1)} {S : Set (Vec k (n+1))}
    (hom : F.IsHomogeneous 3) (irr : Irreducible F) (full : effective F=n+1) (high : 8≤n+1)
    (component : maxSingularComponent F S) (span : Submodule.span k S=⊤) (dim : affineDim S=↑(n-3))
    (noTranslations : ∀ v : Vec k (n+1), (∀ x∈S, x+v∈S) → v=0) :
    ∃ (p : Vec k (n+1)) (P : SpanningCubicProjection F S p) (δ e : ℕ),
      p∈S ∧ p≠0 ∧ finrank k (curveConeTangent (vanishingIdeal k S) p)=n-3 ∧
      coneDegree S (n-4) (δ+1) ∧ 5≤δ ∧ coneDegree P.imageClosure (n-4) e ∧ δ≤e ∧
      ∃ (L : Vec k 4 →ₗ[k] Vec k n) (T : Finset (Point k 4)), P.fiveMarks L T := by
  obtain ⟨s,ds,lower⟩ := spanningSingular_exists_degree_ge_six minimal hom full high component span
    (by simpa only [show n+1-4=n-3 by omega] using dim) noTranslations
  obtain ⟨δ,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s≠0 by omega)
  have degree : coneDegree S (n-4) (δ+1) := by simpa only [show n+1-5=n-4 by omega] using ds
  have proj := spanningCone_projectiveIdeal component.1 component.2.1 span (by omega : 0<n+1)
  obtain ⟨p,A,H,hp,np,smooth,center,onto,_,ir,head,cover,finite⟩ :=
    projectionPencil_smoothImageCentre component.1 component.2.1 span proj degree (by omega)
  obtain ⟨P⟩ := spanningCubicProjection_exists hom irr full (by omega) component span dim hp np
  obtain ⟨⟨e,de,lowerE⟩,marks⟩ := P.fiveMarks_of_pencil (by omega : n-4+4=n) A center onto ir (by omega) cover finite
  exact ⟨p,P,δ,e,hp,np,smooth.trans (by omega),degree,by omega,de,head ▸ lowerE,marks⟩

end DimensionGrowth
