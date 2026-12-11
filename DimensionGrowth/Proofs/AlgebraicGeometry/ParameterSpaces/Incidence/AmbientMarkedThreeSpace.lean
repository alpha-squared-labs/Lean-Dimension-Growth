/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientMarkedProjection
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientSpanDegreeBound
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionFibres
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.RingTheory.Nullstellensatz

/-! Five actual projective marks on a three-space in the classification for a spanning singular component.
At each mark, the ambient components passing through it are exactly
those containing the whole image of the original singular component. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d : ℕ}

namespace SpanningCubicProjection

variable {F : Poly k (n+1)} {S : Set (Vec k (n+1))} {p : Vec k (n+1)}

omit [IsAlgClosed k] [CharZero k] in
/-- The finitely many components failing to contain a prime locus
are detected there by one proper equation. -/
private theorem componentAvoidancePolynomial {I D : Ideal (Poly k n)} (prime : I.IsPrime) :
    ∃ g : Poly k n, g ∉ I ∧ ∀ J ∈ D.minimalPrimes, ¬J ≤ I → g ∈ J := by
  classical
  let bad := {J ∈ D.minimalPrimes | ¬J ≤ I}
  let _ := (D.finite_minimalPrimes_of_isNoetherianRing.subset (show bad ⊆ D.minimalPrimes from fun _ h ↦ h.1)).fintype
  have equation (b : bad) : ∃ f ∈ b.val, f ∉ I := by
    by_contra! h
    exact b.property.2 h
  choose f member proper using equation
  refine ⟨∏ b : bad, f b,?_,?_⟩
  · intro h
    obtain ⟨b,_,hb⟩ := prime.prod_mem_iff.mp h
    exact proper b hb
  · intro J hJ no
    let b : bad := ⟨J,hJ,no⟩
    exact J.mem_of_dvd (Finset.dvd_prod_of_mem f (Finset.mem_univ b)) (member b)

omit [CharZero k] in
/-- All ambient components not containing the projected variety meet
it in a single exceptional subset of strictly smaller dimension. At
least one actual minimal component contains the projected variety. -/
theorem componentBoundary (P : SpanningCubicProjection F S p) (codim : d+4=n) :
    let components := (Ideal.span {P.quadric,P.residual}).minimalPrimes
    (∃ J ∈ components, P.imageClosure ⊆ zeroLocus k J) ∧
    ∃ B : Set (Vec k n), dimAtMost B d ∧ ∀ v ∈ P.imageClosure, v ∉ B → ∀ J ∈ components,
      v ∈ zeroLocus k J ↔ P.imageClosure ⊆ zeroLocus k J := by
  let U := Fin.tail '' (P.frame ⁻¹' S)
  let I := vanishingIdeal k U
  let D := Ideal.span {P.quadric,P.residual}
  have prime : I.IsPrime := (innerProjection_imageGeometry P.component.2.1 P.spans).1
  have pair (v : Vec k n) (hv : v∈U) :=
    (innerProjection_pairCriterion P.quadric P.residual v).mp
      (P.imageClosure_singular (zeroLocus_vanishingIdeal_le U hv))
  have le : D ≤ I := Ideal.span_le.mpr (by
    intro f hf
    rcases hf with rfl | h
    · exact fun v hv ↦ (pair v hv).1
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact fun v hv ↦ (pair v hv).2.1)
  obtain ⟨J,hJ,below⟩ := Ideal.exists_minimalPrimes_le le
  obtain ⟨g,proper,member⟩ := componentAvoidancePolynomial (D:=D) prime
  let B := {v ∈ P.imageClosure | eval v g=0}
  have bd : dimAtMost B d := primeSet_boundaryDimension (S:=U) prime
    (P.image_dimension.trans (congrArg _ (show n-3=d+1 by omega))) proper
  refine ⟨⟨J,hJ,zeroLocus_anti_mono (K:=k) below⟩,B,bd,?_⟩
  intro v hv avoid Q hQ
  refine ⟨fun hit ↦ ?_,fun incl ↦ incl hv⟩
  have sub : Q ≤ I := by
    by_contra no
    exact avoid ⟨hv,hit g (member Q hQ no)⟩
  exact zeroLocus_anti_mono sub

private theorem markedFibre_degree {Z : Set (Vec k n)} (closed : closedCone Z)
    (prime : (vanishingIdeal k Z).IsPrime) (span : Submodule.span k Z=⊤)
    (dim : affineDim Z=↑(d+1)) (codim : d+4=n) (R : Vec k n →ₗ[k] Vec k (d+1))
    {y : Vec k (d+1)} (ny : y≠0) (finite : {v ∈ Z | R v=y}.Finite)
    (T : Finset (Vec k n)) (inside : ∀ v∈T, v∈Z ∧ R v=y) :
    ∃ e, coneDegree Z d e ∧ T.card≤e := by
  let I := vanishingIdeal k Z
  have proj := spanningCone_projectiveIdeal closed prime span (by omega : 0<n)
  obtain ⟨e,degree,positive⟩ := spanningCone_exists_degree_ge_codimension closed prime span dim (c:=3) (by omega)
  let l (i : Fin (d+1)) := functionalPolynomial ((LinearMap.proj i).comp R)
  have eq : {v ∈ zeroLocus k I | ∀ i, eval v (l i)=y i} = {v ∈ Z | R v=y} := by
    rw [show zeroLocus k I = Z from closed.1]
    ext v
    simp only [Set.mem_ofPred_eq,l,eval_functionalPolynomial,LinearMap.comp_apply,LinearMap.proj_apply,funext_iff]
  have bound := finiteLinearFibre_card I proj degree (by omega) l (fun i ↦ functionalPolynomial_hom _)
    y ny (eq.symm ▸ finite)
  rw [eq] at bound
  have sub : (T : Set (Vec k n)) ⊆ {v ∈ Z | R v=y} := fun v hv ↦ inside v hv
  have count := Set.ncard_le_ncard sub finite
  rw [Set.ncard_coe_finset] at count
  exact ⟨e,degree,count.trans bound⟩

/-- The residual hypersurface pencil gives a lower bound for the
actual Hilbert degree of the inner image. All its marked rays lie in
one four-dimensional vector space and distinguish exactly the ambient
components that contain the projected variety. -/
theorem markedThreeSpace (P : SpanningCubicProjection F S p) (codim : d+4=n)
    (A : Vec k (n+1) →ₗ[k] Vec k (d+2)) (center : A p=Pi.single 0 1) (onto : Function.Surjective A)
    {H : Poly k (d+2)} (irr : Irreducible H) (pos : 0 < H.degreeOf 0)
    (cover : A '' S = {z | eval z H=0}) (finite : ∀ u, {x ∈ S | A x=u}.Finite) :
    ∃ e, coneDegree P.imageClosure d e ∧ H.degreeOf 0 ≤ e ∧
    ∃ (W : Submodule k (Vec k n)) (T : Finset (Vec k n)), finrank k W=4 ∧ T.card=H.degreeOf 0 ∧
      (∀ v ∈ T, v ≠ 0 ∧ v ∈ W ∧ v ∈ P.imageClosure ∧ v ∈ singularCI ![P.quadric,P.residual] ∧
        ∀ J ∈ (Ideal.span {P.quadric,P.residual}).minimalPrimes,
          v ∈ zeroLocus k J ↔ P.imageClosure ⊆ zeroLocus k J) ∧
      ∀ v ∈ T, ∀ w ∈ T, w ∈ k ∙ v → w=v := by
  obtain ⟨_,B,small,test⟩ := P.componentBoundary codim
  obtain ⟨R,y,T,sur,ny,num,fin,marks⟩ := P.markedPencilFibre (by omega) codim A center onto irr pos cover finite B small
  let I := vanishingIdeal k (Fin.tail '' (P.frame ⁻¹' S))
  obtain ⟨prime,span⟩ := innerProjection_imageGeometry P.component.2.1 P.spans
  let _ : I.IsPrime := prime
  have same : vanishingIdeal k P.imageClosure=I := IsPrime.vanishingIdeal_zeroLocus I
  have cone : closedCone P.imageClosure := ⟨by change zeroLocus k _ = _; rw [same]; rfl,fun c _ ↦ P.imageClosure_scale c⟩
  have full : Submodule.span k P.imageClosure=⊤ :=
    top_unique (span ▸ Submodule.span_mono (zeroLocus_vanishingIdeal_le _))
  have dim : affineDim P.imageClosure=↑(d+1) := by
    rw [affineDim,same]
    exact P.image_dimension.trans (congrArg _ (show n-3=d+1 by omega))
  obtain ⟨e,deg,lower⟩ := markedFibre_degree cone (same.symm ▸ prime) full dim codim R ny fin T
    (fun v hv ↦ ⟨(marks v hv).1,(marks v hv).2.1⟩)
  let W := (k ∙ y).comap R
  have kernel := R.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at kernel
  have rk := quotientComap_finrank R sur (k ∙ y)
  rw [finrank_span_singleton ny] at rk
  refine ⟨e,deg,num ▸ lower,W,T,by change finrank k ((k ∙ y).comap R)=4; omega,num,?_,?_⟩
  · intro v hv
    obtain ⟨vz,rv,avoid,sing⟩ := marks v hv
    exact ⟨fun zero ↦ ny (rv.symm.trans (zero ▸ map_zero R)),(show R v ∈ k ∙ y by rw [rv]; exact Submodule.mem_span_singleton_self y),
      vz,sing,test v vz avoid⟩
  · intro v hv w hw collinear
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp collinear
    have scalar := congrArg R eq
    rw [map_smul,(marks v hv).2.1,(marks w hw).2.1] at scalar
    obtain ⟨i,ni⟩ := Function.ne_iff.mp ny
    have one : a=1 := mul_right_cancel₀ ni ((congrFun scalar i).trans (one_mul _).symm)
    simpa only [one,one_smul] using eq.symm

end SpanningCubicProjection
end DimensionGrowth
