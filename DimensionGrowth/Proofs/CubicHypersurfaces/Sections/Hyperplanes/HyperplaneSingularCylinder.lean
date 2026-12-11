/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoSpanRestriction
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanInduction
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDimension
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.SpanningSingularQuadrics
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import all DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.QuotientSingularComponents
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! In its linear span, a prime singular cone of codimension three in a
nonzero cubic contains whole fibres of the cubic's vertex quotient. A
larger spanning irreducible singular cone would force the quadratic
partial derivatives into a space of dimension at most three. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}

omit [IsAlgClosed k] [CharZero k] in
private theorem singularSpanning_quadrics {G : Poly k n} (hom : G.IsHomogeneous 3) {S : Set (Vec k n)}
    (sing : S ⊆ singularCone G) : effective G ≤ finrank k (coneQuadrics S) := by
  apply Submodule.finrank_mono (Submodule.span_le.mpr ?_ : _ ≤ coneQuadrics S)
  rintro _ ⟨i,rfl⟩
  exact ⟨hom.pderiv,fun x hx ↦ (sing hx).2 i⟩

/-- A spanning irreducible closed cone in the singular locus of a nonzero
cubic has ambient codimension at least three. In codimension three the
cubic has at most six effective variables. -/
theorem singularSpanning_dimension (hilbert : Claim.quadraticIdealOfSpan) {G : Poly k n}
    (hom : G.IsHomogeneous 3) (nz : G≠0) {S : Set (Vec k n)} (cone : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤) (sing : S⊆singularCone G)
    {d : ℕ} (dim : affineDim S=d) : d+3≤n ∧ (d+3=n → effective G≤6) := by
  have le : d≤n := by
    have h := (affineDim_mono (Set.subset_univ S)).trans_eq (affineDim_univ n)
    rw [dim] at h
    exact_mod_cast h
  let t := n-d
  have bound := (singularSpanning_quadrics hom sing).trans (hilbert.1 k n t S cone prime span
    (by dsimp [t];omega) (by rw [dim,show n-t=d by dsimp [t];omega]))
  have large : 3<effective G := Nat.lt_of_not_ge fun small ↦ nz (spanningSingularCubic_zero hom prime span sing small)
  constructor
  · by_contra! short
    have ht : t=0 ∨ t=1 ∨ t=2 := by dsimp [t];omega
    rcases ht with h|h|h <;> rw [h] at bound <;> omega
  · intro eq
    rwa [show t=3 by dsimp [t];omega] at bound

/-- A spanning singular component of ambient codimension three is
stable under every translation by a vertex vector of the cubic. -/
theorem singularSpanning_vertexTranslations (hilbert : Claim.quadraticIdealOfSpan) {G : Poly k n}
    (hom : G.IsHomogeneous 3) (nz : G≠0) {S : Set (Vec k n)} (cone : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤) (sing : S⊆singularCone G)
    {d : ℕ} (dim : affineDim S=d) (codim : d+3=n) :
    ∀ v∈vertex G, ∀ x∈S, x+v∈S := by
  obtain ⟨g,L,onto,ker,rep⟩ := effective_presentation_with_kernel G rfl
  let Y := L '' S
  let I := vanishingIdeal k Y
  let Z := zeroLocus k I
  let T := L ⁻¹' Z
  have idZ : vanishingIdeal k Z=I := (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le Y)).antisymm
    (le_vanishingIdeal_zeroLocus _)
  have mapI : I=(vanishingIdeal k S).comap (linearPullback L).toRingHom := by
    ext p
    exact ⟨fun hp x hx ↦ (eval_linearPullback L x p).trans (hp _ ⟨x,hx,rfl⟩),
      fun hp _ ⟨x,hx,eq⟩ ↦ eq ▸ (eval_linearPullback L x p).symm.trans (hp x hx)⟩
  have primeZ : (vanishingIdeal k Z).IsPrime := by rw [idZ,mapI]; exact prime.comap _
  have primeT := prime_surjection_preimage L onto primeZ
  have inside : S⊆T := fun x hx ↦ zeroLocus_vanishingIdeal_le Y ⟨x,hx,rfl⟩
  have top : Submodule.span k T=⊤ := top_unique (span ▸ Submodule.span_mono inside)
  have coneZ : closedCone Z := by
    refine ⟨by rw [algebraicSet,idZ],?_⟩
    intro a y hy p hp
    let scale : Vec k (effective G) →ₗ[k] Vec k (effective G) := a • LinearMap.id
    have eq : linearPullback scale p∈I := by
      rintro _ ⟨x,hx,rfl⟩
      exact (eval_linearPullback scale (L x) p).trans (hp _ ⟨a • x,cone.2 a x hx,L.map_smul a x⟩)
    exact (eval_linearPullback scale y p).symm.trans (hy _ eq)
  have sg : Y⊆singularCone g := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Set.ext_iff.mp (singularCone_surjectivePullback L onto g) x).mp (rep ▸ sing hx)
  have sgZ : Z⊆singularCone g := fun x hx ↦
    ⟨hx g (fun y hy ↦ (sg hy).1),fun i ↦ hx (pderiv i g) (fun y hy ↦ (sg hy).2 i)⟩
  have sgT : T⊆singularCone G := by
    rw [show singularCone G=L ⁻¹' singularCone g from (congrArg singularCone rep).trans
      (singularCone_surjectivePullback L onto g)]
    exact Set.preimage_mono sgZ
  obtain ⟨e,_,size,_⟩ := @independent_projective_coordinates k _ n (vanishingIdeal k T) primeT
  have upper := (singularSpanning_dimension hilbert hom nz (closedCone_preimage L coneZ) primeT top sgT size).1
  have eq := closedSet_eq_of_topDimension inside cone.1 primeT dim (by
    rw [show affineDim T=e from size];exact_mod_cast (show e≤d by omega))
  intro v hv x hx
  have kv : L v=0 := (Set.ext_iff.mp ker v).mpr hv
  change x+v∈S
  rw [eq]
  change L (x+v)∈Z
  rw [map_add,kv,add_zero]
  exact inside hx

end DimensionGrowth
