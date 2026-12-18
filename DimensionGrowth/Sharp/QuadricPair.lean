/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectedComponent
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionComponents
public import DimensionGrowth.Sharp.PairHilbert
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.CompleteIntersectionPairs
import Mathlib.Tactic

/-! Exact endpoint. Adapted from AmbientProjectionComponents. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
attribute [local instance] MvPolynomial.gradedAlgebra


def Claim.sharpQuadricPair : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (n d δ : ℕ), n=d+3 →
    ∀ (P : Ideal (Poly k n)) (Q R g : Poly k n) (r : ℕ),
      IsProjectiveIdeal P → DimDegree P d δ →
      Q.IsHomogeneous 2 → R.IsHomogeneous 2 → Irreducible Q → ¬ Q ∣ R →
      Q ∈ P → R ∈ P → g.IsHomogeneous r → g ∈ P → g ∉ Ideal.span {Q,R} → δ ≤ 3

theorem Result.sharpQuadricPair : Claim.sharpQuadricPair := by
  intro k _ _ n d δ eq
  subst n
  intro P Q R g r proj deg hq hr irr nd qm rm hg gm out
  classical
  let I := Ideal.span ({Q,R} : Set (Poly k (d+3)))
  have sub : I ≤ P := Ideal.span_le.mpr (by rintro _ (rfl|rfl) <;> assumption)
  have di : DimDegree I d 4 := by
    dsimp only [I]
    rw [Ideal.span_insert]
    exact section_dimDegree (d:=d) (δ:=2) (r:=2) _ (projectiveIdeal_of_irreducibleForm hq irr (by decide))
      (hypersurface_dimDegree hq irr.ne_zero (by decide)) hr
      (fun h ↦ nd (Ideal.mem_span_singleton.mp h)) (by decide)
  have cop := irr.isRelPrime_iff_not_dvd.mpr nd
  have detect : detectedAtMinimalPrimes I := polynomialPair_detectedAtMinimalPrimes Q R irr.ne_zero cop
  have ex : ∃ J ∈ I.minimalPrimes, ∀ s, s*g ∈ I → s ∈ J := by
    by_contra! h
    exact out (detect g fun J hj ↦ by obtain ⟨s,hs,ns⟩ := h J hj; exact ⟨s,ns,hs⟩)
  obtain ⟨J,hj,test⟩ := ex
  have dim : affineDim (zeroLocus k J) = ↑(d+1) := by
    simpa using projectedPair_componentDimension irr cop J hj
  have homI : I.IsHomogeneous (homogeneousSubmodule (Fin (d+3)) k) := by
    apply Ideal.homogeneous_span
    rintro _ (rfl|rfl)
    · exact ⟨2,hq⟩
    · exact ⟨2,hr⟩
  have hom := homogeneous_minimal_prime homI hj
  have existsX : ∃ i, X i ∉ J := by
    by_contra! all
    have inc : zeroLocus k J ⊆ ((⊥ : Submodule k (Vec k (d+3))) : Set _) := by
      intro x hx
      change x = 0
      ext i
      simpa using hx _ (all i)
    have le := affineDim_mono inc
    rw [dim,subspace_affineDim,finrank_bot] at le
    have bad : d+1 ≤ 0 := by exact_mod_cast le
    omega
  have projective : IsProjectiveIdeal J :=
    ⟨fun _ h t ↦ homogeneousComponent_mem_of_mem hom h t,hj.isPrime,existsX⟩
  obtain ⟨f,b,pb,db⟩ := projectiveIdeal_has_dimDegree J projective
  let _ := hj.isPrime
  rw [affineDim,IsPrime.vanishingIdeal_zeroLocus,coneDimension_of_dimDegree _ projective db] at dim
  have : f+1 = d+1 := by exact_mod_cast dim
  have : f = d := by omega
  subst f
  have := SharpShift.degreePair I P J sub proj di deg db g hg gm test
  omega
end DimensionGrowth
