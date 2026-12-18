/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedHigherDegreeHypersurfaceBounds
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointCubicProjection
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ParameterSurfaceHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSingularSpaces
import DimensionGrowth.Proofs.Algebra.Polynomials.DegreeOneSubspace
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionSeparation

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointComponentHeights
public import DimensionGrowth.Sharp.ShiftSection
public import DimensionGrowth.Sharp.ShiftPolarPair
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientSpanDegreeBound
import Mathlib.RingTheory.Nullstellensatz
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarDisplacementStrata
import Mathlib.Tactic

/-! Exact endpoint. Adapted from MidpointComponentHeights. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpShift


def Claim.sharpShiftDegree : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n b : ℕ) (F : Poly K n), 10 ≤ n → n=b+6 →
    geoForm 3 F → singularCodim F 4 → n-effective F<b →
    ∀ (P : Ideal (Poly (Alg K) n)) (δ : ℕ),
      vanishingIdeal (Alg K) (exceptionalT (geometric F) b) ≤ P → IsProjectiveIdeal P →
      DimDegree P (n-3) δ → 0 < δ → δ = 3

theorem Result.sharpShiftDegree : Claim.sharpShiftDegree := by
  intro K _ _ n b F hn ambient geo cod small P δ below hp deg pos
  let k := Alg K
  let W := zeroLocus k P
  have eq : vanishingIdeal k W = P := (vanishingIdeal_zeroLocus_eq_radical P).trans hp.2.1.radical
  have dim : affineDim W=↑(n-2) := by
    rw [affineDim,eq,coneDimension_of_dimDegree _ hp deg]
    congr 1
    omega
  have comp : topComponent (exceptionalT (geometric F) b) W (n-2) :=
    ⟨by unfold algebraicSet; rw [eq],by rw [eq]; exact hp.2.1,dim,zeroLocus_anti_mono below⟩
  have cone : coneDegree W (n-3) δ := by rw [coneDegree,eq]; exact deg
  by_cases full : Submodule.span k W=⊤
  · have lo : 2+1 ≤ δ := spanningProjective_degree_ge_codimension P hp deg full (by omega)
    have image := exceptionalMidpoint_componentGradient codimFourShifts_geometry hn ambient geo cod small comp
    have sing : dimAtMost (singularCone (geometric F)) (b+1:ℕ) := by
      obtain ⟨e,dimE,ar⟩ := cod
      exact Or.inr ⟨e,dimE,by omega⟩
    have mem : geometric F ∈ P := below (show geometric F ∈ vanishingIdeal k
      (exceptionalT (geometric F) b) from fun _ h ↦ h.1)
    have hom : (geometric F).IsHomogeneous 3 := geo.1.map _
    obtain ⟨J,_,size,van⟩ := fixedSingularBranch hom ambient sing P hp.2.1 mem dim image
    have sv : n-effective (geometric F) < b := by rwa [show effective (geometric F) = effective F from effective_baseChange F]
    obtain ⟨Q,R,hq,hr,mq,mr,nq,nd⟩ := independentPolars hom sv P J size van
    have irr := quadric_irreducible_in_nondegenerate_ideal P hp (noLinear P full) mq hq nq
    exact le_antisymm (sharpQuadricPair k n (n-3) δ (by omega) P Q R (geometric F) 3 hp deg
      hq hr irr nd mq mr hom mem (avoidPair geo.1 cod ambient hq hr)) lo
  · have two := exceptionalMidpoint_topDegree_ge_two ambient geo.1 cod P hp pos deg below
    have hyp := nonspan two (by omega) dim cone full
    have three := hyperplaneDegree (d:=n-3) geo.1 cod ambient (by omega) comp hyp
    exact le_antisymm (degree_le_of_ideal_le le_rfl three cone) (degree_le_of_ideal_le le_rfl cone three)

end DimensionGrowth
