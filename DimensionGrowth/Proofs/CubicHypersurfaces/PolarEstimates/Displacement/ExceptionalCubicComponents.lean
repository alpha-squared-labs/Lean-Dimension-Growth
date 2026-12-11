/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.MaximalGaussNormals
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.ScalarInvariantTopComponents
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Veronese.VeroneseConeCodimension
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.CubicScrollBlocks
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointDisplacementScaling
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDegree
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! Highest-dimensional cubic components of the original exceptional
displacements. A spanning component is a cubic scroll under MIN. A
nonspanning one spans a hyperplane, as dimension and degree exclude a
smaller span. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A nonspanning cubic in affine codimension two must span a hyperplane.
If its span had the same dimension, the surjection from the coordinate
ring of that linear space would bound the component's degree by one. -/
theorem nonspanningCodimTwoCubic_hyperplane {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
    {C : Set (Vec k n)} (hn : 3≤n) (dim : affineDim C=↑(n-2)) (degree : coneDegree C (n-3) 3)
    (proper : Submodule.span k C≠⊤) : finrank k (Submodule.span k C)=n-1 := by
  cases n with
  | zero => omega
  | succ m =>
    let U := Submodule.span k C
    have inc : C⊆(U : Set (Vec k (m+1))) := Submodule.subset_span
    have width := affineDim_mono inc
    rw [dim,subspace_affineDim] at width
    have le : m+1-2≤finrank k U := by exact_mod_cast width
    have high := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr proper)
    rw [finrank_top,finrank_fin_fun] at high
    change finrank k U < m+1 at high
    change finrank k U=m+1-1
    by_contra different
    have exactRank : finrank k U=(m+1-3)+1 := by omega
    have one := subspaceIdeal_degreeOne U exactRank
    have impossible : 3≤1 := degree_le_of_ideal_le (vanishingIdeal_anti_mono inc) one degree
    omega

/-- The hyperplane has an actual frame in the index convention of `Claim.topShiftComponents`. -/
theorem nonspanningCubic_hyperplaneFrame {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
    {C : Set (Vec k n)} (hn : 3≤n) (dim : affineDim C=↑(n-2)) (degree : coneDegree C (n-3) 3)
    (proper : Submodule.span k C≠⊤) :
    ∃ u : Fin (n-1) → Vec k n, LinearIndependent k u ∧ Submodule.span k (Set.range u)=Submodule.span k C := by
  let U := Submodule.span k C
  have rank : finrank k U=n-1 := nonspanningCodimTwoCubic_hyperplane hn dim degree proper
  let b := finBasisOfFinrankEq k U rank
  let u (i : Fin (n-1)) : Vec k n := (b i).val
  have li : LinearIndependent k u := b.linearIndependent.map' U.subtype U.ker_subtype
  refine ⟨u,li,Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (b i).property
  · change finrank k U≤finrank k (Submodule.span k (Set.range u))
    rw [finrank_span_eq_card li,Fintype.card_fin,rank]

/-- In characteristic zero and ambient dimension at least ten, `Claim.minimalDegree`
identifies a spanning cubic component of the exceptional displacement locus as a scroll. -/
theorem exceptionalMidpoint_spanningScroll (minimal : Claim.minimalDegree)
    {K : Type} [Field K] [CharZero K] {n b : ℕ} {F : Poly K n} (hn : 10≤n) (ambient : n=b+6)
    (geo : geoForm 3 F) (cod : singularCodim F 4) (vertexDim : n-effective F<b)
    {C : Set (Vec (Alg K) n)} (comp : topComponent (exceptionalT (geometric F) b) C (n-2))
    (degree : coneDegree C (n-3) 3) (span : Submodule.span (Alg K) C=⊤) : scroll C := by
  have size := exceptionalMidpoint_dimension hn ambient geo cod vertexDim
  have cone := scalarStable_topComponent_closedCone size
    (fun a nz x hx ↦ (exceptionalT_smul_iff (geo.1.map _) nz x b).mpr hx) comp
  exact spanningCodimTwoCubic_scroll minimal (by omega) cone comp.2.1 span comp.2.2.1 degree

/-- The spanning cubic has a vector vertex of dimension at least n−6,
so that its projective base has dimension at most three. -/
theorem exceptionalMidpoint_spanningScrollVertex (minimal : Claim.minimalDegree)
    {K : Type} [Field K] [CharZero K] {n b : ℕ} {F : Poly K n} (hn : 10≤n) (ambient : n=b+6)
    (geo : geoForm 3 F) (cod : singularCodim F 4) (vertexDim : n-effective F<b)
    {C : Set (Vec (Alg K) n)} (comp : topComponent (exceptionalT (geometric F) b) C (n-2))
    (degree : coneDegree C (n-3) 3) (span : Submodule.span (Alg K) C=⊤) :
    ∃ U : Submodule (Alg K) (Vec (Alg K) n), n≤finrank (Alg K) U+6 ∧
      ∀ v∈U, ∀ x∈C, x+v∈C :=
  codimTwoScroll_translationSpace (by omega) comp.2.2.1
    (exceptionalMidpoint_spanningScroll minimal hn ambient geo cod vertexDim comp degree span)

/-- After the dimension and spanning cases, only the effective-variable
bound for components whose span is actually a hyperplane remains. -/
theorem topShiftComponents_of_hyperplaneSections (cuts : Claim.codimFourShifts) (minimal : Claim.minimalDegree)
    (remaining : ∀ (K : Type) [Field K] [CharZero K] (n b : ℕ) (F : Poly K n), 10≤n → n=b+6 →
      geoForm 3 F → singularCodim F 4 → n-effective F<b → let G := geometric F
      ∀ C, topComponent (exceptionalT G b) C (n-2) → coneDegree C (n-3) 3 →
        finrank (Alg K) (Submodule.span (Alg K) C)=n-1 →
        ∃ u : Fin (n-1) → Vec (Alg K) n, LinearIndependent (Alg K) u ∧
          Submodule.span (Alg K) (Set.range u)=Submodule.span (Alg K) C ∧ effective (restricted G u)≤6) :
    Claim.topShiftComponents := by
  apply topShiftComponents_of_cubicClassification cuts
  intro K _ _ n b F hn ambient geo cod vertexDim G C comp degree
  by_cases span : Submodule.span (Alg K) C=⊤
  · exact Or.inl ⟨span,exceptionalMidpoint_spanningScroll minimal hn ambient geo cod vertexDim comp degree span⟩
  exact Or.inr (remaining K n b F hn ambient geo cod vertexDim C comp degree
    (nonspanningCodimTwoCubic_hyperplane (by omega) comp.2.2.1 degree span))

end DimensionGrowth
