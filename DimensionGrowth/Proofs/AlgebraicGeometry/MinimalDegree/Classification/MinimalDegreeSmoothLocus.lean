/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeQuadrics
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeVertexFree
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.General.AmbientSmoothCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientSpanDegreeBound
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars

/-! The singular locus of a nonlinear integral nondegenerate variety of minimal
degree is precisely its translation vertex. This reduces the embedded
Del Pezzo–Bertini classification to the smooth case. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n d δ : ℕ}

/-- Every quadratic equation gives one of the equations for the tangent space. -/
theorem coneQuadrics_tangent_bound (S : Set (Vec k n)) (p : Vec k n) :
    finrank k ((polarEvaluation p).domRestrict (coneQuadrics S)).range +
      finrank k (curveConeTangent (vanishingIdeal k S) p) ≤ n := by
  let R := ((polarEvaluation p).domRestrict (coneQuadrics S)).range
  have sub : curveConeTangent (vanishingIdeal k S) p ≤ coordinateAnnihilator R := by
    intro v hv
    apply (mem_coordinateAnnihilator _ _).mpr
    rintro _ ⟨q,rfl⟩
    exact (eval_polar_eq_dot_gradient q.val v p).symm.trans
      ((mem_curveConeTangent ..).mp hv q.val q.property.2)
  exact (Nat.add_le_add_left (Submodule.finrank_mono sub) (finrank k R)).trans_eq
    (coordinateAnnihilator_rank R)

/-- Each point of a spanning cone gives a line through any translation
vertex. Their directions span the entire ambient tangent space there. -/
theorem spanningCone_tangent_at_vertex [Infinite k] {S : Set (Vec k n)}
    (closed : closedCone S) (span : Submodule.span k S=⊤) (p : Vec k n)
    (vertex : ∀ a : k,∀ x∈S,x+a • p∈S) :
    curveConeTangent (vanishingIdeal k S) p=⊤ := by
  apply top_unique
  rw [←span]
  apply Submodule.span_le.mpr
  intro x hx
  apply (mem_curveConeTangent ..).mpr
  intro F hF
  obtain ⟨g,val,diff⟩ := affineLine_polar_evaluation F p x
  have zero : g=0 := Polynomial.funext fun t ↦ (val t).trans <| (hF _ (show p+t • x∈S by
    simpa [add_comm] using vertex 1 (t • x) (closed.2 t x hx))).trans (by simp)
  simpa [zero] using (diff 0).symm

variable [IsAlgClosed k] [CharZero k]

/-- Away from the vertex the tangent dimension of the affine cone is
one greater than the projective dimension. -/
theorem minimalDegree_nonvertex_tangent {S : Set (Vec k n)} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (degree : coneDegree S d δ) (ambient : d+δ=n) (nonlinear : 2≤δ)
    {p : Vec k n} (on : p∈S) (nonvertex : ∃ x∈S,∃ a : k,x+a • p∉S) :
    finrank k (curveConeTangent (vanishingIdeal k S) p)=d+1 := by
  obtain ⟨c,rfl⟩ : ∃ c,δ=c+2 := ⟨δ-2,by omega⟩
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  have rank := minimalDegree_nonvertex_polarRank closed prime span degree (by omega) p on nonvertex
  have projective := spanningCone_projectiveIdeal closed prime span (by omega)
  have lower := primeSet_tangent_lower prime (d:=d+1) (coneDimension_of_dimDegree _ projective degree) on
  have upper := coneQuadrics_tangent_bound S p
  omega

/-- The singular locus in the given embedding, including the origin of
the affine cone, is exactly the translation vertex. -/
theorem minimalDegree_singular_iff_vertex {S : Set (Vec k n)} (closed : closedCone S)
    (prime : (vanishingIdeal k S).IsPrime) (span : Submodule.span k S=⊤)
    (degree : coneDegree S d δ) (ambient : d+δ=n) (nonlinear : 2≤δ)
    {p : Vec k n} (on : p∈S) :
    d+1<finrank k (curveConeTangent (vanishingIdeal k S) p) ↔
      ∀ a : k,∀ x∈S,x+a • p∈S := by
  constructor
  · intro singular a x hx
    by_contra miss
    have regular := minimalDegree_nonvertex_tangent closed prime span degree ambient nonlinear on
      ⟨x,hx,a,miss⟩
    omega
  · intro vertex
    rw [spanningCone_tangent_at_vertex closed span p vertex,finrank_top,finrank_fin_fun]
    omega

/-- It suffices to classify smooth projective varieties of dimension at
least two and degree at least four in their original embedding. -/
theorem minimalDegree_of_smoothClassification
    (core : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n d δ : ℕ) (S : Set (Vec k n)),
      closedCone S → (vanishingIdeal k S).IsPrime → Submodule.span k S=⊤ → coneDegree S d δ →
      d+δ=n → 2≤d → 4≤δ → (∀ p∈S,p≠0 →
        finrank k (curveConeTangent (vanishingIdeal k S) p)=d+1) → scroll S ∨ veroneseCone S) :
    Claim.minimalDegree := by
  apply minimalDegree_of_vertexFreeClassification
  intro k _ _ _ n d δ S closed prime span degree ambient dim high vertexFree
  apply core k n d δ S closed prime span degree ambient dim high
  intro p on nz
  apply minimalDegree_nonvertex_tangent closed prime span degree ambient (by omega) on
  by_contra! moves
  exact nz (vertexFree p (fun a x hx ↦ moves x hx a))

end DimensionGrowth
