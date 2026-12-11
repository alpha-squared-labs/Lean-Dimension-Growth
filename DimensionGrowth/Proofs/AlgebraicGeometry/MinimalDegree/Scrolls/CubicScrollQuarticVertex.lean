/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicMatrixVertex
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSingularCylinder
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricsThroughSpanningCone
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AmbientSpanDegreeBound
import TauCeti.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A quartic singular along a spanning cubic in codimension two uses at
most six coordinates. Its first polar in each translation direction is a
cubic singular on the same spanning component, hence vanishes identically. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {d : ℕ}

/-- The vertex translations of a spanning codimension-two cone in the
singular locus of a quartic are also vertex directions of the quartic. -/
theorem codimTwoQuartic_translationVertex {W : Set (Vec k (d+3))} (closed : closedCone W)
    (prime : (vanishingIdeal k W).IsPrime) (spans : Submodule.span k W=⊤) (dim : affineDim W=↑(d+1))
    {D : Poly k (d+3)} (quartic : D.IsHomogeneous 4) (cut : W⊆singularCone D)
    (U : Submodule k (Vec k (d+3))) (move : ∀ v∈U,∀ x∈W,x+v∈W) :
    ∀ v∈U,v∈vertex D := by
  intro v hv
  let G := polar D v
  have hom : G.IsHomogeneous 3 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [smul_eq_C_mul]
    exact (show (pderiv i D).IsHomogeneous 3 from quartic.pderiv).C_mul _
  change G=0
  by_contra nz
  have contains : W⊆singularCone G := by
    intro x hx
    let H := (k ∙ x) ⊔ U
    have plane : (H : Set (Vec k (d+3)))⊆W := by
      intro y hy
      obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hu
      exact move z hz _ (closed.2 s x hx)
    have vp : v∈H := (le_sup_right : U≤H) hv
    have xp : x∈H := (le_sup_left : k ∙ x≤H) (Submodule.mem_span_singleton_self x)
    refine ⟨polar_vanishes_on_subspace (fun y hy ↦ (cut (plane hy)).1) vp x xp,fun i ↦ ?_⟩
    have commute : pderiv i G=polar (pderiv i D) v := by
      simp only [G,polar,map_sum,smul_eq_C_mul,pderiv_C_mul]
      exact Finset.sum_congr rfl fun j _ ↦ congrArg (C (v j)*·) (pderiv_comm i j D)
    rw [commute]
    exact polar_vanishes_on_subspace (fun y hy ↦ (cut (plane hy)).2 i) vp x xp
  have impossible := (singularSpanning_dimension quadraticIdealOfSpan_bound hom nz closed prime spans contains dim).1
  omega

/-- The effective dimension bound is uniform in the ambient projective
dimension and needs only the degree-three branch of minimal degree. -/
theorem cubicScroll_singularQuartic_effective {W : Set (Vec k (d+3))} (closed : closedCone W)
    (prime : (vanishingIdeal k W).IsPrime) (spans : Submodule.span k W=⊤) (degree : coneDegree W d 3)
    {D : Poly k (d+3)} (quartic : D.IsHomogeneous 4) (cut : W⊆singularCone D) : effective D≤6 := by
  have projective := spanningCone_projectiveIdeal closed prime spans (by omega)
  have dim := coneDimension_of_dimDegree _ projective degree
  obtain ⟨U,width,stable⟩ := minimalCubic_vertexTranslations _ projective (by rw [closed.1]; exact spans) degree
  rw [closed.1] at stable
  have kernel := codimTwoQuartic_translationVertex closed prime spans dim quartic cut U stable
  let M := Fintype.linearCombination k (fun i ↦ pderiv i D)
  have sub : U≤M.ker := fun v hv ↦ kernel v hv
  have lower : finrank k U≤finrank k M.ker := Submodule.finrank_mono sub
  have sum : effective D+finrank k M.ker=d+3 := (vertex_kernel_rank D).2
  omega

end DimensionGrowth
