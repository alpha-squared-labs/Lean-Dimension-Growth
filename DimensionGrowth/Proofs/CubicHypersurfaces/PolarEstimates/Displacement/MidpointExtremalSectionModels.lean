/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGaussExtremalModels
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanGradient
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents

import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The geometric trichotomy for an extremal integral hyperplane section in the polar pencil
estimates in singular codimension four. All cuts, models and forms are made over the given
algebraically closed field, including in effective rank seven. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- A cubic section in m=b+5 variables with affine singular dimension
b+2 has at most six effective variables, a maximal linear singular
space with at least four independent ternary quadratic outputs, or
a proper quadric component of codimension one in a codimension-two
span. In the latter case the normal flag has transverse rank at least
three. The model and flag live in the original section coordinates. -/
theorem midpointExtremalSection_models (hilbert : Claim.quadraticIdealOfSpan)
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {m b : ℕ} {G : Poly k m}
    (hom : G.IsHomogeneous 3) (irr : Irreducible G)
    (dim : affineDim (singularCone G)=(b+2:ℕ)) (width : m=b+5) :
    effective G≤6 ∨
      (∃ S : Submodule k (Vec k m),maxSingularComponent G (S : Set _) ∧ finrank k S+3=m ∧
        ∃ f,∃ M : NormalForms k 3 f,4≤f ∧ M.hasModel G) ∨
      (∃ (Z : Set (Vec k m)) (A H : Submodule k (Vec k m)) (R : ℕ),
        maxSingularComponent G Z ∧ finrank k (Submodule.span k Z)+2=m ∧ 3≤R ∧
        normalFlag G A (Submodule.span k Z) H R ∧ ∃ q : Poly k m,q.IsHomogeneous 2 ∧
          Z≠(Submodule.span k Z : Set _) ∧ Z={x | x∈Submodule.span k Z ∧ eval x q=0}) := by
  by_cases low : effective G≤6
  · exact Or.inl low
  right
  obtain ⟨Z,comp⟩ := cubic_maxSingularComponent G hom
  let S := Submodule.span k Z
  rcases cubicExtremalSingular_componentModels hilbert hom irr dim (by omega) (lt_of_not_ge low) comp with
    ⟨size,inside,f,M,large,model⟩ | ⟨size,A,H,R,large,flag⟩
  · left
    have ds : finrank k S=b+2 := by change finrank k (Submodule.span k Z)=_; omega
    have closed : closedCone (S : Set (Vec k m)) := ⟨subspace_zeroLocus S,fun a x hx ↦ S.smul_mem a hx⟩
    have prime := (subspaceIdeal_dimension S (d:=b+1) ds).1.2.1
    have maximal : maxSingularComponent G (S : Set (Vec k m)) :=
      ⟨closed,prime,inside,by rw [subspace_affineDim,ds,dim]⟩
    exact ⟨S,maximal,size,f,M,large,model⟩
  · right
    have codim : (b+2)+1=finrank k (Submodule.span k Z) := by omega
    obtain ⟨i,_,_,⟨x,hx,nonzero⟩,_,_,cut⟩ := singularSpan_gradientLine G hom Z comp dim codim
    refine ⟨Z,A,H,R,comp,size,large,flag,pderiv i G,hom.pderiv,?_,cut⟩
    intro fills
    exact nonzero ((comp.2.2.1 (fills.symm ▸ hx)).2 i)

end DimensionGrowth
