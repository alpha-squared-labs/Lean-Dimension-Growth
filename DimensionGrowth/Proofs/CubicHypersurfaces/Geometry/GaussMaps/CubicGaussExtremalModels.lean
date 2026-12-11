/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoSpanRestriction
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpaceNormalModel
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoComponents
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.SpanningSingularQuadrics
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicLines
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import TauCeti.Algebra.MvPolynomial.PDeriv

import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! In a hyperplane section with affine singular dimension n−3,
the spanning and hyperplane-span alternatives already give the desired
effective-variable bound or a contradiction. The other two possibilities
are expressed in actual coordinates over the algebraically closed field. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n d : ℕ}

/-- Any maximal singular component of an integral cubic with singular
cone of ambient codimension three and at least seven effective variables
gives four independent ternary outputs, or a quadric flag of rank at
least three in a codimension-two span. -/
theorem cubicExtremalSingular_componentModels (hilbert : Claim.quadraticIdealOfSpan) {F : Poly k n} (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (dim : affineDim (singularCone F)=d) (ambient : n=d+3) (large : 6<effective F)
    {Z : Set (Vec k n)} (comp : maxSingularComponent F Z) :
    let S := Submodule.span k Z
    (finrank k S+3=n ∧ (S : Set _)⊆singularCone F ∧ ∃ f, ∃ M : NormalForms k 3 f,
      4≤f ∧ M.hasModel F) ∨
      (finrank k S+2=n ∧ ∃ (A H : Submodule k (Vec k n)) (R : ℕ), 3≤R ∧ normalFlag F A S H R) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  intro S
  have zdim := comp.2.2.2.trans dim
  have lower : d≤finrank k S := by
    have bound := affineDim_mono (Submodule.subset_span : Z⊆(S : Set _))
    rw [zdim,subspace_affineDim] at bound
    exact_mod_cast bound
  have upper : finrank k S≤m+1 := S.finrank_le.trans_eq (finrank_fin_fun k)
  have full : finrank k S≠m+1 := by
    intro eq
    have spans : S=⊤ := Submodule.eq_top_of_finrank_eq (eq.trans (finrank_fin_fun k).symm)
    have sub : Submodule.span k (Set.range fun i ↦ pderiv i F)≤coneQuadrics Z := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨hom.pderiv,fun x hx ↦ (comp.2.2.1 hx).2 i⟩
    have cap := hilbert.1 k (m+1) 3 Z comp.1 comp.2.1 spans (by omega)
      (zdim.trans (congrArg _ (show d=m+1-3 by omega)))
    have six : effective F≤6 := (Submodule.finrank_mono sub).trans cap
    omega
  have noHyper : finrank k S≠m := by
    intro rk
    obtain ⟨L,J,inv,rangeL,image,spans,dimension⟩ := spanCoordinates Z
    have vanish := codimensionTwoSpan_restriction hilbert hom comp dim
      L J inv image spans dimension (show d+2=finrank k S by omega)
    obtain ⟨x,hx,off⟩ := irreducibleCubic_properHyperplane F hom irr S rk
    obtain ⟨v,rfl⟩ := (show x∈L.range from rangeL.symm ▸ hx)
    exact off ((eval_linearPullback L v F).symm.trans (vanish ▸ map_zero _))
  by_cases flat : d=finrank k S
  · have incl := singularSpan_of_fullDimension comp.2.2.1 (zdim.trans (congrArg _ flat))
    obtain ⟨f,M,model,count⟩ := singularSpace_normalModel hom S (t:=3) (by omega) incl
    exact Or.inl ⟨by omega,incl,f,M,by omega,model⟩
  obtain ⟨A,H,R,rank,flag⟩ := singularComponent_normalFlag hom Z comp dim (show d+1=finrank k S by omega)
  exact Or.inr ⟨by omega,A,H,R,rank,flag⟩

end DimensionGrowth
