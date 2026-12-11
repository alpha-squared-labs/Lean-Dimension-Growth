/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointComponentGauss
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointExtremalSectionModels
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGaussHessianRank
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSectionHessianRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian

/-! The exceptional cubic sections of the polar pencil estimates in singular codimension four in their actual
hyperplane coordinates. Only ranks on the cubic itself enter the
exclusion of the two possible large effective models. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- In the extremal singular dimension, a cubic with Gauss cone of dimension
at most three has at most six effective variables. -/
theorem midpointExtremalSection_smallGaussEffective (hilbert : Claim.quadraticIdealOfSpan)
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {m b : ℕ} {G : Poly k m}
    (width : m=b+5) (hom : G.IsHomogeneous 3) (irr : Irreducible G)
    (dim : affineDim (singularCone G)=(b+2:ℕ)) (gauss : dimAtMost (gaussCone G) 3) : effective G≤6 := by
  have rank (x : Vec k m) (on : eval x G=0) : (hessian G x).rank≤4 := cubicGaussImage_hessianRank hom irr gauss x on
  rcases midpointExtremalSection_models hilbert hom irr dim width with small | ⟨_,_,_,f,M,large,model⟩ |
    ⟨_,_,_,_,_,codim,high,flag,_⟩
  · exact small
  · obtain ⟨x,on,r⟩ := fourTernaryModel_sectionHessian hom M large model
    exact False.elim ((by decide : ¬6≤4) (r.trans (rank x on)))
  · exact normalFlag_sectionHessian_effective_le_six hom irr flag codim high rank

/-- The scroll and the hyperplane section with at most six effective
variables exhaust the cubic top components of the midpoint locus. -/
theorem topShiftComponents_of_smallGaussSections
    (cuts : Claim.codimFourShifts) (hilbert : Claim.quadraticIdealOfSpan) (minimal : Claim.minimalDegree) :
    Claim.topShiftComponents := by
  apply topShiftComponents_of_extremalSections cuts minimal
  intro k _ _ _ m b G width hom irr dim gauss
  exact midpointExtremalSection_smallGaussEffective hilbert width hom irr dim gauss

end DimensionGrowth
