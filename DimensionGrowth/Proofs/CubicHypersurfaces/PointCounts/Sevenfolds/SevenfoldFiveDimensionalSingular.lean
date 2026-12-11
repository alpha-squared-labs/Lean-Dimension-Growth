/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicGaussHessianRank
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.TransverseSectionHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! The five-dimensional projective singular component in the cubic sevenfold classification.
The Hessian comparison excludes all the quadric flags at the same
Gauss dimension. The surviving linear component has at least five
independent ternary quadratic outputs over the algebraic closure. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- For an integral cubic sevenfold with at least eight effective
variables, small Gauss image and affine singular dimension six,
the singular-space alternative in `Claim.sevenfoldRecognition` always occurs. -/
theorem sevenfold_fiveDimensionalSingular_normal (hilbert : Claim.quadraticIdealOfSpan)
    {K : Type} [Field K] [CharZero K] {F : Poly K 9} (geo : geoForm 3 F) (large : 8≤effective F)
    (image : affineDim (gaussCone (geometric F))≤5) (sing : affineDim (singularCone (geometric F))=6) :
    withNormal F 3 (fun f _ ↦ 5≤f) := by
  have cod : singularCodim F 2 := ⟨6,by simpa using sing,by decide⟩
  rcases codimTwo_componentCases hilbert geo cod with low | linear | ⟨Z,A,H,R,_,width,three,flag⟩
  · omega
  · exact linear
  have hom := geo.1.map (algebraMap K (Alg K))
  have on := cubicGaussImage_hessianRank hom geo.2 (dimAtMost_of_affineDim_le _ (d:=5) image)
  obtain ⟨rfl,_,_,_⟩ := sevenfold_quadricFlag_onlyRankSix hom geo.2 flag width three
    ((effective_baseChange (E:=Alg K) F).symm ▸ large) on
  obtain ⟨x,hx,_,seven⟩ := normalFlag_onCubic_hessianRankGain hom geo.2 flag (by decide)
  have six := on x hx
  omega

end DimensionGrowth
