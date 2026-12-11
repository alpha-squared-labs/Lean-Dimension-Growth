/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoPencil
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanInduction
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Algebra.MvPolynomial.Funext

/-! Descent to the effective cubic and the codimension-two span
estimate. A maximal singular component descends along the actual
linear quotient, so the geometric pencil presents the original cubic. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The rank-three pencil has exactly two fewer fibre coordinates
than the effective dimension, independently of the original vertex. -/
theorem codimensionTwoSpan_pencilCase (hilbert : Claim.quadraticIdealOfSpan)
    {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (geo : geoForm 3 F) (codim : singularCodim F 3) (span : spanCase F 2) :
    ∃ m, pencilCase F m (fun _ ↦ True) := by
  let k := Alg K
  let s := effective F
  obtain ⟨G,L,onto,values⟩ := effective_presentation (s:=s) F rfl
  have ground : F = linearPullback L G := MvPolynomial.funext fun x ↦
    (values x).trans (eval_linearPullback L x G).symm
  let π := (L.toMatrix'.map (algebraMap K k)).mulVecLin
  have eq : geometric F = linearPullback π (geometric G) := ground ▸ linearPullback_baseChange _ L G
  have sur := geometricQuotient_surjective L onto
  have total := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
  obtain ⟨Z,component,width⟩ := span
  rw [eq] at component
  obtain ⟨base,saturated⟩ := maxSingularComponent_image π sur (geometric G) component
  have origin : (0 : Vec k s) ∈ π '' Z := by
    obtain ⟨z,hz⟩ := Set.ne_empty_iff_nonempty.mp (show π '' Z ≠ ∅ from
      fun empty ↦ base.2.1.ne_top (empty ▸ vanishingIdeal_empty))
    simpa using base.1.2 0 z hz
  have rank := (span_preimage_surjection π sur origin).2
  rw [saturated] at rank
  let m := finrank k (Submodule.span k (π '' Z))
  have effectiveWidth : m+2=s := by
    change finrank k (Submodule.span k Z)+2=n at width
    change finrank k (Submodule.span k Z)=m+finrank k π.ker at rank
    omega
  obtain ⟨d,dim,num⟩ := (singularCodim_surjectiveQuotient_of_pullback L onto ground 3).mp codim
  have hom : (geometric G).IsHomogeneous 3 := (surjectiveQuotient_geoForm L onto geo values).1.map _
  obtain ⟨P,⟨R,rs,model⟩,minrank⟩ := codimensionTwoSpan_geometricPencil hilbert hom base dim
    (by omega) effectiveWidth
  refine ⟨m,P,effectiveWidth.symm,⟨R.comp π,rs.comp sur,fun x ↦ ?_⟩,minrank,trivial⟩
  exact ((eq ▸ eval_linearPullback π x (geometric G)) : eval x (geometric F) = _).trans (model (π x))

/-- The codimension-two span bound at effective rank at least nine uses the uniform moving-radical
estimate for pencils of width at least seven. -/
theorem largeCodimensionTwoSpan_fromNormalPencil (hilbert : Claim.quadraticIdealOfSpan)
    (moving : Claim.movingRadicals) : Claim.largeCodimensionTwoSpan := by
  intro K _ _ n
  apply (moving K n).1.monoFamily
  rintro F B geo ⟨large,codim,span⟩
  obtain ⟨m,P,width,model,rank,_⟩ := codimensionTwoSpan_pencilCase hilbert geo codim span
  exact ⟨m,by omega,P,width,model,rank,trivial⟩

end DimensionGrowth
