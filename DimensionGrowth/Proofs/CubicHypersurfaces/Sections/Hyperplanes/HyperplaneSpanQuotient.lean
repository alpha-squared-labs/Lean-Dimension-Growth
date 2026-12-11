/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanInduction
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import Mathlib.Algebra.MvPolynomial.Funext

/-! Passing to an effective presentation preserves the ambient codimension
of the span of each maximal geometric singular component. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

private theorem spanCodimension_cancel {a b r m n : ℕ} (whole : m+r=n) (span : a=b+r) (j : ℕ) :
    a+j=n ↔ b+j=m := by omega

theorem surjectiveQuotient_spanCase {K : Type} [Field K] [CharZero K] {n m : ℕ}
    {F : Poly K n} {G : Poly K m} (L : Vec K n →ₗ[K] Vec K m) (onto : Function.Surjective L)
    (values : ∀ x, eval x F = eval (L x) G) (j : ℕ) : spanCase F j ↔ spanCase G j := by
  let P := (L.toMatrix'.map (algebraMap K (Alg K))).mulVecLin
  have ground : F=linearPullback L G :=
    MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback L x G).symm
  have eq : geometric F=linearPullback P (geometric G) := ground ▸ linearPullback_baseChange _ L G
  have sur : Function.Surjective P := geometricQuotient_surjective L onto
  have total := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
  have origin {Z : Set (Vec (Alg K) m)} (component : maxSingularComponent (geometric G) Z) : 0∈Z := by
    obtain ⟨x,hx⟩ := Set.ne_empty_iff_nonempty.mp
      (show Z≠∅ from fun h ↦ component.2.1.ne_top (h ▸ vanishingIdeal_empty))
    simpa using component.1.2 0 x hx
  constructor
  · rintro ⟨W,component,width⟩
    rw [eq] at component
    obtain ⟨base,saturated⟩ := maxSingularComponent_image P sur (geometric G) component
    obtain ⟨_,rank⟩ := span_preimage_surjection P sur (origin base)
    rw [saturated] at rank
    exact ⟨P '' W,base,(spanCodimension_cancel total rank j).mp width⟩
  · rintro ⟨Z,component,width⟩
    obtain ⟨_,rank⟩ := span_preimage_surjection P sur (origin component)
    exact ⟨P ⁻¹' Z,eq ▸ maxSingularComponent_pullback P sur (geometric G) component,
      (spanCodimension_cancel total rank j).mpr width⟩

/-- The family for the vertex induction in the count when a maximal singular component spans a
hyperplane is intrinsic in every surjective presentation, including the base of the induction. -/
theorem hyperplaneSpan_effectivePresentation {K : Type} [Field K] [CharZero K] {n : ℕ}
    (F : Poly K n) (geo : geoForm 3 F) :
    (effective F=8 ∧ singularCodim F 3 ∧ spanCase F 1) ↔
      ∃ G : Poly K 8, (effective G=8 ∧ singularCodim G 3 ∧ spanCase G 1) ∧
        presents F (fun x ↦ eval x G) := by
  constructor
  · rintro ⟨rank,cod,span⟩
    obtain ⟨G,L,sur,values⟩ := effective_presentation F rank
    exact ⟨G,⟨(surjectiveQuotient_effective L sur values).symm.trans rank,
      ((surjectiveQuotient_singularGeometry L sur geo values).1 3).mp cod,
      (surjectiveQuotient_spanCase L sur values 1).mp span⟩,L,sur,values⟩
  · rintro ⟨G,⟨rank,cod,span⟩,L,sur,values⟩
    exact ⟨(surjectiveQuotient_effective L sur values).trans rank,
      ((surjectiveQuotient_singularGeometry L sur geo values).1 3).mpr cod,
      (surjectiveQuotient_spanCase L sur values 1).mpr span⟩

end DimensionGrowth
