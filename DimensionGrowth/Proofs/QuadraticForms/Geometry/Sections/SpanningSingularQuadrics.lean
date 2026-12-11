/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Reductions
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! The quadratic ideal of a spanning singular component bounds the
number of effective variables of the cubic in its original coordinates. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

@[expose] def coneQuadrics {k : Type} [Field k] {n : ℕ} (S : Set (Vec k n)) :
    Submodule k (Poly k n) :=
  homogeneousSubmodule (Fin n) k 2 ⊓ (vanishingIdeal k S).restrictScalars k

instance {k : Type} [Field k] {n : ℕ} (S : Set (Vec k n)) :
    Module.Finite k (coneQuadrics S) :=
  Submodule.finiteDimensional_of_le (inf_le_left (b := (vanishingIdeal k S).restrictScalars k))

/-- Each first partial of the cubic is a quadratic equation of its
singular locus. Extension to the geometric field preserves their rank. -/
theorem effective_le_componentQuadrics {K : Type} [Field K] {n : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) {S : Set (Vec (Alg K) n)} (sing : S ⊆ singularCone (geometric F)) :
    effective F ≤ finrank (Alg K) (coneQuadrics S) := by
  rw [← effective_baseChange (E := Alg K) F]
  apply Submodule.finrank_mono (Submodule.span_le.mpr ?_ : _ ≤ coneQuadrics S)
  rintro _ ⟨i,rfl⟩
  exact ⟨(hom.map _).pderiv,fun x hx ↦ (sing hx).2 i⟩

/-- For a spanning singular component of codimension two inside a cubic,
the ambient codimension is three. The quadratic ideal bound at t=3
therefore gives at most six effective variables. -/
theorem quadraticIdealOfSpan_of_quadrics
    (bound : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n t : ℕ) (S : Set (Vec k n)),
      closedCone S → (vanishingIdeal k S).IsPrime → Submodule.span k S = ⊤ →
      t ≤ n → affineDim S = ↑(n-t) → finrank k (coneQuadrics S) ≤ t*(t+1)/2) :
    Claim.quadraticIdealOfSpan := by
  refine ⟨bound,?_⟩
  rintro K _ _ n F geo ⟨d,dimension,width⟩ ⟨S,component,full⟩
  have span : Submodule.span (Alg K) S = ⊤ := Submodule.eq_top_of_finrank_eq (by
    simpa [finrank_fin_fun] using full)
  have dim : affineDim S = ↑(n-3) := (component.2.2.2.trans dimension).trans
    (congrArg _ (show d=n-3 by omega))
  exact (effective_le_componentQuadrics geo.1 component.2.2.1).trans
    (bound (Alg K) n 3 S component.1 component.2.1 span (by omega) dim)

end DimensionGrowth
