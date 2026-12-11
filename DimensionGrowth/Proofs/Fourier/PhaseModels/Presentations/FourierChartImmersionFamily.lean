/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierChartUnionBoundary

/-! Pairwise disjointness on every prime of the original fibre closure. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace DimensionGrowth
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n e N : ℕ} {S : Set (Vec (Alg k) n)}
    (dim : affineDim S = ↑e)

/-- The actual morphism from the localized component into the full original
affine closure, keeping the given parameters of the phase chart. -/
abbrev fourierChartInClosure (C : {C | topComponent S C e}) (y : Fin e → Poly (Alg k) n) (g : Poly (Alg k) e) :=
  let J := vanishingIdeal (Alg k) C.val
  let q := Ideal.Quotient.mkₐ (Alg k) J
  Spec.algebraMap (Poly (Alg k) n ⧸ J) (Localization.Away (aeval (R := Alg k) (q ∘ y) g)) ≫
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (topComponent_minimalPrime dim C.property).le))

/-- The principal equation of one chart vanishes on the other marked
components, including all their nonclosed points. -/
theorem fourierChartInClosure_disjoint {P : Poly (Alg k) n}
    (y : {C | topComponent S C e} → Fin e → Poly (Alg k) n)
    (t : {C | topComponent S C e} → Fin e) (g : {C | topComponent S C e} → Poly (Alg k) e)
    (charts : ∀ C, FourierPhaseProjectionChartData S C.val P e N C.property.2.1 (y C) (t C) (g C)) :
    Pairwise (fun C B : {C | topComponent S C e} ↦
      Disjoint (Set.range (fourierChartInClosure dim C (y C) (g C)))
        (Set.range (fourierChartInClosure dim B (y B) (g B)))) := by
  intro C B ne
  obtain ⟨_,a,_,other,_,image⟩ := (charts C).ambientPrincipal dim C.property
  have ideals : vanishingIdeal (Alg k) B.val ≠ vanishingIdeal (Alg k) C.val := fun eq ↦ ne (Subtype.ext
    (C.property.1.symm.trans ((congrArg (zeroLocus (Alg k)) eq.symm).trans B.property.1)))
  have vanish := other _ (topComponent_minimalPrime dim B.property) ideals
  apply Set.disjoint_left.mpr
  rintro _ hc ⟨b,rfl⟩
  rw [show Set.range (fourierChartInClosure dim C (y C) (g C)) = _ from image] at hc
  apply hc
  change algebraMap _ _ (Ideal.Quotient.mk (vanishingIdeal (Alg k) B.val) a) ∈ b.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr vanish,map_zero]
  exact b.asIdeal.zero_mem

end DimensionGrowth
