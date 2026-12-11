/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseSchemeBoundary

/-! The union of all marked charts, as one open subscheme of the original
affine closure, and the reduced closed immersion of its exact complement. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth

/-- The union keeps precisely the principal opens of the marked components.
The dimension bound holds for the scheme itself, including nonclosed points. -/
theorem FourierPhaseSchemeBoundary.openUnion {k : Type} [Field k] [Fintype k] {n e : ℕ}
    {S : Set (Vec (Alg k) n)} {dim : affineDim S = ↑(e+1)}
    {y : {C | topComponent S C (e+1)} → Fin (e+1) → Poly (Alg k) n}
    {g : {C | topComponent S C (e+1)} → Poly (Alg k) (e+1)}
    (B : FourierPhaseSchemeBoundary S dim y g) :
    let K := Alg k
    let I := vanishingIdeal K S
    let V := Spec (.of (Poly K n ⧸ I))
    ∃ (O : V.Opens) (Z : Scheme.{0}) (i : Z ⟶ V), IsClosedImmersion i ∧
      Set.range i = (Set.range O.ι)ᶜ ∧ topologicalKrullDim Z ≤ e ∧
      (Set.range O.ι = ⋃ C : {C | topComponent S C (e+1)},
        let J := vanishingIdeal K C.val
        let q := Ideal.Quotient.mkₐ K J
        let w := aeval (R := K) (q ∘ y C) (g C)
        Set.range (Spec.algebraMap (Poly K n ⧸ J) (Localization.Away w) ≫
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (topComponent_minimalPrime dim C.property).le)))) := by
  intro K I V
  obtain ⟨a,charts,bound⟩ := B
  let D := I ⊔ Ideal.span (Set.range a)
  let f := Ideal.Quotient.factor (show I ≤ D.radical from le_sup_left.trans Ideal.le_radical)
  let O : V.Opens := ⨆ C, PrimeSpectrum.basicOpen (Ideal.Quotient.mk I (a C))
  let i := Spec.map (CommRingCat.ofHom f)
  obtain ⟨closed,comp⟩ := phaseBoundary_reducedClosedImmersion I a
  have rangeO : Set.range O.ι = ⋃ C, (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I (a C)) :
      Set (PrimeSpectrum (Poly K n ⧸ I))) := by
    rw [Scheme.Opens.range_ι]
    exact TopologicalSpace.Opens.coe_iSup _
  refine ⟨O,Spec (.of (Poly K n ⧸ D.radical)),i,closed,rangeO.symm ▸ comp,?_,?_⟩
  · exact ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (Poly K n ⧸ D.radical)).trans_le bound.2)
  · rw [rangeO]
    exact Set.iUnion_congr fun C ↦ (charts C).2.symm

end DimensionGrowth
