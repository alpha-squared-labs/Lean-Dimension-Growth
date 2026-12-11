/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenMapCanonicalCut
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiMarkedInterior

/-! Two constructible masks which agree outside a small geometric set
have identical canonical cut trees on every open chart avoiding its closure. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth.EndpointOrthogonality
open Deligne BettiPhaseGraph CurveMarkedIdeal FourierConstructibleCurve
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] {m : ℕ}
local notation "A" => Spec (.of (Poly K m))

private theorem cutMaskModel (S : Set (Vec K m)) (cx : ∃ b, complexity S b) :
    ∃ W : Set (A), IsConstructible W ∧ ∀ x : Vec K m, parameterPoint (aeval x)∈W ↔ x∈S := by
  obtain ⟨w,zs,_,_,sub,_,rule⟩ := boundedZeroPatterns cx.choose_spec
  exact ⟨polynomialPatternLocus w zs,polynomialPatternLocus_constructible w zs sub,fun x ↦ by rw [rule x];rfl⟩

/-- Agreement is measured on geometric coordinate points. The comparison
holds on the actual space of primes at each depth of the canonical selector. -/
theorem canonicalCuts_agree_away (S T Z : Set (Vec K m)) (cx : ∃ b, complexity S b) (cy : ∃ b, complexity T b)
    (agree : ∀ x∉Z, x∈S ↔ x∈T) {Y : Scheme.{0}} (g : Y ⟶ A) (opn : IsOpenMap g)
    (away : ∀ y, g y ∉ PrimeSpectrum.zeroLocus (vanishingIdeal K Z : Set (Poly K m))) (d : ℕ) :
    (canonicalSupportCut K S d).pull g=(canonicalSupportCut K T d).pull g := by
  obtain ⟨V,cv,pv⟩ := cutMaskModel S cx
  obtain ⟨W,cw,pw⟩ := cutMaskModel T cy
  let O := (PrimeSpectrum.zeroLocus (vanishingIdeal K Z : Set (Poly K m)))ᶜ
  have co : IsConstructible O := (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  have ab (x : Vec K m) (outside : parameterPoint (aeval x)∈O) : x∉Z := by
    intro hx
    apply outside
    intro P hp
    exact hp x hx
  have same (y : A) (hy : y∈O) : y∈V ↔ y∈W := by
    constructor
    · intro vi
      by_contra off
      obtain ⟨x,⟨hx,ox⟩,no⟩ := closedWitness ((cv.inter co).sdiff cw) ⟨y,⟨vi,hy⟩,off⟩
      exact no ((pw x).mpr ((agree x (ab x ox)).mp ((pv x).mp hx)))
    · intro wi
      by_contra off
      obtain ⟨x,⟨hx,ox⟩,no⟩ := closedWitness ((cw.inter co).sdiff cv) ⟨y,⟨wi,hy⟩,off⟩
      exact no ((pv x).mpr ((agree x (ab x ox)).mpr ((pw x).mp hx)))
  have eq : g ⁻¹' V = g ⁻¹' W := Set.ext fun y ↦ same (g y) (away y)
  rw [canonicalSupportCut_eq_scheme S V cv pv,canonicalSupportCut_eq_scheme T W cw pw,
    schemeSupportCut_pull g opn,schemeSupportCut_pull g opn,eq]

end DimensionGrowth.EndpointOrthogonality
