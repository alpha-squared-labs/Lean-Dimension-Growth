/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishingModels
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishingTransfer
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiSmoothCoverCompact

/-! The geometric affine vanishing bounds for the actual order towers. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 60000
set_option synthInstance.maxHeartbeats 3000
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] {A : Type} [CommRing A] [Nontrivial A] [Algebra L A]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [NeZero (2:Ω)] [Algebra L Ω] [Algebra Ω A] [Algebra.FiniteType Ω A]
    [PreconnectedSpace (Spec (.of A))] (r : A)
local notation "O" => ↥(characterOrder ι ψ)
local notation "baseMap" => Spec.algebraMap Ω A
variable (d : ℕ) [SmoothOfRelativeDimension d (Spec.algebraMap Ω A)]
    (C : TauCeti.Compactification (Spec.algebraMap Ω A)) (odd : ringChar k ≠ 2) (q : ℕ) (low : q < d)

include low odd in
/-- All positive and zero precisions of the compact Artin–Schreier system
on a preconnected smooth affine scheme vanish below its relative dimension. -/
theorem smoothAffine_orderTraceLevel_below (a : ℕᵒᵖ) :
    IsZero ((fourierCompactModuleFunctor C.j (O) q).obj ((orderTraceDiagram ι ψ L r).obj a)) := by
  let et := (ArtinSchreierTwist.finiteEtale_fibre L A r).1
  let B := ArtinSchreierTwist.Cover L r
  let p := Spec.algebraMap A B
  have : Module.Finite A B := Module.Finite.of_basis (ArtinSchreierTwist.finiteEtale_fibre L A r).2.some
  have : IsFinite p := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Etale p := (ArtinSchreierTwist.siteObject L r et).prop
  exact orderTraceLevel_of_binaryModels ι ψ L Ω r C q ((Algebra.ringChar_eq k L) ▸ odd)
    (fun J ↦ smoothEtaleCover_binaryCompactExt d p (baseMap) (EndpointOrthogonality.stacksCompactification J) q low) a

include low odd in
theorem smoothAffine_orderRank_below :
    orderSystemRank ι ψ C.j q (orderTraceDiagram ι ψ L r) = 0 := by
  apply orderSystemRank_zero_of_compactAnnihilator ι ψ _ _ q 1 (by decide)
  intro a
  rw [one_nsmul]
  exact (smoothAffine_orderTraceLevel_below ι ψ L Ω r d C odd q low a).eq_of_src _ _

end DimensionGrowth.BettiPhaseGraph
