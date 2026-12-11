/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishingSigned
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishingComposition
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiAffineCoverVanishingSmoothAdditive

/-! The geometric affine vanishing bounds for the actual order towers. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 4000
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] {A : Type} [CommRing A] [Nontrivial A] [Algebra L A]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [NeZero (2:Ω)] [Algebra L Ω] [Algebra Ω A] [Algebra.FiniteType Ω A]
    [PreconnectedSpace (Spec (.of A))] (r : A)
local notation "O" => ↥(characterOrder ι ψ)
local notation "baseMap" => Spec.algebraMap Ω A
variable (d : ℕ) [SmoothOfRelativeDimension d (Spec.algebraMap Ω A)]
    (C : TauCeti.Compactification (Spec.algebraMap Ω A)) (odd : ringChar k ≠ 2) (q : ℕ) (low : q < d)

include low odd in
/-- The actual quadratic twist vanishes rationally below the same dimension.
The composite covering scheme may be disconnected. -/
theorem smoothAffine_signedOrderRank_below (u : A) (hu : IsUnit u) (et : Algebra.Etale A (KummerSign.Cover u)) :
    orderSystemRank ι ψ C.j q
      (orderTraceDiagram ι ψ L r ⋙ tensorCoefficientRight (KummerSign.signSheaf u et (O))) = 0 := by
  let B := KummerSign.Cover u
  let p := Spec.algebraMap A B
  have two : IsUnit (2:A) := by simpa only [map_ofNat] using (NeZero.ne (2:Ω)).isUnit.map (algebraMap Ω A)
  let basis := (KummerSign.cover_finiteEtale u hu two).2.some
  let : Nontrivial B := basis.repr.toEquiv.nontrivial
  have : Module.Finite A B := Module.Finite.of_basis basis
  have : IsFinite p := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Etale p := (KummerSign.siteObject u et).prop
  let s := algebraMap A B r
  let D := ArtinSchreierTwist.Cover L s
  let l := Spec.algebraMap B D
  have : Module.Finite B D := Module.Finite.of_basis (ArtinSchreierTwist.finiteEtale_fibre L B s).2.some
  have : IsFinite l := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Etale l := (ArtinSchreierTwist.siteObject L s (ArtinSchreierTwist.finiteEtale_fibre L B s).1).prop
  have comp : p ≫ (baseMap) = Spec.algebraMap Ω B := by
    unfold p Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq Ω A B).symm)
  apply signedOrderRank_of_binaryModels ι ψ L Ω r u hu et C odd q
  intro J
  exact smoothAffine_compositeCoverBinary d l p (baseMap) (Spec.algebraMap Ω B) comp J q low

end DimensionGrowth.BettiPhaseGraph
