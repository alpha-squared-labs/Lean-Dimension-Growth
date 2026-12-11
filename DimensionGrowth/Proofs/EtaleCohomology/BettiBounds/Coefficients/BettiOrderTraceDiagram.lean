/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiCharacterGeneratorExt
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTraceCharacter
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiTraceCoordinateTower

/-! The usual reductions of the integral trace character form a diagram
over its order. The map from the universal arithmetic diagram respects every
transition as a morphism of sheaves. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace DimensionGrowth.BettiPhaseGraph
open EtaleLinearHom EtaleCompactSections EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] {A : Type} [CommRing A] [Nontrivial A] [Algebra L A] (r : A)
local notation "baseScheme" => Spec (.of A)
local notation "O" => ↥(characterOrder ι ψ)
local notation "π" => (characterOrderMap ι ψ).toRingHom
local notation "twoIdeal" => Ideal.span ({(2:O)} : Set (O))
local notation "q" n:arg => Ideal.Quotient.mk ((twoIdeal)^n)
local notation "red" h:arg => Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := (twoIdeal)) h)
local notation "et" => (finiteEtale_fibre L A r).1
local notation "θ" n:arg => (universal k (ZMod (2^n))).compAddMonoidHom (Algebra.trace k L).toAddMonoidHom
local notation "χ" n:arg => orderTraceCharacterLevel ι ψ L n
local notation "F" n:arg => characterSheaf r (et) (θ n)
local notation "G" n:arg => characterSheaf r (et) (χ n)

def orderTraceDiagram : ℕᵒᵖ ⥤ ModSheaf (baseScheme) (O) :=
  Functor.ofOpSequence (X := fun n ↦ (restrictCoeff (baseScheme) (q n)).obj (G n))
    fun n ↦ restrictTriangleMap (red n.le_succ)
      (changeCharacterSheaf (red n.le_succ) r (et) (χ (n+1)) (χ n) (fun _ ↦ rfl)) (q (n+1)) (q n)
      (RingHom.ext fun _ ↦ rfl)

def traceOrderLevelMorphism (n : ℕ) :
    (restrictCoeff (baseScheme) (modPow k n)).obj (F n) ⟶
      (restrictCoeff (baseScheme) (π)).obj ((restrictCoeff (baseScheme) (q n)).obj (G n)) :=
  (restrictCoeff (baseScheme) (modPow k n)).map (changeCharacterSheaf (orderLevelMap ι ψ n) r (et) _ _
    (orderTraceCharacterLevel_value ι ψ L n)) ≫
    (restrictSquareIso (baseScheme) (modPow k n) (π) (orderLevelMap ι ψ n) (q n) (orderLevelMap_comp ι ψ n).symm).hom.app (G n)

theorem traceOrderLevelMorphism_generator (n : ℕ) :
    (traceOrderLevelMorphism ι ψ L r n).hom.app (op (siteObject L r (et))) (coverGenerator r (et) (θ n)) =
      coverGenerator r (et) (χ n) :=
  coverGenerator_change r (et) (θ n) (orderLevelMap ι ψ n) (χ n) (orderTraceCharacterLevel_value ι ψ L n)

/-- The arithmetic trace tower comparison before applying the adjunction
for scalar extension from the integral group ring. -/
def traceOrderDiagramMorphism :
    traceCoordinateTower (k := k) L r ⟶ orderTraceDiagram ι ψ L r ⋙ restrictCoeff (baseScheme) (π) := by
  refine NatTrans.ofOpSequence (traceOrderLevelMorphism ι ψ L r) ?_
  intro n
  simp only [traceCoordinateTower, fourierIntegralCoefficientDiagram, orderTraceDiagram,
    Functor.comp_map, Functor.ofOpSequence_map_homOfLE_succ]
  apply restrictedCharacter_hom_ext (modPow k (n+1)) r (et) (θ (n+1))
    (FixedSquareEllipticOpen.modPow_surjective (k := k) (n+1))
  let W := op (siteObject L r (et))
  let g := coverGenerator r (et) (θ (n+1))
  let a := changeCharacterSheaf (reduce k n.le_succ) r (et) (θ (n+1)) (θ n)
    (fun z ↦ change_universal k _ (Algebra.trace k L z))
  let b := changeCharacterSheaf (red n.le_succ) r (et) (χ (n+1)) (χ n) (fun _ ↦ rfl)
  change (traceOrderLevelMorphism ι ψ L r n).hom.app W (a.hom.app W g) =
    b.hom.app W ((traceOrderLevelMorphism ι ψ L r (n+1)).hom.app W g)
  have ha : a.hom.app W g = coverGenerator r (et) (θ n) := coverGenerator_change ..
  have hb : b.hom.app W (coverGenerator r (et) (χ (n+1))) = coverGenerator r (et) (χ n) := coverGenerator_change ..
  exact (congrArg ((traceOrderLevelMorphism ι ψ L r n).hom.app W) ha).trans
    ((traceOrderLevelMorphism_generator ι ψ L r n).trans ((congrArg (b.hom.app W)
      (traceOrderLevelMorphism_generator ι ψ L r (n+1))).trans hb).symm)

end DimensionGrowth.BettiPhaseGraph
