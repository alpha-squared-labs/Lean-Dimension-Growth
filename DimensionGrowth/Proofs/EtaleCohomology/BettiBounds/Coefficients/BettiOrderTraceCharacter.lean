/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderFiniteLevels
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierSheafBaseChange

/-! On the affine scheme over its finite field of definition, all finite
Artin–Schreier character sheaves come from one character with values in
the integral two-adic order. The comparison uses the actual coefficient maps. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L]
local notation "O" => ↥(characterOrder ι ψ)
local notation "π" => (characterOrderMap ι ψ).toRingHom
local notation "I" => Ideal.span ({(2:O)} : Set (O))
local notation "q" n:arg => Ideal.Quotient.mk ((I)^n)
local notation "tr" => (Algebra.trace k L).toAddMonoidHom
local notation "θ" n:arg => (universal k (ZMod (2^n))).compAddMonoidHom (tr)

def integralTraceCharacter : AddChar L (O) :=
  ((π).toMonoidHom.compAddChar (universal k ℤ_[2])).compAddMonoidHom (tr)

omit [Fintype L] in
theorem integralTraceCharacter_value (a : L) :
    ((integralTraceCharacter ι ψ L a : O) : Coeff) = twoAdicLift ι ψ (Algebra.trace k L a) :=
  specialize_universal k ι ψ _

def orderTraceCharacterLevel (n : ℕ) : AddChar L (characterOrderLevel ι ψ n) :=
  (q n).toMonoidHom.compAddChar (integralTraceCharacter ι ψ L)

omit [Fintype L] in
theorem orderTraceCharacterLevel_value (n : ℕ) (a : L) :
    orderLevelMap ι ψ n ((θ n) a) = orderTraceCharacterLevel ι ψ L n a :=
  orderLevelMap_universal ι ψ n _

variable {A : Type} [CommRing A] [Algebra L A] (r : A) (et : Algebra.Etale A (Cover L r))
local notation "X" => Spec (.of A)
local notation "χ" n:arg => orderTraceCharacterLevel ι ψ L n

/-- The original trace-universal finite sheaf extended at that precision. -/
def traceLevelSheaf_orderIso (n : ℕ) :
    (extendCoeff (X) (orderLevelMap ι ψ n)).obj (characterSheaf r et (θ n)) ≅
      characterSheaf r et (χ n) :=
  asIso (extendSheafMap _ (changeCharacterSheaf _ r et _ _ (orderTraceCharacterLevel_value ι ψ L n)))

/-- The same finite sheaf is the reduction of one integral character sheaf. -/
def traceOrderSheaf_reductionIso (n : ℕ) :
    (extendCoeff (X) (q n)).obj (characterSheaf r et (integralTraceCharacter ι ψ L)) ≅
      characterSheaf r et (χ n) :=
  asIso (extendSheafMap (q n) (changeCharacterSheaf _ r et _ _ (fun _ ↦ rfl)))

/-- Scalar extension along any transition gives the lower-precision sheaf. -/
def traceOrderSheaf_transitionIso {m n : ℕ} (le : m ≤ n) :
    (extendCoeff (X) (Ideal.Quotient.factor (Ideal.pow_le_pow_right le : (I)^n ≤ (I)^m))).obj
        (characterSheaf r et (χ n)) ≅ characterSheaf r et (χ m) :=
  asIso (extendSheafMap _ (changeCharacterSheaf _ r et _ _ (fun _ ↦ rfl)))

end DimensionGrowth.BettiPhaseGraph
