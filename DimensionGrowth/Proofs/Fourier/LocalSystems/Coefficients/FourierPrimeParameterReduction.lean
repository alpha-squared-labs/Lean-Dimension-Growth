/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeParameterSheaf
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationCoefficientTower
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiTraceTowerTransition

/-! Naturality of the comparison between the scaled prime-field sheaf
and the sheaf defined over an arbitrary finite extension. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Fintype k] [Algebra (ZMod p) k]
  {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] [Algebra (ZMod p) A] [IsScalarTower (ZMod p) k A]
  (r : A) (a : kˣ)
local notation "s" => algebraMap k A (a:k)*r
local notation "e₀" => (finiteEtale_fibre k A r).1
local notation "e₁" => (finiteEtale_fibre k A (s)).1
local notation "e₂" => (finiteEtale_fibre (ZMod p) A (s)).1
local notation "tr" => (Algebra.trace (ZMod p) k).toAddMonoidHom
local notation "extχ" χ:arg => AddChar.compAddMonoidHom χ (tr)
local notation "scaled" χ:arg => (extχ χ).mulShift (a:k)

def primeTraceDilationMap {R : Type} [CommRing R] (θ : AddChar (ZMod p) R) :
    characterSheaf r (e₀) (scaled θ) ⟶ characterSheaf (s) (e₂) θ :=
  (dilationCharacterSheafIso r (s) a rfl (e₀) (e₁) (extχ θ)).hom ≫
    traceCharacterMorphism (s) (e₂) (e₁) θ (extχ θ) (fun _ ↦ rfl)

theorem primeTraceDilationMap_isIso {R : Type} [CommRing R] (θ : AddChar (ZMod p) R)
    (unit : IsUnit (Nat.card (tr).ker : R)) : IsIso (primeTraceDilationMap r a θ) := by
  have : IsIso (traceCharacterMorphism (s) (e₂) (e₁) θ (extχ θ) (fun _ ↦ rfl)) :=
    traceCharacterMorphism_isIso (s) (e₂) (e₁) θ _ _ unit
  unfold primeTraceDilationMap
  infer_instance

theorem primeTraceDilationMap_change {R T : Type} [CommRing R] [CommRing T]
    (θ : AddChar (ZMod p) R) (χ : AddChar (ZMod p) T) (f : R →+* T) (compat : ∀ b, f (θ b) = χ b) :
    primeTraceDilationMap r a θ ≫ changeCharacterSheaf f (s) (e₂) θ χ compat =
      changeCharacterSheaf f r (e₀) (scaled θ) (scaled χ) (fun b ↦ compat ((tr) ((a:k)*b))) ≫
        (sheafCompose (Spec (.of A)).smallEtaleTopology (ModuleCat.restrictScalars.{0} f)).map
          (primeTraceDilationMap r a χ) := by
  let S := sheafCompose (Spec (.of A)).smallEtaleTopology (ModuleCat.restrictScalars.{0} f)
  let d := dilationCharacterSheafIso r (s) a rfl (e₀) (e₁) (extχ θ)
  let d' := dilationCharacterSheafIso r (s) a rfl (e₀) (e₁) (extχ χ)
  let t := traceCharacterMorphism (s) (e₂) (e₁) θ (extχ θ) (fun _ ↦ rfl)
  let t' := traceCharacterMorphism (s) (e₂) (e₁) χ (extχ χ) (fun _ ↦ rfl)
  let hc := fun b : k ↦ compat ((tr) b)
  have trace := traceCharacter_changeCoefficients (s) (e₂) (e₁) θ (extχ θ) (fun _ ↦ rfl)
    χ (extχ χ) (fun _ ↦ rfl) f compat hc
  have scale := dilationCharacter_changeCoefficients r (s) a rfl (e₀) (e₁) (extχ θ) (extχ χ) f hc
  change (d.hom ≫ t) ≫ _ = _ ≫ S.map (d'.hom ≫ t')
  rw [Category.assoc,trace,← Category.assoc,scale,Category.assoc,S.map_comp]

end DimensionGrowth.Fourier
