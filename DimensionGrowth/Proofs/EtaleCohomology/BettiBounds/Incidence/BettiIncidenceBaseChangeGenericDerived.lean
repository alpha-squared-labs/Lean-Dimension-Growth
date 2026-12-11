/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeDerived
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeFiber
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeCoefficients
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The bounded-below open-complement comparison on the actual geometric
generic incidence fiber, with the opens chosen as scheme-theoretic open
complements. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Stacks.DerivedFunctor Opposite

universe u

namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The open complement of a closed incidence. -/
def incidenceComplement {H P : Scheme.{u}} (i : H ⟶ P) [IsClosedImmersion i] : P.Opens :=
  ⟨(Set.range i.base)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- For a cartesian incidence square the open complement on its source is
the inverse image of the open complement on its target. -/
theorem incidenceComplement_range {P H X Z : Scheme.{u}} (f : X ⟶ P) (fZ : Z ⟶ H)
    (i : H ⟶ P) (v : Z ⟶ X) (sq : IsPullback fZ v i f) [IsClosedImmersion i] :
    Set.range (f ⁻¹ᵁ incidenceComplement i).ι.base = (Set.range v.base)ᶜ := by
  have h : Set.range v = Set.range (pullback.snd i f) := by
    rw [← sq.isoPullback_hom_snd]
    exact sq.isoPullback.hom.surjective.range_comp _
  rw [Scheme.Pullback.range_snd] at h
  rw [Scheme.Opens.range_ι, h]
  rfl

/-- The derived open-complement exchange with both opens fixed by the
closed incidence; the sole cohomological input is its closed exchange. -/
def canonicalDerivedOpenComplementExchangeIso {P H X Z : Scheme.{u}}
    (f : X ⟶ P) (fZ : Z ⟶ H) (i : H ⟶ P) (v : Z ⟶ X) (sq : IsPullback fZ v i f)
    [IsClosedImmersion i] (F : Sheaf X.smallEtaleTopology Ab.{u+1})
    (exchange : ∀ q, IsIso ((higherBaseChangeMapAb i f fZ v sq.w q).app F)) :=
  derivedOpenComplementExchangeIso f fZ i v sq (f ⁻¹ᵁ incidenceComplement i).ι
    (incidenceComplement i).ι (f ∣_ incidenceComplement i) (isPullback_morphismRestrict f _)
    (incidenceComplement_range f fZ i v sq) (Scheme.Opens.range_ι _) F exchange

section Geometric

variable {P I X Z D : Scheme.{u}} (f : X ⟶ P) (fI : Z ⟶ I) (i : I ⟶ P) (v : Z ⟶ X)
  (sq : IsPullback fI v i f) (t : P ⟶ D) [IsAffine D] [IsIntegral D]
  [QuasiCompact f] [QuasiSeparated f] [IsClosedImmersion i] (K : Type u)
  [Field K] [Algebra D.functionField K] [Algebra.IsSeparable D.functionField K]
local notation "η" => genericPoint D
local notation "π" => pullback.snd t (D.fromSpecStalk η)
local notation "e" => Spec.map (CommRingCat.ofHom (algebraMap D.functionField K))
local notation "F₁" => localRestriction f t η
local notation "F₂" => localRestriction fI (i ≫ t) η
local notation "I₁" => localRestriction i t η
local notation "V₁" => localSourceMap f fI i v sq t η
local notation "cart" => localSourceMap_isPullback f fI i v sq t η
local notation "Fₖ" => SeparableBaseChange.baseChangeMap π F₁ e
local notation "Fᵢ" => SeparableBaseChange.baseChangeMap (I₁ ≫ π) F₂ e
local notation "Iₖ" => SeparableBaseChange.baseChangeMap π I₁ e
local notation "Vₖ" => geometricSourceMap D.functionField K F₁ F₂ I₁ V₁ cart π

/-- The comparison in `D⁺` intertwining the geometric generic direct image
with extension by zero across its hyperplane complement. It requires only
exchange on the universal family before passage to the function field. -/
def geometricGenericOpenComplementExchangeIso (F : Sheaf X.smallEtaleTopology Ab.{u+1})
    (univ : ∀ q, IsIso ((higherBaseChangeMapAb i f fI v sq.w q).app F)) :=
  letI : IsClosedImmersion I₁ := MorphismProperty.of_isPullback (localRestriction_isPullback i t η).flip inferInstance
  letI : IsClosedImmersion Iₖ := MorphismProperty.of_isPullback
    (SeparableBaseChange.isPullback_baseChangeMap π I₁ e).flip inferInstance
  canonicalDerivedOpenComplementExchangeIso Fₖ Fᵢ Iₖ Vₖ
    (geometricSourceMap_isPullback D.functionField K F₁ F₂ I₁ V₁ cart π) _
    (fun q => geometricGenericIncidenceExchange f fI i v sq t K F q (univ q))

end Geometric
end DimensionGrowth.BettiIncidenceBaseChange
