/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceGenericVanishingCompact
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeProjectiveFiber
public import StacksFrontier.AlgebraicGeometry.ProjNoetherian.Basic

/-! The two geometric projective schemes and their open complements in a
single row of normalized generic hyperplane coefficients. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme MvPolynomial
open Stacks.EtaleCohomology Stacks.ProjectiveCohomology

namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

section Square

variable {V' X' A' P' V X A P : Scheme} {x : X' ⟶ X} {j' : X' ⟶ P'} {j : X ⟶ P} {d : P' ⟶ P}
    (sp : IsPullback x j' j d) {b : V ⟶ X} {z : V ⟶ A} {c : A ⟶ P} (univ : IsPullback b z j c)
    {h : A' ⟶ P'} {v : A' ⟶ A} (change : IsPullback h v d c) {b' : V' ⟶ X'} {s : V' ⟶ A'}
    (corner : IsPullback b' s j' h)

/-- Map from the fibre open of the spatial chart to the original spatial
family with the universal hyperplane removed. -/
def genericSpatialSourceMap : V' ⟶ V := univ.lift (b' ≫ x) (s ≫ v) (by
  rw [Category.assoc,sp.w,← Category.assoc,corner.w,Category.assoc,change.w,Category.assoc])

@[reassoc] theorem genericSpatialSourceMap_fst : genericSpatialSourceMap sp univ change corner ≫ b = b' ≫ x :=
  univ.lift_fst ..

@[reassoc] theorem genericSpatialSourceMap_snd : genericSpatialSourceMap sp univ change corner ≫ z = s ≫ v :=
  univ.lift_snd ..

theorem genericSpatialSourceMap_isPullback : IsPullback b' (genericSpatialSourceMap sp univ change corner) x b := by
  apply IsPullback.of_bot _ (genericSpatialSourceMap_fst sp univ change corner).symm univ
  rw [genericSpatialSourceMap_snd, sp.w]
  exact corner.paste_vert change

end Square

section Model

variable (R K : Type) [CommRing R] [CommRing K] (n : ℕ) (φ : R →+* K) (u : Fin (n+1) → R)
local notation "γ" => projModelMap (n+1) φ
local notation "V₀" => incidenceComplement (projectiveIncidence u)
local notation "Vₖ" => incidenceComplement (projectiveIncidence (φ ∘ u))

theorem specializedIncidenceComplement_eq : (γ) ⁻¹ᵁ V₀ = Vₖ := by
  apply TopologicalSpace.Opens.ext
  rw [← Scheme.Opens.range_ι ((γ) ⁻¹ᵁ V₀)]
  exact incidenceComplement_range (γ) _ _ _ (projectiveIncidence_isPullback u φ).flip

/-- Specialization of the original open complement under an arbitrary
coefficient homomorphism. -/
def specializedIncidenceComplementMap : (Vₖ).toScheme ⟶ (V₀).toScheme :=
  (γ).resLE V₀ Vₖ (specializedIncidenceComplement_eq R K n φ u).ge

theorem specializedIncidenceComplement_isPullback :
    IsPullback (Vₖ).ι (specializedIncidenceComplementMap R K n φ u) (γ) (V₀).ι := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback
  · exact ((γ).resLE_comp_ι _).symm
  · rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, specializedIncidenceComplement_eq]

end Model

end DimensionGrowth.BettiIncidenceBaseChange
