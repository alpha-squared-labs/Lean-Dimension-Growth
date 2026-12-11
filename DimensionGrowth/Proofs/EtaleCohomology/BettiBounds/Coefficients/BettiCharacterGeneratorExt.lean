/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierCoverGenerator
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientEpimorphisms

/-! Morphisms from an Artin–Schreier line restricted along a coefficient
quotient are determined by the tautological section over the torsor. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace DimensionGrowth.BettiPhaseGraph
open EtaleLinearHom EtaleCompactSections ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A R S : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A] [CommRing R] [CommRing S]
    (p : R →+* S) (r : A) (et : Algebra.Etale A (Cover k r)) (χ : AddChar k S)
local notation "baseScheme" => Spec (.of A)
local notation "U" => siteObject k r et
local notation "F" => characterSheaf r et χ
local notation "D" => (restrictCoeff (baseScheme) p).obj (F)
local notation "gen" => coverGenerator r et χ

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] [Algebra k Ω] (f : A →+* Ω)
    (base : ∀ a : k, f (algebraMap k A a) = algebraMap k Ω a) (y : geometricLifts r et f)
local notation "Φ" => sitePointOf f
local notation "germ" => (Φ).toPresheafFiber (U) y (D).obj (gen)

include base in
theorem restrictedCharacterGenerator_value :
    characterStalkEvaluation r et χ f base (rootAtPoint r et f y)
      (((Φ).sheafFiberCompIso (ModuleCat.restrictScalars.{0} p)).hom.app (F) (germ)) = 1 := by
  have e := ConcreteCategory.congr_hom
    ((Φ).toPresheafFiber_presheafFiberCompIso_hom_app (ModuleCat.restrictScalars.{0} p) (U) y (F).obj) (gen)
  exact (congrArg (characterStalkEvaluation r et χ f base (rootAtPoint r et f y)) e).trans
    (coverGenerator_evaluate r et χ f base y)

include base in
theorem restrictedCharacterGenerator_spans (sur : Function.Surjective p)
    (v : ((Φ).sheafFiber (A := ModuleCat R)).obj (D)) : ∃ c : R, c • (germ) = v := by
  let b := ((Φ).sheafFiberCompIso (ModuleCat.restrictScalars.{0} p)).app (F)
  let e := characterStalkEvaluation r et χ f base (rootAtPoint r et f y)
  obtain ⟨c,h⟩ := sur (e (b.hom v))
  refine ⟨c,b.toLinearEquiv.injective (e.injective ?_)⟩
  exact (congrArg e (b.toLinearEquiv.map_smul c (germ))).trans
    ((e.map_smul (p c) (b.hom (germ))).trans
      ((congrArg (p c * ·) (restrictedCharacterGenerator_value p r et χ f base y)).trans ((mul_one _).trans h)))


theorem restrictedCharacter_hom_ext (sur : Function.Surjective p) {H : ModSheaf (baseScheme) R}
    (a b : (D) ⟶ H) (agree : a.hom.app (op (U)) (gen) = b.hom.app (op (U)) (gen)) : a = b := by
  apply (geometricStalks_conservative (X := (baseScheme)) (R := R)).jointlyFaithful.map_injective
  intro x
  let K := SeparableClosure ((baseScheme).residueField x)
  let point := geometricPoint x
  let f : A →+* K := (Spec.preimage point).hom
  change (Scheme.pointSmallEtale point).sheafFiber.map a = (Scheme.pointSmallEtale point).sheafFiber.map b
  rw [← show Spec.map (CommRingCat.ofHom f) = point from Spec.map_preimage point]
  let pointFiber := sitePointOf f
  let : Algebra k K := (f.comp (algebraMap k A)).toAlgebra
  obtain ⟨z,hz⟩ := exists_root k K (f r)
  let y := (rootAtPoint r et f).symm ⟨z,hz⟩
  let g := pointFiber.toPresheafFiber (U) y (D).obj (gen)
  have value (u : (D) ⟶ H) : pointFiber.sheafFiber.map u g = pointFiber.toPresheafFiber (U) y H.obj (u.hom.app _ (gen)) :=
    ConcreteCategory.congr_hom (pointFiber.toPresheafFiber_naturality u.hom (U) y) (gen)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  obtain ⟨c,rfl⟩ := restrictedCharacterGenerator_spans p r et χ f (fun _ ↦ rfl) y sur v
  change (pointFiber.sheafFiber.map a).hom (c • g) = (pointFiber.sheafFiber.map b).hom (c • g)
  rw [map_smul,map_smul]
  exact congrArg (c • ·) ((value a).trans ((congrArg (pointFiber.toPresheafFiber (U) y H.obj) agree).trans (value b).symm))

end DimensionGrowth.BettiPhaseGraph
