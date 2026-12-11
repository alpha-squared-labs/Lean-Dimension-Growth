/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphOpenCompact
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiKummerPullback

/-! Localize the coordinate-ring isomorphism of a polynomial graph at
the quadratic unit. The same projection identifies the two functions,
the entire unit-chart mask, and the integral Kummer sign sheaves. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
open KummerSign EtaleCompactSections FourierConstructibleCurve
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Localization
variable {R T : Type} [CommRing R] [CommRing T] (e : R ≃+* T) (u : R) (v : T) (h : e u = v)

def localizedEquiv : Localization.Away u ≃+* Localization.Away v :=
  IsLocalization.ringEquivOfRingEquiv _ _ e ((Submonoid.map_powers _ _).trans (congrArg Submonoid.powers h))

theorem localizedEquiv_base (a : R) :
    localizedEquiv e u v h (algebraMap R (Localization.Away u) a) = algebraMap T (Localization.Away v) (e a) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ a

private theorem specMap_isIso (g : R ≃+* T) : IsIso (Spec.map (CommRingCat.ofHom g.toRingHom)) := by
  let f := CommRingCat.ofHom g.toRingHom
  have : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr g.bijective
  exact inferInstanceAs (IsIso (Spec.map f))
end Localization

variable {K : Type} [Field K] {n : ℕ} (S : Set (Vec K n)) (P Q : Poly K n)
local notation "G" => graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)
local notation "A" => fourierComponentRing S
local notation "B" => fourierComponentRing G
local notation "r₀" => Ideal.Quotient.mk (vanishingIdeal K S) P
local notation "u₀" => Ideal.Quotient.mk (vanishingIdeal K S) Q
local notation "r₁" => Ideal.Quotient.mk (vanishingIdeal K (G)) (X ((0 : Fin 2).natAdd n))
local notation "u₁" => Ideal.Quotient.mk (vanishingIdeal K (G)) (X ((1 : Fin 2).natAdd n))
local notation "A₀" => Localization.Away (u₀ : A)
local notation "A₁" => Localization.Away (u₁ : B)
local notation "loc₀" => algebraMap (A) (A₀)
local notation "loc₁" => algebraMap (B) (A₁)
local notation "e" => coordinateRingEquiv S P Q

abbrev unitChartEquiv := localizedEquiv (R := A) (T := B) (e).toRingEquiv (u₀) (u₁) (coordinateRingEquiv_phase S P Q 1)

theorem unitChartEquiv_localize (a : A) : unitChartEquiv S P Q (loc₀ a) = loc₁ ((e) a) :=
  localizedEquiv_base _ _ _ _ a

theorem unitChartEquiv_phase : unitChartEquiv S P Q (loc₀ (r₀)) = loc₁ (r₁) :=
  (unitChartEquiv_localize S P Q _).trans (congrArg (loc₁) (coordinateRingEquiv_phase S P Q 0))

theorem unitChartEquiv_unit : unitChartEquiv S P Q (loc₀ (u₀)) = loc₁ (u₁) :=
  (unitChartEquiv_localize S P Q _).trans (congrArg (loc₁) (coordinateRingEquiv_phase S P Q 1))

theorem unitChartEquiv_scalar (a : K) :
    unitChartEquiv S P Q (algebraMap K (A₀) a) = algebraMap K (A₁) a := by
  rw [IsScalarTower.algebraMap_apply K (A) (A₀), IsScalarTower.algebraMap_apply K (B) (A₁),
    unitChartEquiv_localize, AlgEquiv.commutes]

abbrev unitProjection : Spec (.of (A₁)) ⟶ Spec (.of (A₀)) := Spec.map (CommRingCat.ofHom (unitChartEquiv S P Q).toRingHom)

instance unitProjection_isIso : IsIso (unitProjection S P Q) :=
  specMap_isIso (unitChartEquiv S P Q)

theorem unitProjection_fac :
    unitProjection S P Q ≫ Spec.algebraMap (A) (A₀) = Spec.algebraMap (B) (A₁) ≫ projection S P Q := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (unitChartEquiv_localize S P Q)))

theorem unitProjection_domain [IsAlgClosed K] {a b : ℕ} (source : complexity S a) (target : complexity (G) b) :
    (Spec.algebraMap (B) (A₁)) ⁻¹' fourierSchemeDomain (G) target =
      (unitProjection S P Q) ⁻¹' ((Spec.algebraMap (A) (A₀)) ⁻¹' fourierSchemeDomain S source) := by
  rw [coordinateRingEquiv_domain S P Q source target]
  exact congrArg (fun f : Spec (.of (A₁)) ⟶ Spec (.of (A)) ↦ f ⁻¹' fourierSchemeDomain S source)
    (unitProjection_fac S P Q).symm

/-- The integral quadratic sign sheaf on the actual unit chart in graph
coordinates, with arbitrary coefficient ring. -/
@[no_expose] def unitProjection_sign (R : Type) [CommRing R]
    (et : Algebra.Etale (A₀) (Cover (loc₀ (u₀)))) (et' : Algebra.Etale (A₁) (Cover (loc₁ (u₁)))) :
    (arithmeticPullback (unitProjection S P Q) (ModuleCat.{0} R)).obj (signSheaf (loc₀ (u₀)) et R) ≅
      signSheaf (loc₁ (u₁)) et' R := by
  letI := (unitChartEquiv S P Q).toRingHom.toAlgebra
  exact signSheaf_baseChange _ _ (unitChartEquiv_unit S P Q) et et' R

end DimensionGrowth.BettiPhaseGraph
