/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphUnitChart
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiTensorDiagramPullback

/-! The uncut integral diagrams of a weighted polynomial phase on its
unit chart and in graph coordinates. Compactification on corresponding
opens preserves the comparison through inverse limit and specialization. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph
open KummerSign EtaleCompactSections EllipticArtinSchreier FourierConstructibleCurve ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k]
local notation "Λ" => Integral k
section Affine
variable {A B : Type} [CommRing A] [CommRing B] [Nontrivial A] [Nontrivial B] [Algebra k A] [Algebra k B]
    [IsNoetherian (Spec (.of B))] (f : A →+* B) (base : ∀ x, f (algebraMap k A x) = algebraMap k B x)
    (r u : A) (s v : B) (hr : f r = s) (hu : f u = v)
    (et : Algebra.Etale A (Cover u)) (et' : Algebra.Etale B (Cover v))

abbrev signedTower (r u : A) (et : Algebra.Etale A (Cover u)) :=
  (tensorDiagram (fourierIntegralLevelDiagram (k := k) r)).obj (signSheaf u et (Λ))

include base hr hu in
@[no_expose] def signedTower_baseChange :
    signedTower (k := k) r u et ⋙ arithmeticPullback (Spec.map (CommRingCat.ofHom f)) (ModuleCat.{0} (Λ)) ≅
      signedTower (k := k) s v et' := by
  letI := f.toAlgebra
  exact tensorDiagram_pullback _ _ _ (EndpointOrthogonality.phaseCoordinatePullback f base r s hr) _ _
    (signSheaf_baseChange u v hu et et' (Λ))
end Affine

variable {n : ℕ} (S : Set (Vec (Alg k) n)) (P Q : Poly (Alg k) n)
local notation "Ω" => Alg k
local notation "G" => graph S (fun x ↦ eval x P) (fun x ↦ eval x Q)
local notation "A" => fourierComponentRing S
local notation "B" => fourierComponentRing G
local notation "r₀" => Ideal.Quotient.mk (vanishingIdeal Ω S) P
local notation "u₀" => Ideal.Quotient.mk (vanishingIdeal Ω S) Q
local notation "r₁" => Ideal.Quotient.mk (vanishingIdeal Ω (G)) (X ((0 : Fin 2).natAdd n))
local notation "u₁" => Ideal.Quotient.mk (vanishingIdeal Ω (G)) (X ((1 : Fin 2).natAdd n))
local notation "A₀" => Localization.Away (u₀ : A)
local notation "A₁" => Localization.Away (u₁ : B)
local notation "loc₀" => algebraMap (A) (A₀)
local notation "loc₁" => algebraMap (B) (A₁)
local notation "base₀" => ((algebraMap Ω (A₀)).comp (algebraMap k Ω)).toAlgebra
local notation "base₁" => ((algebraMap Ω (A₁)).comp (algebraMap k Ω)).toAlgebra

/-- Both factors of the integral weighted phase, with every reduction map. -/
@[no_expose] def unitGraphTower [Nontrivial (A₀)] [Nontrivial (A₁)]
    (et : Algebra.Etale (A₀) (Cover (loc₀ (u₀)))) (et' : Algebra.Etale (A₁) (Cover (loc₁ (u₁)))) :
    letI := base₀
    letI := base₁
    signedTower (k := k) (loc₀ (r₀)) (loc₀ (u₀)) et ⋙
      arithmeticPullback (unitProjection S P Q) (ModuleCat.{0} (Λ)) ≅
      signedTower (k := k) (loc₁ (r₁)) (loc₁ (u₁)) et' := by
  letI := base₀
  letI := base₁
  exact signedTower_baseChange (k := k) (unitChartEquiv S P Q).toRingHom
    (fun x ↦ unitChartEquiv_scalar S P Q (algebraMap k Ω x)) _ _ _ _
    (unitChartEquiv_phase S P Q) (unitChartEquiv_unit S P Q) et et'

/-- On corresponding opens the uncut weighted towers give isomorphic
specialized compact modules on the transported proper model. -/
@[no_expose] def unitGraphOpenCompact [Nontrivial (A₀)] [Nontrivial (A₁)]
    (et : Algebra.Etale (A₀) (Cover (loc₀ (u₀)))) (et' : Algebra.Etale (A₁) (Cover (loc₁ (u₁))))
    (U : (Spec (.of (A₀))).Opens) (V : (Spec (.of (A₁))).Opens)
    (eq : (V : Set _) = (unitProjection S P Q) ⁻¹' (U : Set _))
    (C : TauCeti.Compactification (U.ι ≫ Spec.algebraMap Ω (A₀)))
    (i : ℕ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    letI := base₀
    letI := base₁
    let e := projectedOpenIso (unitProjection S P Q) U V eq
    let H := ModuleCat.extendScalars (specialize k ι ψ)
    H.obj (limit (signedTower (k := k) (loc₀ (r₀)) (loc₀ (u₀)) et ⋙ etaleModuleOpenRestriction U.ι (Λ) ⋙
      fourierCompactModuleFunctor C.j (Λ) i)) ≅
      H.obj (limit (signedTower (k := k) (loc₁ (r₁)) (loc₁ (u₁)) et' ⋙ etaleModuleOpenRestriction V.ι (Λ) ⋙
        fourierCompactModuleFunctor (e.hom ≫ C.j) (Λ) i)) := by
  letI := base₀
  letI := base₁
  let D := signedTower (k := k) (loc₀ (r₀)) (loc₀ (u₀)) et
  let T := signedTower (k := k) (loc₁ (r₁)) (loc₁ (u₁)) et'
  exact (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso
    (openCompactTower (unitProjection S P Q) U V eq D T (unitGraphTower S P Q et et') C.j i))

end DimensionGrowth.BettiPhaseGraph
