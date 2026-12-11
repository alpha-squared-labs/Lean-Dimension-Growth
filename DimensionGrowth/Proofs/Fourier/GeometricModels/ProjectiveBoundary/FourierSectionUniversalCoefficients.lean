/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedIntegralFibreRanks
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedCharacterOrder
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiConstructibleCoefficients

/-! The single geometric fibre or parameter section can use the original
regular-character integral tower, with its Kummer unit and coefficient maps. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Opposite
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EtaleCompactSections EtaleLinearHom EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A) (et : Algebra.Etale A (Cover u))
local notation "O" => ↥(characterOrder ι ψ)
local notation "π" => (characterOrderMap ι ψ).toRingHom
local notation "X₀" => Spec (.of A)
local notation "T₀" => signedPrecisionDiagram ι ψ u et r
local notation "raw" => signedTower (k:=k) r u et
local notation "up" Z:arg => sheafCompose (Scheme.smallEtaleTopology Z) (ModuleCat.uliftFunctor.{1,0} (O))
local notation "F" => (extendCoeff (X₀) (π)).obj (signSheaf u et (Integral k))
local notation "D" => orderTraceDiagram ι ψ k r
local notation "small₀" => (D) ⋙ tensorCoefficientRight (F)

/-- The quadratic sign in the fixed dyadic diagram is extended from the
original universal integer coefficient. This isomorphism respects all arrows. -/
@[no_expose] def signedPrecision_smallOrderIso (odd : ringChar k≠2) :
    (raw) ⋙ extendCoeff (X₀) (π) ≅ (small₀) := by
  let sectionExists := characterOrder_linearSection ι ψ odd
  let e := splitQuadraticSheafIso (π) sectionExists.choose sectionExists.choose_spec u et
  let f : (D) ⋙ tensorCoefficientRight (signSheaf u et (O)) ≅ (small₀) := (tensorDiagram (D)).mapIso e.symm
  exact Deligne.geometricOrderSignedTower ι ψ odd r u et ≪≫ f

/-- The project compact order rank after an arbitrary geometric pullback is
the rank computed with its original regular-character tower over `Integral k`. -/
theorem pulledSignedOrderRank_eq_compactTowerRank {V : Scheme.{0}} (t : V ⟶ (X₀))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (f : V ⟶ Spec (.of Ω)) (C : TauCeti.Compactification f)
    (odd : ringChar k≠2) (i : ℕ) :
    multiplierCompactOrderRank ι ψ f (EndpointOrthogonality.stacksCompactification C) i ((T₀) ⋙ etaleModuleInverseImage.{0,0} (O) t) =
      compactTowerRank C.j ((raw) ⋙ arithmeticPullback t (ModuleCat.{0} (Integral k))) ι ψ i := by
  let G := (small₀) ⋙ arithmeticPullback t (ModuleCat.{0} (O))
  let cmp := Functor.isoWhiskerLeft (raw) (extendCoeffPullbackIso t (π)).symm ≪≫
    Functor.isoWhiskerRight (signedPrecision_smallOrderIso ι ψ r u et odd) (arithmeticPullback t (ModuleCat.{0} (O)))
  let e : (T₀) ⋙ etaleModuleInverseImage.{0,0} (O) t ≅ G ⋙ (up V) :=
    Functor.isoWhiskerLeft (small₀) (liftedModuleInverseImage (O) t)
  let c := EndpointOrthogonality.stacksCompactification C
  exact (multiplierCompactOrderRank_congr ι ψ f f c c i i _ _
    (Functor.isoWhiskerRight e (multiplierCompactDegree (O) f c i))).trans
      ((orderSystemRank_eq_multiplierRank ι ψ C i G).symm.trans
        (compactTowerRank_of_orderSystem ι ψ C.j i _ G cmp odd).symm)

end DimensionGrowth.Fourier
