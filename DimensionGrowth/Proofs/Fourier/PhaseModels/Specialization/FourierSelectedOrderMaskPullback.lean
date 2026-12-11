/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderTorsion
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSectionUniversalCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.GenericFibres.BettiGraphWeightedTower

/-! The restrictions of the actual selected character-order coefficients to
an affine cell on which every open test is constant. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EtaleCompactSections EtaleLinearHom EllipticArtinSchreier KummerSign
  ArtinSchreierTwist.FiniteCoefficients
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k A R : Type} [Field k] [Fintype k] [CommRing A] [CommRing R] [Nontrivial A] [Nontrivial R]
    [Algebra k A] [Algebra k R] [IsNoetherian (Spec (.of R))]
    (φ : A →+* R) (base : ∀ c, φ (algebraMap k A c) = algebraMap k R c)
    (r u : A) (r' u' : R) (hr : φ r = r') (hu : φ u = u')
    (et : Algebra.Etale A (Cover u)) (et' : Algebra.Etale R (Cover u'))
    (T : Deligne.OpenClosedCut (Spec (.of A))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Λ" => Integral k
local notation "π" => (characterOrderMap ι ψ).toRingHom
local notation "f" => Spec.map (CommRingCat.ofHom φ)
local notation "pb" S:arg => arithmeticPullback (f) (ModuleCat.{0} S)
local notation "lift" X:arg => sheafCompose (Scheme.smallEtaleTopology X) (ModuleCat.uliftFunctor.{1,0} (O))
local notation "X₀" => Spec (.of A)
local notation "X₁" => Spec (.of R)
local notation "F" U:arg E:arg => (extendCoeff _ (π)).obj (signSheaf U E (Λ))
local notation "D" V:arg U:arg E:arg => orderTraceDiagram ι ψ k V ⋙ tensorCoefficientRight (F U E)
local notation "G" d:arg => (etaleModuleInverseImage.{0,0} (O) (f)).obj ((selectedOrderDiagram r u T ι ψ et).obj d)
local notation "N" d:arg => (signedPrecisionDiagram ι ψ u' et' r').obj (Deligne.positivePrecision.obj d)

include base hr hu odd in
/-- On a retained cell all positive levels restrict to the native signed
order coefficient, with the given phase and unit. On a discarded cell
every restricted level vanishes. -/
theorem selectedOrderDiagram_maskPullback
    (tests : ∀ U ∈ T.opens, (∀ y, (f) y ∈ U) ∨ (∀ y, (f) y ∉ U)) :
    ((∀ y, (f) y ∈ T.support) ∧ ∀ d : ℕᵒᵖ, Nonempty ((G d) ≅ (N d))) ∨
    ((∀ y, (f) y ∉ T.support) ∧ ∀ d : ℕᵒᵖ, IsZero (G d)) := by
  let raw := signedTower (k:=k) r u et
  let p := arithmeticPullback (f) (ModuleCat.{0} (O))
  let one : (D r u et) ⋙ p ≅ (D r' u' et') :=
    Functor.isoWhiskerRight (signedPrecision_smallOrderIso ι ψ r u et odd).symm p ≪≫
    Functor.isoWhiskerLeft raw (extendCoeffPullbackIso (f) (π)) ≪≫
    Functor.isoWhiskerRight (signedTower_baseChange φ base r u r' u' hr hu et et') (extendCoeff (X₁) (π)) ≪≫
    signedPrecision_smallOrderIso ι ψ r' u' et' odd
  rcases T.selector_on (O) (f) tests with yes | no
  · refine Or.inl ⟨yes.1,fun d ↦ ?_⟩
    let l := Deligne.positivePrecision.obj d
    let A₀ := (D r u et).obj l
    exact ⟨(liftedModuleInverseImage (O) (f)).app ((T.selector (O)).obj A₀) ≪≫
      (lift (X₁)).mapIso ((yes.2 A₀).some ≪≫ one.app l)⟩
  · refine Or.inr ⟨no.1,fun d ↦ ?_⟩
    let A₀ := (D r u et).obj (Deligne.positivePrecision.obj d)
    exact ((lift (X₁)).map_isZero (no.2 A₀)).of_iso ((liftedModuleInverseImage (O) (f)).app ((T.selector (O)).obj A₀))

end DimensionGrowth.Fourier
