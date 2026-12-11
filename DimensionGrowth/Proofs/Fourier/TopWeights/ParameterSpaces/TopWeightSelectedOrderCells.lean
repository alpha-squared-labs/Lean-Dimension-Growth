/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderMaskPullback
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityDecidedCutComparison

/-! On a constant test cell the original selected order tower either vanishes
or is the signed arithmetic tower, naturally at every precision. -/
public noncomputable section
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

local notation "pulled" => selectedOrderDiagram r u T ι ψ et ⋙ etaleModuleInverseImage.{0,0} (O) (f)
local notation "native" => Deligne.positivePrecision ⋙ signedPrecisionDiagram ι ψ u' et' r'

include base hr hu odd in
/-- The retained alternative identifies the transition maps as well as the
modules at each precision. The zero alternative is a zero diagram. -/
theorem selectedOrderDiagram_decidedTower
    (tests : ∀ U ∈ T.opens, (∀ y, (f) y ∈ U) ∨ (∀ y, (f) y ∉ U)) :
    ((∀ y, (f) y ∈ T.support) ∧ Nonempty ((pulled) ≅ (native))) ∨
      ((∀ y, (f) y ∉ T.support) ∧ IsZero (pulled)) := by
  classical
  rcases selectedOrderDiagram_maskPullback φ base r u r' u' hr hu et et' T ι ψ odd tests with h | h
  · refine .inl ⟨h.1,?_⟩
    let S := T.pull (f)
    have full : S.support = (Deligne.OpenClosedCut.retain : Deligne.OpenClosedCut (X₁)).support :=
      Set.eq_univ_of_forall fun y ↦ by rw [Deligne.OpenClosedCut.support_pull]; exact h.1 y
    have dec : ∀ U ∈ S.opens ∪ (Deligne.OpenClosedCut.retain : Deligne.OpenClosedCut (X₁)).opens, U = ⊤ ∨ U = ⊥ := by
      intro U mem
      change U ∈ (T.pull (f)).opens ∪ ∅ at mem
      rw [Finset.union_empty,Deligne.OpenClosedCut.opens_pull] at mem
      obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp mem
      exact (tests V hV).imp (fun yes ↦ top_unique (fun y _ ↦ yes y)) (fun no ↦ bot_unique (fun y hy ↦ (no y hy).elim))
    let kept : T.selector (O) ⋙ pb (O) ≅ pb (O) := T.selectorBaseChange (f) (O) ≪≫
      Functor.isoWhiskerLeft (pb (O)) (EndpointOrthogonality.selectorIso_of_decidedCuts (O) S .retain full dec).some ≪≫ (pb (O)).rightUnitor
    let raw := signedTower (k:=k) r u et
    let one : (D r u et) ⋙ pb (O) ≅ (D r' u' et') :=
      Functor.isoWhiskerRight (signedPrecision_smallOrderIso ι ψ r u et odd).symm (pb (O)) ≪≫
      Functor.isoWhiskerLeft raw (extendCoeffPullbackIso (f) (π)) ≪≫
      Functor.isoWhiskerRight (signedTower_baseChange φ base r u r' u' hr hu et et') (extendCoeff (X₁) (π)) ≪≫
      signedPrecision_smallOrderIso ι ψ r' u' et' odd
    let entry := Functor.isoWhiskerLeft (Deligne.positivePrecision ⋙ (D r u et) ⋙ T.selector (O))
      (liftedModuleInverseImage (O) (f))
    let piece := Functor.isoWhiskerLeft (D r u et) kept ≪≫ one
    exact ⟨entry ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft Deligne.positivePrecision piece) (lift (X₁))⟩
  · exact .inr ⟨h.1,Functor.isZero _ h.2⟩

end DimensionGrowth.Fourier
