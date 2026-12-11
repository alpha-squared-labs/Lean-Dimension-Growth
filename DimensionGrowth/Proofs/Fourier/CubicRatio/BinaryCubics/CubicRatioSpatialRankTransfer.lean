/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSpatialCompactRanks
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.CubicRatioSingularCoverTransfer
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierOrderRanks
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactModuleDiagram
import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSectionUniversalCoefficients
import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderTorsion
import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierKummerArbitraryReduction
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneSignedUnitProjector

/-! A uniform factor of two from the original conic cover suffices on
every precision of the selected character to kill the original rational
compact rank with constant Kummer parameter one. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.CubicRatio
open BettiPhaseGraph EllipticArtinSchreier EtaleLinearHom EtaleCompactSections KummerSign
  ArtinSchreierTwist.FiniteCoefficients DimensionGrowth.Fourier Deligne
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

private theorem compactRow_two_small {Λ K : Type} [CommRing Λ] [Field K] [IsSepClosed K]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (J : TauCeti.Compactification f) (d : ℕ)
    (M : ModSheaf X Λ)
    (two : (2:ℕ) • 𝟙 ((multiplierCompactDegree Λ f (EndpointOrthogonality.stacksCompactification J) (d:ℤ)).obj
      ((sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} Λ)).obj M)) = 0) :
    ∀ x : (fourierCompactModuleFunctor J.j Λ d).obj M, (2:ℕ) • x = 0 := by
  let γ : EtaleModules.{0,0} Λ (Spec (.of K)) ⥤ ModuleCat.{1} Λ := etaleModuleGlobalSections.{0,0} Λ (Spec (.of K))
  have : γ.IsEquivalence := isEquivalence_etaleModuleGlobalSections_of_isSepClosed.{0,0} Λ K
  have : γ.Additive := by dsimp only [γ,etaleModuleGlobalSections]; infer_instance
  have kill := coefficientAnnihilator_map γ two
  let D := EndpointOrthogonality.stacksCompactification J
  let N := (sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} Λ)).obj M
  let e := (EndpointOrthogonality.compactLinearCoordinates Λ K f D d M).trans
    ((geometricCompactDegreeModuleIso Λ K f D d).app N).toLinearEquiv
  intro x
  apply e.injective
  rw [map_nsmul,map_zero]
  exact congrArg (fun g ↦ ModuleCat.Hom.hom g (e x)) kill

private theorem specializedLimit_zero_of_two {R L : Type} [CommRing R] [Field L] [NeZero (2:L)] (c : R →+* L)
    (T : ℕᵒᵖ ⥤ ModuleCat.{0} R) (two : ∀ a (x : T.obj a), (2:ℕ) • x = 0) :
    Module.finrank L ((ModuleCat.extendScalars c).obj (limit T)) = 0 := by
  let W := ModuleCat.extendScalars.{0,0,0} c
  have z : (2:ℕ) • 𝟙 (limit T) = 0 := by
    ext x
    apply Concrete.limit_ext T
    intro a
    change (limit.π T a) ((2:ℕ) • x) = (limit.π T a) 0
    rw [map_nsmul,two,map_zero]
  have : W.Additive := Functor.additive_of_preserves_binary_products _
  have h := coefficientAnnihilator_map W z
  have van (x : W.obj (limit T)) : x = 0 := by
    have hx : (2:ℕ) • x = 0 := congrArg (fun g ↦ ModuleCat.Hom.hom g x) h
    rw [←Nat.cast_smul_eq_nsmul L,Nat.cast_ofNat,smul_eq_zero] at hx
    exact hx.resolve_left (NeZero.ne _)
  have : Subsingleton (W.obj (limit T)) := ⟨fun x y ↦ (van x).trans (van y).symm⟩
  exact Module.finrank_zero_of_subsingleton

variable {k K A : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K]
  [CommRing A] [Nontrivial A] [Algebra k A] [Algebra K A]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r : A)
  (J : TauCeti.Compactification (Spec.algebraMap K A)) (et : Algebra.Etale A (Cover (1:A)))
local notation "O" => ↥(characterOrder ι ψ)
local notation "X₀" => Spec (.of A)
local notation "Rₙ" n:arg => characterOrderLevel ι ψ n
local notation "χ" n:arg => orderTraceCharacterLevel ι ψ k n
local notation "M" n:arg => ArtinSchreierTwist.characterSheaf r (Stacks.ArtinSchreier.etale_ring k r) (χ n)

/-- The full signed tower, with its actual transition maps and original
coefficient specialization, vanishes in rank if two kills every selected
project compact row at that degree. -/
theorem spatialRatio_rankZero_of_twice (two : IsUnit (2:K)) (odd : ringChar k ≠ 2) (d : ℕ)
    (kill : ∀ n : ℕ, (2:ℕ) • 𝟙 ((multiplierCompactDegree (Rₙ n) (Spec.algebraMap K A)
      (EndpointOrthogonality.stacksCompactification J) (d:ℤ)).obj (projectMultiplierPhase (χ n) r)) = 0) :
    compactTowerRank J.j (signedTower (k:=k) r 1 et) ι ψ d = 0 := by
  let T := orderTraceDiagram ι ψ k r
  let sign := kummerSign_arbitraryCoefficients (characterOrderMap ι ψ).toRingHom (1:A) et
  let compare := signedPrecision_smallOrderIso ι ψ r 1 et odd ≪≫
    (tensorDiagram T).mapIso sign ≪≫ signOneDiagramIso two (1:A) et rfl T
  rw [compactTowerRank_of_orderSystem ι ψ J.j d _ T compare odd]
  apply specializedLimit_zero_of_two
  intro a x
  let n := a.unop
  let red := Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^n)
  let e := fourierCompactModule_restrictScalars J.j red (M n) d
  apply e.toLinearEquiv.injective
  rw [map_nsmul,map_zero]
  exact compactRow_two_small (Spec.algebraMap K A) J d (M n) (kill n) (e.hom x)

end DimensionGrowth.CubicRatio
