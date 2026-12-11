/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderTorsion
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionLisseLevels
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierKummerArbitraryReduction
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneSignedUnitProjector
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityDecidedCutComparison
import all DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioBoundaryFibreSelector

/-! Finite coefficients on the whole source with its full canonical tree
and its original constant quadratic parameter. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.RatioBoundaryExample
open EndpointOrthogonality Deligne DimensionGrowth.Fourier EtaleLinearHom EllipticArtinSchreier BettiPhaseGraph KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def fullSelector {Y : Scheme.{0}} (R : Type) [CommRing R] (d : ℕ) :
    (schemeSupportCut (Set.univ : Set Y) (d+1)).selector R ≅ 𝟭 _ := by
  simp only [schemeSupportCut,closure_univ,Set.sdiff_self,closure_empty,Set.univ_inter,
    OpenClosedCut.selector]
  exact emptyBranch R _ (exterior_univ Y) _ _ ≪≫ fullBranch R _ (exterior_empty Y) _ _

variable {k Ω A : Type} [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω] [CommRing A]
  [Nontrivial A] [Algebra Ω A] [Algebra k A]
  (two : IsUnit (2:Ω)) (r : A) (et : Algebra.Etale A (Cover (1:A)))
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "X" => Spec (.of A)
local notation "up" => sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))

include two in
/-- At every positive precision the original selected signed coefficient
is the lift of the finite, locally constant additive coefficient. -/
theorem fullSelectedLevel_locallyConstant (d : ℕ) (a : ℕᵒᵖ) :
    let T := schemeSupportCut (Set.univ : Set (X)) (d+1)
    ∃ G : ModSheaf (X) (O), G.IsLocallyConstantIn (X).smallEtaleTopology (fun _ ↦ True) ∧
      Nonempty ((up).obj G ≅ (selectedOrderDiagram r 1 T ι ψ et).obj a) := by
  let D := orderTraceDiagram ι ψ k r
  let n := op (a.unop+1)
  let sign := kummerSign_arbitraryCoefficients (characterOrderMap ι ψ).toRingHom (1:A) et
  let unit := (tensorDiagram D).mapIso sign ≪≫ signOneDiagramIso two (1:A) et rfl D
  exact ⟨D.obj n,orderTraceDiagram_locallyConstant ι ψ k r (a.unop+1),
    ⟨(up).mapIso (((fullSelector (Y:=X) (O) d).app _ ≪≫ unit.app n).symm)⟩⟩

end DimensionGrowth.RatioBoundaryExample
