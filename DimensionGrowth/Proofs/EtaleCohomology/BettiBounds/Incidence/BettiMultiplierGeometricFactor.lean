/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierElimination
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierKernelUnit

/-! The geometric trivialization of the affine-line factor in Katz, Lemma 13. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Polynomial
open Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] (n : ℕ)
    (j₀ : CompactificationOf (Over.mk (affineLineStructureMap L)))
local notation "Rₙ" => characterOrderLevel ι ψ n
local notation "Mod" A:arg => EtaleModules.{0,0} (Rₙ) (Spec (.of A))
local notation "pb" f:arg => etaleModuleInverseImage.{0,0} (Rₙ) f
local notation "topLine" => multiplierTopFactor ι ψ L n j₀

/-- On a geometric base the affine-line factor is the tensor unit at this
precision. No arithmetic trivialization is required for geometric ranks. -/
theorem multiplierTop_geometricUnit (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] (odd : ringChar k ≠ 2) :
    Nonempty ((pb (Spec.algebraMap L Ω)).obj (topLine) ≅ 𝟙_ (Mod Ω)) := by
  let X := Spec (.of Ω)
  let M := (pb (Spec.algebraMap L Ω)).obj (topLine)
  let D := ModuleCat.{1} (Rₙ)
  have : CategoryTheory.Limits.HasLimitsOfSize.{0,0} D := ModuleCat.hasLimitsOfSize.{0,0,1}
  have : HasSheafify X.smallEtaleTopology D := hasSheafifyEtale.{0,0} X (Rₙ)
  have := isEquivalence_globalSections_of_isSepClosed Ω D
  let adj := constantSheafΓAdj X.smallEtaleTopology D
  have := adj.isEquivalence_left_of_isEquivalence_right
  obtain ⟨l⟩ := nonempty_linearEquiv_globalSections_inverseImage_homology_two_derivedLowerShriek_tensorUnit L (Rₙ)
    (orderTraceLevel_cardUnit ι ψ L n odd) j₀ Ω
  let iso := (l.trans (ULift.moduleEquiv (R := Rₙ) (M := Rₙ)).symm).toModuleIso
  exact ⟨(asIso (adj.counit.app M)).symm ≪≫ (constantSheaf X.smallEtaleTopology D).mapIso iso ≪≫
    (etaleModuleTensorUnitIso (Rₙ) X).symm⟩

end DimensionGrowth.BettiPhaseGraph
