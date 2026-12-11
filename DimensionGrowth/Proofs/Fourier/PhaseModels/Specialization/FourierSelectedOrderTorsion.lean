/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleSignedLissityWitness

/-! Torsion of each selected signed coefficient on the actual relative source. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph ArtinSchreierTwist.FiniteCoefficients EtaleLinearHom KummerSign EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k R : Type} [Field k] [Fintype k] [CommRing R] [Nontrivial R] [Algebra k R]
    (r u : R) (T : Deligne.OpenClosedCut (Spec (.of R))) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (et : Algebra.Etale R (Cover u))
local notation "O" => ↥(characterOrder ι ψ)
local notation "X" => Spec (.of R)

/-- The actual selector, Kummer tensor and change of universe preserve the exponent at each positive level. -/
theorem selectedOrderDiagram_exponent (d : ℕᵒᵖ) :
    (2^(d.unop+1) : ℕ) • 𝟙 ((selectedOrderDiagram r u T ι ψ et).obj d) = 0 := by
  let F := (extendCoeff (X) (characterOrderMap ι ψ).toRingHom).obj (signSheaf u et (Integral k))
  let lift := sheafCompose (X).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
  have : lift.Additive := ⟨by intros; rfl⟩
  exact coefficientAnnihilator_map (tensorCoefficientRight F ⋙ T.selector (O) ⋙ lift)
    (orderTraceDiagram_exponent ι ψ k r (d.unop+1))

theorem selectedOrderDiagram_torsion (d : ℕᵒᵖ) :
    isTorsionPlus.{0,0} (O) (X) ((DerivedCategory.Plus.singleFunctor _ 0).obj
      ((selectedOrderDiagram r u T ι ψ et).obj d)) := by
  let G := (selectedOrderDiagram r u T ι ψ et).obj d
  let n := d.unop+1
  have kill := selectedOrderDiagram_exponent r u T ι ψ et d
  have tors := isTorsionEtaleModule_of_nsmul_id_eq_zero_typeZero G (2^n) (pow_pos (by decide) _) kill
  intro i
  by_cases zero : i=0
  · subst i
    exact IsTorsionEtaleModule.of_iso (O) (X)
      ((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso (C := EtaleModules.{0,0} (O) (X)) 0).app G).symm tors
  · apply isTorsionEtaleModule_of_isZero
    change IsZero ((DerivedCategory.homologyFunctor _ i).obj ((DerivedCategory.singleFunctor _ 0).obj G))
    rcases lt_or_gt_of_ne zero with neg | pos
    · exact DerivedCategory.isZero_of_isGE _ 0 i neg
    · exact DerivedCategory.isZero_of_isLE _ 0 i pos

end DimensionGrowth.Fourier
