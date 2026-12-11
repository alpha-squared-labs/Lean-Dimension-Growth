/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveNonunitInduction
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierAbelianResidualScalar
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierResidualScalarExtension
public import TauCeti.RepresentationTheory.OfModule

/-! Modular induction on the original finite quotient may be tested on
character lines over finite extensions of the residual field. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Module TauCeti
open scoped WithZero MonoidAlgebra Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {R S G : Type} [Field R] [Field S] [Algebra R S] [Group G] (H : Subgroup G)
    {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module S W]
    [Module R W] [IsScalarTower R S W]

/-- On equivariant functions, coinduction commutes with forgetting a coefficient
field extension and with changing the model of the subgroup representation. -/
def coindRestrictScalarEquiv (ρ : Representation R H V) (τ : Representation S H W)
    (e : ρ.Equiv (residualRestrictScalars R τ)) :
    (Representation.coind H.subtype ρ).Equiv (residualRestrictScalars R (Representation.coind H.subtype τ)) where
  toLinearEquiv := {
    toFun f := ⟨fun x ↦ e (f.val x), fun h x ↦ by
      dsimp only
      rw [f.property h x]
      exact LinearMap.congr_fun (e.isIntertwining' h) (f.val x)⟩
    invFun f := ⟨fun x ↦ e.symm (f.val x), fun h x ↦ by
      dsimp only
      rw [f.property h x]
      exact LinearMap.congr_fun (e.symm.isIntertwining' h) (f.val x)⟩
    left_inv f := Subtype.ext (funext fun x ↦ e.toLinearEquiv.symm_apply_apply (f.val x))
    right_inv f := Subtype.ext (funext fun x ↦ e.toLinearEquiv.apply_symm_apply (f.val x))
    map_add' f g := Subtype.ext (funext fun x ↦ e.toLinearEquiv.map_add (f.val x) (g.val x))
    map_smul' r f := Subtype.ext (funext fun x ↦ e.toLinearEquiv.map_smul r (f.val x)) }
  isIntertwining' _ := rfl

/-- The functions on the cosets with the scalar character's equivariance
give the induced class of the original, possibly nonsplit, simple module. -/
theorem inducedClass_of_restrictedCharacter [Finite G] [Finite S] [Finite R]
    [Module.Finite R V] (ρ : Representation R H V)
    (χ : H →* Sˣ) (e : ρ.Equiv (residualRestrictScalars R (characterLine χ))) :
    indK0 R H (residualClass (FDRep.of ρ)) =
      residualClass (FDRep.of (residualRestrictScalars R (Representation.coind H.subtype (characterLine χ)))) := by
  exact indK0_of_asModule_of_equiv R H ρ _
    ((Representation.indCoindEquiv ρ).trans (coindRestrictScalarEquiv H ρ (characterLine χ) e))

end DimensionGrowth.Fourier
