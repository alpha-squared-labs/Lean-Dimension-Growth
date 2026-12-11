/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionArithmeticModelLevels
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules

/-! The polynomial spatial projection to the original finite model and the finite-level
coefficient after specializing all hyperplane parameters. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open BettiIncidenceBaseChange EllipticArtinSchreier WeilDeformation
attribute [local instance] HasDerivedCategory.standard sectionRestrictionPush sectionRestrictionSheaf
  restrictionPolyIntegrallyClosed sectionRestrictionPolyNoeth restrictionMarkedIntegrallyClosed sectionRestrictionMarkedNoeth
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (m : ℕ)
local notation "T" => MvPolynomial (Fin m) Ω

/-- The spatial map on coefficients before choosing a parameter. -/
abbrev spatialParameterCoefficients : L →+* (T) := C.comp (algebraMap L Ω)

/-- The coefficient map on the fibre over the chosen parameter. -/
abbrev spatialParameterValue (y : Fin m → Ω) : (T) →+* Ω := (aeval y : (T) →ₐ[Ω] Ω).toRingHom

theorem spatialParameterValue_comp_coefficients (y : Fin m → Ω) :
    (spatialParameterValue Ω m y).comp (spatialParameterCoefficients L Ω m) = algebraMap L Ω := by
  ext r
  change aeval y (C (algebraMap L Ω r)) = _
  simp

local notation "coeffMap" => spatialParameterCoefficients L Ω m
local notation "ε" y:arg => spatialParameterValue Ω m y
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)
local notation "pm" t:arg f:arg => MvPolynomial.map (σ:=Fin t) f

/-- The two ring maps on polynomial affine charts compose to extension of
the original finite field. -/
theorem additive_spatial_fibre (t : ℕ) (y : Fin m → Ω) :
    (sp (pm t (ε y))) ≫ (sp (pm t (coeffMap))) = sp (pm t (algebraMap L Ω)) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro P
  exact (map_map (coeffMap) (ε y) P).trans (congrArg (fun f ↦ map f P) (spatialParameterValue_comp_coefficients L Ω m y))

local notation "B" => parameterSite
local notation "Λ" n:arg => ZMod (2^(n+1))
local notation "pb" R:arg f:arg => etaleModuleInverseImage.{0,0} R f
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) [Fintype L] [Algebra k L]

/-- The successive pullbacks of the representation level on the finite
additive chart recover the original geometric level at this point. -/
def additive_spatial_fibre_level {t : ℕ} (y : Fin m → Ω) (P : Poly L t) (n : ℕ) :
    (pb (Λ n) (sp (pm t (ε y)))).obj ((pb (Λ n) (sp (pm t (coeffMap)))).obj
      (LAdicSheaf.etaleLevel (B) ((B).obj (Spec (.of (Poly L t))) (schemeSizeBelow_spec_mvPolynomial L (B) (Fin t))) 2
        (orderPhaseAdicSheaf (L:=L) ι ψ P (parameterBasepoint L (MvPolynomial.eval (fun _ : Fin t ↦ (0:L)))) (B) _) n)) ≅
      additiveModelLevel ι ψ L Ω P n :=
  ((etaleModuleInverseImageCompIso (Λ n) _ _).app _).symm ≪≫
    eqToIso (congrArg (fun f ↦ (pb (Λ n) f).obj _) (additive_spatial_fibre L Ω m t y))

end DimensionGrowth.BettiPhaseGraph
