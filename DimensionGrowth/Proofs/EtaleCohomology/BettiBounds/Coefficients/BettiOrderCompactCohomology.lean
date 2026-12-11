/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderSheafComparison
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiCharacterCoefficientField

/-! Compact cohomology with the character order as coefficient ring.
The isomorphism is defined before taking limits of the coefficient towers. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R S : Type} [CommRing R] [CommRing S] (p : R →+* S)
local notation "E" => ModuleCat.extendScalars.{0,0,0} p
local notation "U" => ModuleCat.restrictScalars.{0} p
local notation "S₀" => (U).obj (ModuleCat.of S S)
variable {V X : Scheme.{0}} (j : V ⟶ X) [IsOpenImmersion j] (d : ℕ)
local notation "H" T:arg => fourierCompactModuleFunctor j T d

/-- Compact cohomology at the quotient commutes with coefficient restriction
as a natural isomorphism of functors on coefficient sheaves. -/
def compactRestrictionNatIso :
    (H S) ⋙ (U) ≅ restrictCoeff V p ⋙ (H R) :=
  Functor.isoWhiskerRight (compactRestrictScalarsIso j p) (fourierModuleCohomologyFunctor X R d)

/-- Extension on sheaves may use the usual sheafification. For the split
quotient, the comparison in every degree is linear over the quotient ring. -/
@[no_expose] def splitCompactExtensionIso (s : (S₀) →ₗ[R] R) (section_eq : ∀ a, p (s a) = a) :
    extendCoeff V p ⋙ (H S) ≅ (H R) ⋙ (E) := by
  have : V.smallEtaleTopology.HasSheafCompose (E) := splitCoefficient_hasSheafCompose p s section_eq
  let F := sheafCompose V.smallEtaleTopology (E)
  let a : F ≅ extendCoeff V p :=
    Functor.isoWhiskerLeft F (sheafificationNatIso V.smallEtaleTopology (ModuleCat.{0} S))
  have : (U).Full := restrictQuotientScalars_full p (fun y ↦ ⟨s y, section_eq y⟩)
  let e : (F ⋙ (H S)) ⋙ (U) ≅ ((H R) ⋙ (E)) ⋙ (U) :=
    Functor.isoWhiskerLeft F (compactRestrictionNatIso p j d) ≪≫
      splitCompactRestrictedIso p s section_eq j d
  exact Functor.isoWhiskerRight a.symm (H S) ≪≫ ((Functor.whiskeringRight _ _ _).obj (U)).preimageIso e

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Λ" => Integral k
local notation "O" => ↥(characterOrder ι ψ)
local notation "K" => ↥(characterCoefficientField ι ψ)
local notation "π" => (characterOrderMap ι ψ).toRingHom
local notation "ρ" => orderToCharacterField ι ψ

/-- Take compact cohomology of the actual order-valued coefficient sheaves,
then the inverse limit over the order and rationalize over the finite
two-adic character field. -/
abbrev orderCompactRank (T : ℕᵒᵖ ⥤ ModSheaf V (Integral k)) :=
  Module.finrank (K) ((ModuleCat.extendScalars (ρ)).obj
    (limit (T ⋙ extendCoeff V (π) ⋙ (H (O)))))

theorem compactTowerRank_eq_orderCompactRank (T : ℕᵒᵖ ⥤ ModSheaf V (Integral k)) (odd : ringChar k ≠ 2) :
    compactTowerRank j T ι ψ d = orderCompactRank j d ι ψ T := by
  obtain ⟨s,hs⟩ := characterOrder_linearSection ι ψ odd
  let e := Functor.isoWhiskerLeft T (splitCompactExtensionIso (π) j d s hs)
  rw [compactTowerRank_order ι ψ j T d odd,characterField_finrank]
  exact ((ModuleCat.extendScalars (ρ)).mapIso (lim.mapIso e.symm)).toLinearEquiv.finrank_eq

end DimensionGrowth.BettiPhaseGraph
