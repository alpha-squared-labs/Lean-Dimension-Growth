/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderTraceStalk
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleAffineStrata

/-! The scalar extension of the universal arithmetic trace tower is the
tower of reductions of one order-valued character sheaf. This comparison
commutes with geometric inverse image. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace DimensionGrowth.BettiPhaseGraph
open EtaleLinearHom EtaleCompactSections EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def extendCoeffPullbackIso {V X : Scheme.{0}} (w : V ⟶ X) {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) :
    extendCoeff X p ⋙ arithmeticPullback w (ModuleCat.{0} S) ≅
      arithmeticPullback w (ModuleCat.{0} R) ⋙ extendCoeff V p :=
  (etaleBaseChange w).composeAndSheafifyCompSheafPullbackIso (ModuleCat.extendRestrictScalarsAdj.{0,0,0} p)

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L] {A : Type} [CommRing A] [Nontrivial A] [Algebra L A] (r : A)
local notation "baseScheme" => Spec (.of A)
local notation "O" => ↥(characterOrder ι ψ)
local notation "π" => (characterOrderMap ι ψ).toRingHom
local notation "orig" => traceCoordinateTower (k := k) L r
local notation "D" => orderTraceDiagram ι ψ L r

@[no_expose] def traceOrderDiagramIso : (orig) ⋙ extendCoeff (baseScheme) (π) ≅ (D) := by
  let adj := coeffAdj (baseScheme) (π)
  let t := traceOrderDiagramMorphism ι ψ L r
  let u : (orig) ⋙ extendCoeff (baseScheme) (π) ⟶ (D) :=
    { app := fun n ↦ (adj.homEquiv _ _).symm (t.app n)
      naturality := fun {n m} f ↦ adj.homEquiv_naturality_right_square _ _ _ _ (t.naturality f) }
  have good (n : ℕᵒᵖ) : IsIso (u.app n) := by
    have eq : u.app n = extendSheafMap (π) (traceOrderLevelMorphism ι ψ L r n.unop) :=
      ((adj.homEquiv _ _).symm_apply_eq).mpr (coeffAdj_extendSheafMap _ _).symm
    rw [eq]
    infer_instance
  have := NatIso.isIso_of_isIso_app u
  exact asIso u

@[no_expose] def pulledTraceOrderDiagramIso {V : Scheme.{0}} (w : V ⟶ (baseScheme)) :
    ((orig) ⋙ arithmeticPullback w (ModuleCat.{0} (Integral k))) ⋙ extendCoeff V (π) ≅
      (D) ⋙ arithmeticPullback w (ModuleCat.{0} (O)) :=
  Functor.isoWhiskerLeft (orig) (extendCoeffPullbackIso w (π)).symm ≪≫
    Functor.isoWhiskerRight (traceOrderDiagramIso ι ψ L r) _

end DimensionGrowth.BettiPhaseGraph
