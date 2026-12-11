/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierPhasePullback
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderCoordinateRanks
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityPhaseCoordinatePullback

/-! The reductions on the affine line give one order-linear diagram of
kernels. Pulling this diagram back preserves the project's phase transitions. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections EtaleLinearHom EllipticArtinSchreier
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L]
local notation "O" => ↥(characterOrder ι ψ)
local notation "π" => (characterOrderMap ι ψ).toRingHom
local notation "Λ" => Integral k
local notation "base" A:arg => Spec (CommRingCat.of A)
local notation "D" r:arg => orderTraceDiagram ι ψ L r
local notation "liftMod" A:arg => sheafCompose (base A).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))

section Change
variable {A T : Type} [CommRing A] [Nontrivial A] [Algebra L A] [CommRing T] [Nontrivial T]
    [Algebra L T] [IsNoetherian (Spec (.of T))] (φ : A →ₐ[L] T) (r : A) (s : T) (hs : φ r = s)
local notation "f" => Spec.map (CommRingCat.ofHom φ.toRingHom)

include hs in
/-- Arbitrary affine phase base change on the whole integral order diagram,
including the prescribed reductions at precision zero. -/
@[no_expose] def orderPhaseDiagram_pullback (odd : ringChar k ≠ 2) :
    (D r) ⋙ arithmeticPullback (f) (ModuleCat.{0} (O)) ≅ (D s) := by
  let : Algebra k A := ((algebraMap L A).comp (algebraMap k L)).toAlgebra
  let : Algebra k T := ((algebraMap L T).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k L T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let P := arithmeticPullback (f) (ModuleCat.{0} (Λ))
  let e := Functor.isoWhiskerRight (traceCoordinateTowerIso L r odd) P ≪≫
    EndpointOrthogonality.phaseCoordinatePullback (k := k) φ.toRingHom (fun c ↦ φ.commutes (algebraMap k L c)) r s hs ≪≫
    (traceCoordinateTowerIso L s odd).symm
  exact (pulledTraceOrderDiagramIso ι ψ L r (f)).symm ≪≫
    Functor.isoWhiskerRight e (extendCoeff (base T) (π)) ≪≫ traceOrderDiagramIso ι ψ L s

include hs in
/-- Pulling back the signed order diagram preserves both the quadratic
coefficient and all the additive precision maps. -/
@[no_expose] def signedOrderPhaseDiagram_pullback (odd : ringChar k ≠ 2) (u : A) (v : T) (hv : φ u = v)
    (eu : Algebra.Etale A (KummerSign.Cover u)) (ev : Algebra.Etale T (KummerSign.Cover v)) :
    ((D r) ⋙ tensorCoefficientRight (KummerSign.signSheaf u eu (O))) ⋙
      arithmeticPullback (f) (ModuleCat.{0} (O)) ≅ (D s) ⋙ tensorCoefficientRight (KummerSign.signSheaf v ev (O)) := by
  let := φ.toRingHom.toAlgebra
  exact tensorDiagram_pullback (f) (D r) (D s) (orderPhaseDiagram_pullback ι ψ L φ r s hs odd) _ _
    (KummerSign.signSheaf_baseChange u v hv eu ev (O))
end Change

local notation "line" => Polynomial L
local notation "X" => (Polynomial.X : Polynomial L)

/-- The finite-level kernels with transition maps from the integral character
sheaf over the affine line. -/
def multiplierKernelTower : ℕᵒᵖ ⥤ EtaleModules.{0,0} (O) (base (line)) :=
  (D (X)) ⋙ liftMod (line)

theorem multiplierKernelTower_levelIso (n : ℕ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin L)).obj (Stacks.ArtinSchreier.cover L (line) (X))) :
    let q := Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^n)
    let AS := affineLineArtinSchreierSheaf L (characterOrderLevel ι ψ n) (orderTraceCharacterLevel ι ψ L n) B o
    Nonempty ((multiplierKernelTower ι ψ L).obj (op n) ≅
      (sheafCompose (base (line)).smallEtaleTopology (ModuleCat.restrictScalars.{1} q)).obj AS) := by
  intro q AS
  obtain ⟨e⟩ := multiplierAffineLineCharacterIso (orderTraceCharacterLevel ι ψ L n) B o
  exact ⟨(sheafCompose (base (line)).smallEtaleTopology (ModuleCat.restrictScalars.{1} q)).mapIso e⟩

/-- On a Noetherian affine phase scheme this inverse image agrees with the
actual coefficient diagram as a functor of precision. -/
@[no_expose] def multiplierKernelTower_pullback (odd : ringChar k ≠ 2)
    {A : Type} [CommRing A] [Nontrivial A] [Algebra L A] [IsNoetherian (Spec (.of A))] (r : A) :
    multiplierKernelTower ι ψ L ⋙ etaleModuleInverseImage.{0,0} (O) (multiplierConstantMap (F := L) r) ≅
      (D r) ⋙ liftMod A := by
  let φ := Polynomial.aeval (R := L) r
  let e := orderPhaseDiagram_pullback ι ψ L φ (X) r (Polynomial.aeval_X r) odd
  exact Functor.isoWhiskerLeft (D (X)) (liftedModuleInverseImage (O) (multiplierConstantMap (F := L) r)) ≪≫
    Functor.isoWhiskerRight e (liftMod A)

end DimensionGrowth.BettiPhaseGraph
