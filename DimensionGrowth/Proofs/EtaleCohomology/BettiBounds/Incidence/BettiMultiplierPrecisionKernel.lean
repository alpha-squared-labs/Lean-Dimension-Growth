/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierPrecision
public import Mathlib.Algebra.Category.ModuleCat.Descent

/-! The precision-one part of each successor reduction of the order-linear
phase sheaf. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EndpointOrthogonality EtaleLinearHom EtaleCompactSections EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "step" n:arg => (homOfLE (Nat.le_succ n)).op

private theorem transportPrecisionKernel {C : Type*} [Category* C] [Abelian C]
    {T U : ℕᵒᵖ ⥤ C} (e : T ≅ U) {n : ℕ} (i : T.obj (op 1) ⟶ T.obj (op (n+1)))
    (w : i ≫ T.map (step n) = 0) (h : (ShortComplex.mk i _ w).ShortExact) :
    ∃ (j : U.obj (op 1) ⟶ U.obj (op (n+1))) (v : j ≫ U.map (step n) = 0),
      (ShortComplex.mk j _ v).ShortExact := by
  let j := e.inv.app (op 1) ≫ i ≫ e.hom.app (op (n+1))
  have nat := e.hom.naturality (step n)
  have v : j ≫ U.map (step n) = 0 := by
    dsimp only [j]
    rw [Category.assoc,Category.assoc,← nat,← Category.assoc i,w,zero_comp,comp_zero]
  refine ⟨j,v,ShortComplex.shortExact_of_iso (ShortComplex.isoMk (e.app _) (e.app _) (e.app _)
    ?_ nat.symm) h⟩
  simp [j]

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L : Type) [Field L] [Fintype L] [Algebra k L]
local notation "O" => ↥(characterOrder ι ψ)
local notation "π" => (characterOrderMap ι ψ).toRingHom

/-- Each successor has the original precision-one phase sheaf as kernel. -/
theorem orderPhaseDiagram_successor_shortExact (odd : ringChar k ≠ 2)
    {A : Type} [CommRing A] [Nontrivial A] [Algebra L A] (r : A) (n : ℕ) :
    let T := orderTraceDiagram ι ψ L r
    ∃ (i : T.obj (op 1) ⟶ T.obj (op (n+1))) (w : i ≫ T.map (step n) = 0),
      (ShortComplex.mk i _ w).ShortExact := by
  let : Algebra k A := ((algebraMap L A).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let X := Spec (CommRingCat.of A)
  let F := extendCoeff X (π)
  have : Module.Projective (Integral k) (O) := characterOrder_projective ι ψ odd
  have flat : (π).Flat := RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat (Integral k) (O)))
  let E := ModuleCat.extendScalars.{0,0,0} (π)
  have : PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat flat
  have : PreservesFiniteLimits F := by
    refine ⟨fun J _ _ ↦ ?_⟩
    have : PreservesLimitsOfShape J E := inferInstance
    have : PreservesLimitsOfShape J ((Functor.whiskeringRight X.Etaleᵒᵖ _ _).obj E) := by infer_instance
    have : PreservesLimitsOfShape J (presheafToSheaf X.smallEtaleTopology (ModuleCat.{0} (O))) := by infer_instance
    have : PreservesLimitsOfShape J (sheafToPresheaf X.smallEtaleTopology (ModuleCat.{0} (Integral k))) := by infer_instance
    exact comp_preservesLimitsOfShape _ _
  have : F.IsLeftAdjoint := (coeffAdj X (π)).isLeftAdjoint
  let e := Functor.isoWhiskerRight (traceCoordinateTowerIso L r odd).symm F ≪≫ traceOrderDiagramIso ι ψ L r
  obtain ⟨i,w,h⟩ := affineLevelDiagram_successor_shortExact (k := k) r n
  let S := ShortComplex.mk i _ w
  exact transportPrecisionKernel e (F.map i) (S.map F).zero (h.map_of_exact F)

/-- The lifted affine-line kernel has the same precision-one kernel. -/
theorem multiplierKernelTower_successor_shortExact (odd : ringChar k ≠ 2) (n : ℕ) :
    let T := multiplierKernelTower ι ψ L
    ∃ (i : T.obj (op 1) ⟶ T.obj (op (n+1))) (w : i ≫ T.map (step n) = 0),
      (ShortComplex.mk i _ w).ShortExact := by
  let X := Spec (CommRingCat.of (Polynomial L))
  let U := sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (O))
  have : PreservesFiniteLimits U := liftModuleFiniteLimits (O) X
  have : PreservesFiniteColimits U := liftModuleFiniteColimits (O) X
  have : U.Additive := ⟨by intros; rfl⟩
  obtain ⟨i,w,h⟩ := orderPhaseDiagram_successor_shortExact ι ψ L odd (Polynomial.X : Polynomial L) n
  let S := ShortComplex.mk i _ w
  exact ⟨U.map i,(S.map U).zero,h.map_of_exact U⟩

end DimensionGrowth.BettiPhaseGraph
