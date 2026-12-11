/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierOrderFirstPrecision
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierKummerLine
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedCharacterOrder
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiCoefficientTensorLift
import all DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierOrderFirstPrecision
import Mathlib.CategoryTheory.Abelian.ShortExact
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LocallyFreeProjectionFormula

/-! First-precision detection for the original quadratic sign lattice
on its affine unit chart. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EndpointOrthogonality BettiPhaseGraph EtaleCompactSections EllipticArtinSchreier EtaleLinearHom KummerSign
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- On the small étale site, tensoring with a coefficient whose universe
lift is locally free preserves a short exact sequence. -/
theorem compactCoefficient_tensorShortExact {X : Scheme.{0}} {R : Type} [CommRing R]
    (F : ModSheaf X R)
    (flat : IsLocallyFreeEtaleModule R ((sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R)).obj F))
    (S : ShortComplex (ModSheaf X R)) (h : S.ShortExact) : (S.map (tensorCoefficientRight F)).ShortExact := by
  let U := sheafCompose X.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} R)
  have : U.Additive := ⟨by intros; rfl⟩
  have : PreservesFiniteLimits U := liftModuleFiniteLimits R X
  have : PreservesFiniteColimits U := liftModuleFiniteColimits R X
  let G := tensorRight (U.obj F)
  have good := additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith (U.obj F) flat
  have := good.1
  have := good.2.1
  have := good.2.2
  apply CategoryTheory.ShortExact.reflects_shortExact_of_faithful U
  exact ShortComplex.shortExact_of_iso (S.mapNatIso (liftedTensorCoefficientRight R F).symm)
    (h.map_of_exact (U ⋙ G))

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] (s u : A) (et : Algebra.Etale A (Cover u))
    {Y : Scheme.{0}} (j : Spec (.of A) ⟶ Y) [IsOpenImmersion j] (d : ℕ)
local notation "O" => ↥(characterOrder ι ψ)
local notation "T" => orderTraceDiagram ι ψ k s
local notation "F" => signSheaf u et (O)
local notation "tw" => tensorCoefficientRight (F)

/-- The actual signed characteristic-zero rank forces the signed order
diagram to have nonzero compact cohomology already at precision one. -/
theorem compactSignedRank_firstPrecision (odd : ringChar k ≠ 2) (K : Type) [Field K] [IsAlgClosed K]
    [Algebra K A] (two : IsUnit (2:K)) (unit : IsUnit u)
    (live : compactTowerRank j (signedTower (k := k) s u et) ι ψ d ≠ 0) :
    ¬ IsZero ((fourierCompactModuleFunctor j (O) d).obj (((T) ⋙ (tw)).obj (op 1))) := by
  intro one
  let H := fourierCompactModuleFunctor j (O) d
  have free := liftedKummerSign_locallyFree (O) K two u unit et
  have van (n : ℕ) : IsZero (H.obj (((T) ⋙ (tw)).obj (op (n+1)))) := by
    induction n with
    | zero => exact one
    | succ n ih =>
      obtain ⟨i,w,h⟩ := orderPhaseDiagram_successor_shortExact ι ψ k odd s (n+1)
      let S := ShortComplex.mk i _ w
      exact compact_middle_zero j d (S.map (tw)) (compactCoefficient_tensorShortExact (F) free S h) one ih
  have eq := compactTowerRank_of_orderSystem ι ψ j d _ _ (Deligne.geometricOrderSignedTower ι ψ odd s u et) odd
  obtain ⟨N,h⟩ := orderSystemRank_detectsLevels ι ψ j d ((T) ⋙ (tw)) (fun z ↦ live (eq.trans z))
  exact h (N+1) N.le_succ (van N)

end DimensionGrowth.Fourier
